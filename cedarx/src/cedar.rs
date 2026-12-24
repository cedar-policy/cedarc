/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! Conversion from cedar-policy types, enabled by the `cedar` feature. [`crate::Store::from_cedar`]
//! encodes entities, and [`request_protobuf`] encodes a request, with
//! cedar-policy's protobuf encoder; the kernel's protobuf loaders read the bytes. [`request`]
//! converts a request to a [`Request`] value with no protobuf. [`validation_request`] encodes a
//! schema and a policy set as the protobuf `ValidationRequest` of cedar-spec's FFI
//! (`cedar-lean-ffi/protobuf_schema/Messages.proto`: schema = 1, policies = 2), the input of
//! `cedarc --full`. Compiling is not here: call the `cedarc` crate (`cedarc::compile`).

use std::collections::BTreeMap;
use std::fmt;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{EvalResult, RestrictedExpression};

use crate::load::{Ext, ExtArg, ext_call};
use crate::store::UncheckedStore;
use crate::{Entity, EntityTypeName, EntityUid, LayoutError, Request, Value};

/// The errors of converting cedar-policy values.
#[derive(Debug)]
#[non_exhaustive]
pub enum ConvertError {
    /// A cedar-policy value cannot be converted.
    Convert(String),
    /// A converted value cannot be laid out in the memory of the VM.
    Layout(LayoutError),
    /// Two converted entities have the same UID.
    DuplicateEntity(String),
}

impl fmt::Display for ConvertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConvertError::Convert(m) => f.write_str(m),
            ConvertError::Layout(e) => write!(f, "{e}"),
            ConvertError::DuplicateEntity(u) => write!(f, "duplicate entity {u}"),
        }
    }
}

impl std::error::Error for ConvertError {}

fn err<T>(msg: impl Into<String>) -> Result<T, ConvertError> {
    Err(ConvertError::Convert(msg.into()))
}

/// Converts a cedar-policy entity type name.
pub fn entity_type(t: &cedar_policy::EntityTypeName) -> EntityTypeName {
    EntityTypeName::from_components(t.namespace_components(), t.basename())
}

/// Converts a cedar-policy entity UID.
pub fn uid(u: &cedar_policy::EntityUid) -> EntityUid {
    EntityUid::new(entity_type(u.type_name()), u.id().unescaped())
}

/// The string argument of `name("…")` at the start of `s`, with `\"` and `\\`
/// unescaped, and the rest of `s` after the closing `)`.
fn call_arg<'a>(s: &'a str, name: &str) -> Option<(String, &'a str)> {
    let rest = s.strip_prefix(name)?.strip_prefix("(\"")?;
    let mut out = String::new();
    let mut it = rest.char_indices();
    while let Some((i, c)) = it.next() {
        match c {
            '"' => return Some((out, rest[i + 1..].strip_prefix(')')?)),
            '\\' => out.push(it.next()?.1),
            c => out.push(c),
        }
    }
    None
}

/// The extension call at the start of `s`: `name("…")` for the four constructors, or
/// `offset(a, b)`, and the rest of `s`. Method calls `.offset(b)` are read by `ext_expr`.
fn ext_atom(s: &str) -> Option<(Ext, &str)> {
    for f in ["decimal", "ip", "datetime", "duration"] {
        if let Some((a, rest)) = call_arg(s, f) {
            return Some((ext_call(f, vec![ExtArg::Str(a)]).ok()?, rest));
        }
    }
    let rest = s.strip_prefix("offset(")?;
    let (t, rest) = ext_expr(rest)?;
    let (d, rest) = ext_expr(rest.strip_prefix(',')?.trim_start())?;
    let r = ext_call("offset", vec![ExtArg::Ext(t), ExtArg::Ext(d)]).ok()?;
    Some((r, rest.strip_prefix(')')?))
}

/// `ext_atom` followed by any number of `.offset(d)`.
fn ext_expr(s: &str) -> Option<(Ext, &str)> {
    let (mut v, mut rest) = ext_atom(s)?;
    while let Some(r) = rest.strip_prefix(".offset(") {
        let (d, r) = ext_expr(r)?;
        v = ext_call("offset", vec![ExtArg::Ext(v), ExtArg::Ext(d)]).ok()?;
        rest = r.strip_prefix(')')?;
    }
    Some((v, rest))
}

/// An extension value as cedar-policy prints it (`EvalResult::ExtensionValue`):
/// the constructor call it was built with, or its canonical form. It is read
/// with the shared parsers of `cedar-common-kernel`, as the loaders do.
fn ext_value(s: &str) -> Result<Value, ConvertError> {
    match ext_expr(s) {
        Some((e, "")) => Ok(match e {
            Ext::Decimal(i) => Value::Decimal(i),
            Ext::Ip(ip) => Value::Ip(ip),
            Ext::Datetime(i) => Value::Datetime(i),
            Ext::Duration(i) => Value::Duration(i),
        }),
        _ => Err(ConvertError::Convert(format!(
            "unsupported extension value {s}"
        ))),
    }
}

/// Converts a cedar-policy value. Fails on a value of an extension type that `cedarx` does not
/// support.
pub fn value(v: &EvalResult) -> Result<Value, ConvertError> {
    Ok(match v {
        EvalResult::Bool(b) => Value::Bool(*b),
        EvalResult::Long(i) => Value::Long(*i),
        EvalResult::String(s) => Value::String(s.clone()),
        EvalResult::EntityUid(u) => Value::EntityUid(uid(u)),
        EvalResult::Set(s) => Value::Set(s.iter().map(value).collect::<Result<_, _>>()?),
        EvalResult::Record(r) => Value::Record(
            r.iter()
                .map(|(k, v)| Ok((k.clone(), value(v)?)))
                .collect::<Result<_, ConvertError>>()?,
        ),
        EvalResult::ExtensionValue(s) => ext_value(s)?,
    })
}

fn record<'a>(
    it: impl Iterator<
        Item = (
            &'a str,
            Result<EvalResult, cedar_policy::PartialValueToValueError>,
        ),
    >,
) -> Result<BTreeMap<String, Value>, ConvertError> {
    let mut m = BTreeMap::new();
    for (k, v) in it {
        match v {
            Ok(v) => {
                m.insert(k.to_string(), value(&v)?);
            }
            Err(e) => return err(format!("attribute {k}: {e}")),
        }
    }
    Ok(m)
}

/// Converts a cedar-policy entity: its UID, attributes, direct parents and tags.
pub fn entity(e: &cedar_policy::Entity) -> Result<Entity, ConvertError> {
    let (_, _, parents) = e.clone().into_inner();
    Ok(Entity {
        uid: uid(&e.uid()),
        attrs: record(e.attrs())?,
        parents: parents.iter().map(uid).collect(),
        tags: record(e.tags())?,
    })
}

/// The store of `es`: `es` is encoded with `Protobuf::encode` and loaded with
/// `UncheckedStore::from_protobuf`, the loader that `Store::from_protobuf` uses.
pub(crate) fn unchecked_store(es: &cedar_policy::Entities) -> Result<UncheckedStore, ConvertError> {
    let bytes = es
        .encode()
        .map_err(|e| ConvertError::Convert(format!("entities: {e}")))?;
    UncheckedStore::from_protobuf(&bytes).map_err(|e| ConvertError::Convert(e.to_string()))
}

/// The store of `es` built from the values of [`entity`] with `UncheckedStore::new`, with no
/// protobuf. The conversion is not covered by the theorems; the tests compare it with
/// [`unchecked_store`].
#[cfg(any(test, feature = "internals"))]
pub(crate) fn unchecked_store_direct(
    es: &cedar_policy::Entities,
) -> Result<UncheckedStore, ConvertError> {
    let es: Vec<Entity> = es.iter().map(entity).collect::<Result<_, _>>()?;
    use crate::store::StoreError;
    UncheckedStore::new(es).map_err(|e| match e {
        StoreError::DuplicateEntity(u) => ConvertError::DuplicateEntity(u),
        StoreError::Layout(e) => ConvertError::Layout(e),
    })
}

/// Lays out cedar-policy entities, without the checks, through the protobuf loader. To authorize,
/// build a checked store with [`crate::Store::from_cedar`], which checks the store against the
/// compiled schema; the checked runs read the schema's actions from the compiled schema.
#[cfg(feature = "internals")]
#[doc(hidden)]
pub fn store(es: &cedar_policy::Entities) -> Result<UncheckedStore, ConvertError> {
    unchecked_store(es)
}

/// [`store`] by `UncheckedStore::new` on the values of [`entity`], with no protobuf.
#[cfg(feature = "internals")]
#[doc(hidden)]
pub fn store_direct(es: &cedar_policy::Entities) -> Result<UncheckedStore, ConvertError> {
    unchecked_store_direct(es)
}

/// Converts a cedar-policy context to a map from attribute names to values.
pub fn context(c: &cedar_policy::Context) -> Result<BTreeMap<String, Value>, ConvertError> {
    let mut m = BTreeMap::new();
    let pairs: Vec<(String, RestrictedExpression)> = c.clone().into_iter().collect();
    for (k, _) in pairs {
        match c.get(&k) {
            Some(v) => {
                m.insert(k, value(&v)?);
            }
            None => return err(format!("context attribute {k} is not a value")),
        }
    }
    Ok(m)
}

fn complete(r: &cedar_policy::Request) -> Result<(), ConvertError> {
    match (r.principal(), r.action(), r.resource(), r.context()) {
        (Some(_), Some(_), Some(_), Some(_)) => Ok(()),
        _ => err("partial request"),
    }
}

/// Encodes the cedar-policy request `r` as a protobuf `Request` message (`Protobuf::encode`), the
/// input of [`crate::Session::is_authorized_protobuf`]. A request with an unknown principal,
/// action, resource or context is rejected.
pub fn request_protobuf(r: &cedar_policy::Request) -> Result<Vec<u8>, ConvertError> {
    complete(r)?;
    r.encode()
        .map_err(|e| ConvertError::Convert(format!("request: {e}")))
}

#[cfg(feature = "internals")]
#[doc(hidden)]
/// The loaded request of `r`: [`request_protobuf`], then `LoadedRequest::from_protobuf`, the
/// kernel's `load_request`.
pub fn loaded_request(
    r: &cedar_policy::Request,
) -> Result<crate::request::LoadedRequest, ConvertError> {
    let bytes = request_protobuf(r)?;
    crate::request::LoadedRequest::from_protobuf(&bytes).map_err(|e| {
        let (at, m) = crate::load::proto_error(e, bytes.len(), "the request");
        ConvertError::Convert(format!("request, byte {at}: {m}"))
    })
}

/// Converts the cedar-policy request `r` to a [`Request`], attribute by attribute. No theorem
/// covers this conversion; [`request_protobuf`] encodes the request for the kernel's protobuf
/// loader, which is proved.
pub fn request(r: &cedar_policy::Request) -> Result<Request, ConvertError> {
    let (Some(p), Some(a), Some(res), Some(c)) =
        (r.principal(), r.action(), r.resource(), r.context())
    else {
        return err("partial request");
    };
    Ok(Request {
        principal: uid(p),
        action: uid(a),
        resource: uid(res),
        context: context(c)?,
    })
}

fn varint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push((n as u8) | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

fn field(out: &mut Vec<u8>, num: u64, bytes: &[u8]) {
    varint(out, (num << 3) | 2);
    varint(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

/// Encodes `schema` and `policies` as the protobuf `ValidationRequest` of cedar-spec's FFI
/// (schema = 1, policies = 2), the input of `cedarc --full` and `cedarc --decision`.
pub fn validation_request(
    schema: &cedar_policy::Schema,
    policies: &cedar_policy::PolicySet,
) -> Result<Vec<u8>, ConvertError> {
    let s = schema
        .encode()
        .map_err(|e| ConvertError::Convert(format!("schema: {e}")))?;
    let p = policies
        .encode()
        .map_err(|e| ConvertError::Convert(format!("policies: {e}")))?;
    let mut out = Vec::with_capacity(s.len() + p.len() + 16);
    field(&mut out, 1, &s);
    field(&mut out, 2, &p);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::IpNet;

    #[test]
    fn extension_strings() {
        assert_eq!(
            ext_value("decimal(\"1.2300\")").unwrap(),
            Value::Decimal(12300)
        );
        assert_eq!(
            ext_value("decimal(\"-0.0001\")").unwrap(),
            Value::Decimal(-1)
        );
        assert!(ext_value("decimal(\"1\")").is_err());
        assert!(ext_value("datetime(\"1970-01-01\") x").is_err());
        assert_eq!(
            ext_value("duration(\"-5ms\")").unwrap(),
            Value::Duration(-5)
        );
        assert_eq!(
            ext_value("datetime(\"1970-01-01\").offset(duration(\"86400000ms\"))").unwrap(),
            Value::Datetime(86_400_000)
        );
        assert_eq!(
            ext_value("ip(\"10.0.0.1/24\")").unwrap(),
            Value::Ip(IpNet::v4(0x0A00_0001, 24).unwrap())
        );
    }

    /// The strings cedar-policy prints for extension values are the ones
    /// `ext_value` parses.
    #[test]
    fn extension_values_from_cedar() {
        let e = |s: &str| {
            let r: RestrictedExpression = s.parse().unwrap();
            let c = cedar_policy::Context::from_pairs([("x".to_string(), r)]).unwrap();
            context(&c).unwrap().remove("x").unwrap()
        };
        assert_eq!(e("decimal(\"-12.5\")"), Value::Decimal(-125_000));
        assert_eq!(
            e("ip(\"192.168.0.1\")"),
            Value::Ip(IpNet::v4(0xC0A8_0001, 32).unwrap())
        );
        assert_eq!(e("ip(\"::1/64\")"), Value::Ip(IpNet::v6(1, 64).unwrap()));
        assert_eq!(e("duration(\"1h2ms\")"), Value::Duration(3_600_002));
        assert_eq!(e("datetime(\"1970-01-02\")"), Value::Datetime(86_400_000));
        assert_eq!(
            e("datetime(\"1969-12-31T23:59:59.999Z\")"),
            Value::Datetime(-1)
        );
    }

    const ENTITIES: &str = r#"[
      {"uid":{"type":"User","id":"a"},"attrs":{"n":1,"s":"x","b":true,
        "set":[1,2],"rec":{"k":{"__entity":{"type":"User","id":"b"}}},
        "d":{"__extn":{"fn":"decimal","arg":"1.5"}},
        "ip":{"__extn":{"fn":"ip","arg":"10.0.0.1/24"}},
        "dt":{"__extn":{"fn":"datetime","arg":"1970-01-02"}},
        "du":{"__extn":{"fn":"duration","arg":"1h2ms"}}},
        "parents":[{"type":"Group","id":"g"}],"tags":{"t":"v","u":[true]}},
      {"uid":{"type":"User","id":"b"},"attrs":{},"parents":[{"type":"Group","id":"g"}]},
      {"uid":{"type":"Group","id":"g"},"attrs":{},"parents":[]},
      {"uid":{"type":"NS::T","id":"quo\"te"},"attrs":{"e":[]},"parents":[]}
    ]"#;

    #[test]
    fn store_by_protobuf_equals_direct() {
        let es = cedar_policy::Entities::from_json_str(ENTITIES, None).unwrap();
        let p = unchecked_store(&es).unwrap();
        let d = unchecked_store_direct(&es).unwrap();
        assert_eq!(p.canonical(), d.canonical());
    }

    #[test]
    fn loaded_request_equals_value() {
        use std::str::FromStr;
        let u = |s| cedar_policy::EntityUid::from_str(s).unwrap();
        let ctx = cedar_policy::Context::from_json_str(
            r#"{"n":1,"s":"x","l":[1,2],"r":{"k":true},
                "d":{"__extn":{"fn":"decimal","arg":"1.5"}}}"#,
            None,
        )
        .unwrap();
        let r = cedar_policy::Request::new(
            u(r#"User::"a""#),
            u(r#"Action::"go""#),
            u(r#"NS::T::"x""#),
            ctx,
            None,
        )
        .unwrap();
        let p = loaded_request(&r).unwrap();
        let d = crate::request::LoadedRequest::new(&request(&r).unwrap()).unwrap();
        assert_eq!(p.parts().1, d.parts().1);
        assert_eq!(p.parts().0, d.parts().0);
    }
}
