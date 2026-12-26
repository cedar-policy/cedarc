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

//! Cedar values, entities and requests as the VM's callers give them.
//!
//! These are plain data. [`crate::UncheckedStore`] and [`crate::LoadedRequest`] convert
//! them to the kernel's [`PValue`] and pack that into byte arenas once; the VM
//! never reads these types.

use std::collections::BTreeMap;
use std::fmt;

use cedarx_kernel::PValue;

use crate::arena::{LayoutError, MAX_DEPTH};

/// The name of an entity type. It is stored as an encoded string: each path component and the
/// basename, with every `:` doubled, joined by `:/`. For a type without a namespace, this is the
/// basename itself. `Display` prints the name in Cedar syntax.
///
/// In the Lean spec, the encoding is `encName` (`spec/CedarxSpec/Exec/Arena.lean`).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EntityTypeName(String);

fn esc(out: &mut String, s: &str) {
    for c in s.chars() {
        if c == ':' {
            out.push_str("::");
        } else {
            out.push(c);
        }
    }
}

impl EntityTypeName {
    /// Builds the type name `path₁::…::pathₙ::basename`.
    pub fn from_components<'a>(path: impl IntoIterator<Item = &'a str>, basename: &str) -> Self {
        let mut out = String::new();
        for p in path {
            esc(&mut out, p);
            out.push_str(":/");
        }
        esc(&mut out, basename);
        EntityTypeName(out)
    }

    /// Parses a type name in Cedar syntax, `A::B::C` (path `A`, `B`, basename `C`). The components
    /// are not checked to be Cedar identifiers.
    pub fn parse(s: &str) -> Self {
        let parts: Vec<&str> = s.split("::").collect();
        // `split` yields at least one part.
        let Some((base, path)) = parts.split_last() else {
            return Self::from_components([], s);
        };
        Self::from_components(path.iter().copied(), base)
    }

    /// The type of an encoded string (see the type documentation), not checked.
    pub(crate) fn from_encoded(s: String) -> Self {
        EntityTypeName(s)
    }

    /// Returns the encoded string (see the type documentation).
    pub fn encoded(&self) -> &str {
        &self.0
    }
}

/// Cedar syntax: the path components and the basename, joined by `::`.
impl fmt::Display for EntityTypeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // `:` is doubled in a component and `:/` separates two (`from_components`).
        let mut cs = self.0.chars().peekable();
        while let Some(c) = cs.next() {
            match (c, cs.peek()) {
                (':', Some(':')) => {
                    cs.next();
                    f.write_str(":")?;
                }
                (':', Some('/')) => {
                    cs.next();
                    f.write_str("::")?;
                }
                _ => write!(f, "{c}")?,
            }
        }
        Ok(())
    }
}

impl fmt::Debug for EntityTypeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

/// An entity UID.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EntityUid {
    /// The entity type.
    pub ty: EntityTypeName,
    /// The entity id.
    pub eid: String,
}

impl EntityUid {
    /// Builds the UID of type `ty` and id `eid`.
    pub fn new(ty: EntityTypeName, eid: impl Into<String>) -> Self {
        EntityUid {
            ty,
            eid: eid.into(),
        }
    }

    /// Builds the UID of type `ty`, in Cedar syntax ([`EntityTypeName::parse`]), and id `eid`. For
    /// example, `EntityUid::parse_type("A::User", "alice")`.
    pub fn parse_type(ty: &str, eid: impl Into<String>) -> Self {
        Self::new(EntityTypeName::parse(ty), eid)
    }
}

/// Cedar syntax, `Type::"id"`, with the id escaped as Cedar escapes it.
impl fmt::Display for EntityUid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::\"{}\"", self.ty, self.eid.escape_debug())
    }
}

/// An IPv4 or IPv6 address with a prefix length, as Cedar's `ipaddr` extension
/// holds it: the address is not masked, and an address written without a
/// prefix has the full width as its prefix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IpNet {
    v6: bool,
    prefix: u8,
    addr: u128,
}

impl IpNet {
    /// Builds an IPv4 network from the address `addr` and the prefix length `prefix`; `None` if
    /// `prefix > 32`.
    pub fn v4(addr: u32, prefix: u8) -> Option<Self> {
        (prefix <= 32).then_some(IpNet {
            v6: false,
            prefix,
            addr: addr as u128,
        })
    }

    /// Builds an IPv6 network from the address `addr` and the prefix length `prefix`; `None` if
    /// `prefix > 128`.
    pub fn v6(addr: u128, prefix: u8) -> Option<Self> {
        (prefix <= 128).then_some(IpNet {
            v6: true,
            prefix,
            addr,
        })
    }

    pub fn is_v6(&self) -> bool {
        self.v6
    }

    pub fn prefix(&self) -> u8 {
        self.prefix
    }

    pub fn addr(&self) -> u128 {
        self.addr
    }

    /// Parses an IPv4 address `a.b.c.d[/p]` or an IPv6 address `x:…[/p]`, as cedar-policy's `ip`
    /// does. The parser, from `cedar-common-kernel`, is proved equal to Cedar's (`ext_agree`).
    pub fn parse(s: &str) -> Result<Self, ExtensionParseError> {
        let err = || ExtensionParseError::new("ipaddr", s);
        let n = cedar_common_kernel::ext::ipaddr::ip(s.as_bytes(), 0, s.len()).ok_or_else(err)?;
        let (v6, prefix, hi, lo) = cedar_common_kernel::ext::ipaddr::ip_fields(&n);
        if v6 {
            IpNet::v6(((hi as u128) << 64) | lo as u128, prefix)
        } else {
            IpNet::v4(lo as u32, prefix)
        }
        .ok_or_else(err)
    }
}

/// The error of parsing a string as a value of a Cedar extension type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtensionParseError {
    /// The extension type: `decimal`, `datetime`, `duration` or `ipaddr`.
    pub extension: &'static str,
    /// The rejected string.
    pub input: String,
}

impl ExtensionParseError {
    fn new(extension: &'static str, input: &str) -> Self {
        ExtensionParseError {
            extension,
            input: input.to_string(),
        }
    }
}

impl fmt::Display for ExtensionParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} is not a valid {}", self.input, self.extension)
    }
}

impl std::error::Error for ExtensionParseError {}

/// A Cedar value. Decimals are the `i64` count of 1/10000, datetimes are milliseconds since the
/// Unix epoch, and durations are milliseconds. [`Value::decimal`], [`Value::datetime`],
/// [`Value::duration`] and [`Value::ip`] build them from Cedar's strings; the `From` impls build
/// the other kinds.
#[derive(Clone, PartialEq, Debug)]
#[non_exhaustive]
pub enum Value {
    /// A boolean.
    Bool(bool),
    /// A 64-bit integer.
    Long(i64),
    /// A string.
    String(String),
    /// An entity UID.
    EntityUid(EntityUid),
    /// A set. Duplicates are removed when the set is packed.
    Set(Vec<Value>),
    /// A record, as a map from attribute names to values.
    Record(BTreeMap<String, Value>),
    /// A decimal, as a count of 1/10000.
    Decimal(i64),
    /// A datetime, in milliseconds since the Unix epoch.
    Datetime(i64),
    /// A duration, in milliseconds.
    Duration(i64),
    /// An IP address with a prefix length.
    Ip(IpNet),
}

impl Value {
    /// Parses `s` as a Cedar decimal, as cedar-policy's `decimal` does. The parser, from
    /// `cedar-common-kernel`, is proved equal to Cedar's (`ext_agree`).
    pub fn decimal(s: &str) -> Result<Value, ExtensionParseError> {
        cedar_common_kernel::ext::decimal::parse(s.as_bytes(), 0, s.len())
            .map(Value::Decimal)
            .ok_or_else(|| ExtensionParseError::new("decimal", s))
    }

    /// Parses `s` as a Cedar datetime, as cedar-policy's `datetime` does. The parser, from
    /// `cedar-common-kernel`, is proved equal to Cedar's (`ext_agree`).
    pub fn datetime(s: &str) -> Result<Value, ExtensionParseError> {
        cedar_common_kernel::ext::datetime::parse(s.as_bytes(), 0, s.len())
            .map(Value::Datetime)
            .ok_or_else(|| ExtensionParseError::new("datetime", s))
    }

    /// Parses `s` as a Cedar duration, as cedar-policy's `duration` does. The parser, from
    /// `cedar-common-kernel`, is proved equal to Cedar's (`ext_agree`).
    pub fn duration(s: &str) -> Result<Value, ExtensionParseError> {
        cedar_common_kernel::ext::datetime::duration_parse(s.as_bytes(), 0, s.len())
            .map(Value::Duration)
            .ok_or_else(|| ExtensionParseError::new("duration", s))
    }

    /// Parses `s` as a Cedar IP address ([`IpNet::parse`]).
    pub fn ip(s: &str) -> Result<Value, ExtensionParseError> {
        IpNet::parse(s).map(Value::Ip)
    }
}

impl From<bool> for Value {
    fn from(b: bool) -> Self {
        Value::Bool(b)
    }
}

impl From<i64> for Value {
    fn from(i: i64) -> Self {
        Value::Long(i)
    }
}

impl From<String> for Value {
    fn from(s: String) -> Self {
        Value::String(s)
    }
}

impl From<&str> for Value {
    fn from(s: &str) -> Self {
        Value::String(s.to_string())
    }
}

impl From<EntityUid> for Value {
    fn from(u: EntityUid) -> Self {
        Value::EntityUid(u)
    }
}

impl From<IpNet> for Value {
    fn from(ip: IpNet) -> Self {
        Value::Ip(ip)
    }
}

impl From<Vec<Value>> for Value {
    fn from(vs: Vec<Value>) -> Self {
        Value::Set(vs)
    }
}

impl From<BTreeMap<String, Value>> for Value {
    fn from(m: BTreeMap<String, Value>) -> Self {
        Value::Record(m)
    }
}

/// An entity: its UID, attributes, direct parents and tags.
#[derive(Clone, Debug)]
pub struct Entity {
    /// The UID of the entity.
    pub uid: EntityUid,
    /// The attributes.
    pub attrs: BTreeMap<String, Value>,
    /// Direct parents. The store computes the transitive closure.
    pub parents: Vec<EntityUid>,
    /// The tags.
    pub tags: BTreeMap<String, Value>,
}

impl Entity {
    /// Creates the entity `uid` with no attributes, parents or tags.
    pub fn new(uid: EntityUid) -> Self {
        Entity {
            uid,
            attrs: BTreeMap::new(),
            parents: Vec::new(),
            tags: BTreeMap::new(),
        }
    }

    /// Returns the entity with the attribute `k` set to `v`.
    pub fn attr(mut self, k: impl Into<String>, v: impl Into<Value>) -> Self {
        self.attrs.insert(k.into(), v.into());
        self
    }

    /// Returns the entity with `p` added to its direct parents.
    pub fn parent(mut self, p: EntityUid) -> Self {
        self.parents.push(p);
        self
    }

    /// Returns the entity with the tag `k` set to `v`.
    pub fn tag(mut self, k: impl Into<String>, v: impl Into<Value>) -> Self {
        self.tags.insert(k.into(), v.into());
        self
    }
}

/// A Cedar request.
#[derive(Clone, Debug)]
pub struct Request {
    /// The principal.
    pub principal: EntityUid,
    /// The action.
    pub action: EntityUid,
    /// The resource.
    pub resource: EntityUid,
    /// The context: a record, as a map from attribute names to values.
    pub context: BTreeMap<String, Value>,
}

impl Request {
    /// Creates a request with an empty context.
    pub fn new(principal: EntityUid, action: EntityUid, resource: EntityUid) -> Self {
        Request {
            principal,
            action,
            resource,
            context: BTreeMap::new(),
        }
    }

    /// Returns the request with the context attribute `k` set to `v`.
    pub fn context(mut self, k: impl Into<String>, v: impl Into<Value>) -> Self {
        self.context.insert(k.into(), v.into());
        self
    }
}

// Conversion to the kernel's values. The `fill_*` functions overwrite a
// `PValue` in place and keep its buffers where the shapes agree, so that a
// request packed into the buffers of the previous one does not allocate.

/// Overwrite `dst` with the bytes of `s`; whether they differed. In a session,
/// consecutive requests mostly repeat type names, actions and context keys,
/// so the bytes are compared first and written only if they differ.
#[inline]
fn fill_bytes(dst: &mut Vec<u8>, s: &str) -> bool {
    let b = s.as_bytes();
    if dst[..] == *b {
        return false;
    }
    dst.clear();
    dst.extend_from_slice(b);
    true
}

#[cfg(feature = "internals")]
#[doc(hidden)]
impl EntityUid {
    /// The key of this UID in the kernel's entity store (`cedarx_kernel::uid_key`):
    /// `[u32 tlen][type][u32 elen][eid]`, lengths little-endian, with the encoded type name.
    pub fn store_key(&self) -> Vec<u8> {
        crate::arena::uid_key_bytes(self.ty.encoded().as_bytes(), self.eid.as_bytes())
    }

    /// The kernel value of this UID: the encoded type name and the id.
    pub fn to_pvalue(&self) -> PValue {
        self.pvalue()
    }
}

#[cfg(feature = "internals")]
#[doc(hidden)]
impl Value {
    /// The kernel value: decimals, datetimes and durations keep their kind; the
    /// record fields are in key order (that of the `BTreeMap`, which is the
    /// order of the key bytes); the set elements are in order. A value that nests sets and
    /// records deeper than `MAX_DEPTH` is `LayoutError::TooDeep`, found before the recursion goes
    /// deeper, so that a deep value is an error and not a stack overflow.
    pub fn to_pvalue(&self) -> Result<PValue, LayoutError> {
        self.pvalue()
    }
}

impl EntityUid {
    /// The kernel value of this UID (`to_pvalue`).
    pub(crate) fn pvalue(&self) -> PValue {
        PValue::Uid(
            self.ty.encoded().as_bytes().to_vec(),
            self.eid.as_bytes().to_vec(),
        )
    }

    /// `*dst = self.pvalue()`, reusing the buffers of `dst`.
    pub(crate) fn fill_pvalue(&self, dst: &mut PValue) {
        match dst {
            PValue::Uid(t, e) => {
                fill_bytes(t, self.ty.encoded());
                fill_bytes(e, &self.eid);
            }
            _ => *dst = self.pvalue(),
        }
    }

    /// The type and id bytes of `PValue::Uid`, into the buffers of `dst`;
    /// whether the type and whether the id differed from those of `dst`.
    pub(crate) fn fill_bytes(&self, dst: &mut (Vec<u8>, Vec<u8>)) -> (bool, bool) {
        (
            fill_bytes(&mut dst.0, self.ty.encoded()),
            fill_bytes(&mut dst.1, &self.eid),
        )
    }
}

impl Value {
    /// The kernel value (`to_pvalue`).
    pub(crate) fn pvalue(&self) -> Result<PValue, LayoutError> {
        self.to_pvalue_at(0)
    }

    /// `to_pvalue` of a value nested `depth` deep.
    fn to_pvalue_at(&self, depth: u32) -> Result<PValue, LayoutError> {
        Ok(match self {
            Value::Bool(b) => PValue::Bool(*b),
            Value::Long(i) => PValue::Long(*i),
            Value::Decimal(i) => PValue::Decimal(*i),
            Value::Datetime(i) => PValue::Datetime(*i),
            Value::Duration(i) => PValue::Duration(*i),
            Value::String(s) => PValue::Str(s.as_bytes().to_vec()),
            Value::EntityUid(u) => u.pvalue(),
            Value::Ip(ip) => {
                let (v6, pre, hi, lo) = crate::arena::ip_net_fields(ip);
                PValue::Ip(v6, pre, hi, lo)
            }
            Value::Set(vs) => {
                let d = deeper(depth)?;
                PValue::Set(
                    vs.iter()
                        .map(|v| v.to_pvalue_at(d))
                        .collect::<Result<_, _>>()?,
                )
            }
            Value::Record(m) => PValue::Record(fields_at(m.iter(), deeper(depth)?)?),
        })
    }

    /// `*dst = self.to_pvalue_at(depth)?`, reusing the buffers of `dst`.
    fn fill_pvalue(&self, dst: &mut PValue, depth: u32) -> Result<(), LayoutError> {
        match (self, &mut *dst) {
            (Value::Bool(b), PValue::Bool(d)) => *d = *b,
            (Value::Long(i), PValue::Long(d))
            | (Value::Decimal(i), PValue::Decimal(d))
            | (Value::Datetime(i), PValue::Datetime(d))
            | (Value::Duration(i), PValue::Duration(d)) => *d = *i,
            (Value::String(s), PValue::Str(d)) => {
                fill_bytes(d, s);
            }
            (Value::EntityUid(u), _) => u.fill_pvalue(dst),
            (Value::Set(vs), PValue::Set(d)) => {
                let depth = deeper(depth)?;
                d.truncate(vs.len());
                for (i, v) in vs.iter().enumerate() {
                    match d.get_mut(i) {
                        Some(e) => v.fill_pvalue(e, depth)?,
                        None => d.push(v.to_pvalue_at(depth)?),
                    }
                }
            }
            (Value::Record(m), PValue::Record(d)) => fill_fields(d, m, deeper(depth)?)?,
            _ => *dst = self.to_pvalue_at(depth)?,
        }
        Ok(())
    }
}

/// The depth of the elements of a set or record nested `depth` deep: `TooDeep` if the set or
/// record is past the packer's limit.
fn deeper(depth: u32) -> Result<u32, LayoutError> {
    if depth >= MAX_DEPTH {
        Err(LayoutError::TooDeep)
    } else {
        Ok(depth + 1)
    }
}

/// The kernel fields of a record, from fields in increasing key order.
pub(crate) fn record_to_pvalue<'a>(
    fields: impl Iterator<Item = (&'a String, &'a Value)>,
) -> Result<Vec<(Vec<u8>, PValue)>, LayoutError> {
    fields_at(fields, 0)
}

fn fields_at<'a>(
    fields: impl Iterator<Item = (&'a String, &'a Value)>,
    depth: u32,
) -> Result<Vec<(Vec<u8>, PValue)>, LayoutError> {
    fields
        .map(|(k, v)| Ok((k.as_bytes().to_vec(), v.to_pvalue_at(depth)?)))
        .collect()
}

/// `*dst = record_to_pvalue(m.iter())?`, reusing the buffers of `dst`.
pub(crate) fn fill_record(
    dst: &mut Vec<(Vec<u8>, PValue)>,
    m: &BTreeMap<String, Value>,
) -> Result<(), LayoutError> {
    fill_fields(dst, m, 0)
}

fn fill_fields(
    dst: &mut Vec<(Vec<u8>, PValue)>,
    m: &BTreeMap<String, Value>,
    depth: u32,
) -> Result<(), LayoutError> {
    dst.truncate(m.len());
    for (i, (k, v)) in m.iter().enumerate() {
        match dst.get_mut(i) {
            Some((dk, dv)) => {
                fill_bytes(dk, k);
                v.fill_pvalue(dv, depth)?;
            }
            None => dst.push((k.as_bytes().to_vec(), v.to_pvalue_at(depth)?)),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_is_cedar_syntax() {
        let ty = EntityTypeName::from_components(["A", "B"], "User");
        assert_eq!(ty.to_string(), "A::B::User");
        assert_eq!(
            EntityUid::new(ty, "al\"ice\n").to_string(),
            r#"A::B::User::"al\"ice\n""#
        );
        assert_eq!(
            EntityUid::parse_type("User", "bob").to_string(),
            r#"User::"bob""#
        );
    }
}
