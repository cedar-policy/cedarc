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
//! These are plain data. [`crate::UncheckedStore`] and [`crate::PackedRequest`] convert
//! them to the kernel's [`PValue`] and pack that into byte arenas once; the VM
//! never reads these types.

use std::collections::BTreeMap;
use std::fmt;

use cedarx_kernel::PValue;

/// An entity type name, held as the string the compiler uses for it
/// (`encName` in `spec/CedarxSpec/Exec/Arena.lean`): each path component and the basename with
/// every `:` doubled, joined by `:/`. For a type without a namespace this is the
/// basename itself.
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
    /// The type `path₁::…::pathₙ::basename`.
    pub fn from_components<'a>(path: impl IntoIterator<Item = &'a str>, basename: &str) -> Self {
        let mut out = String::new();
        for p in path {
            esc(&mut out, p);
            out.push_str(":/");
        }
        esc(&mut out, basename);
        EntityTypeName(out)
    }

    /// Parse Cedar syntax `A::B::C` (path `A`, `B`, basename `C`). Components are
    /// not checked to be Cedar identifiers.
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

    /// The encoded string (see the type documentation).
    pub fn encoded(&self) -> &str {
        &self.0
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
    pub ty: EntityTypeName,
    pub eid: String,
}

impl EntityUid {
    pub fn new(ty: EntityTypeName, eid: impl Into<String>) -> Self {
        EntityUid {
            ty,
            eid: eid.into(),
        }
    }

    /// `EntityUid::parse_type("A::User", "alice")`.
    pub fn parse_type(ty: &str, eid: impl Into<String>) -> Self {
        Self::new(EntityTypeName::parse(ty), eid)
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
    /// An IPv4 network; `None` if `prefix > 32`.
    pub fn v4(addr: u32, prefix: u8) -> Option<Self> {
        (prefix <= 32).then_some(IpNet {
            v6: false,
            prefix,
            addr: addr as u128,
        })
    }

    /// An IPv6 network; `None` if `prefix > 128`.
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

    /// Parse `a.b.c.d[/p]` or an IPv6 address `x:…[/p]` with the verified parser of
    /// `cedar-common-kernel`, which is cedar-policy's `ip`.
    pub fn parse(s: &str) -> Option<Self> {
        let n = cedar_common_kernel::ext::ipaddr::ip(s.as_bytes(), 0, s.len())?;
        let (v6, prefix, hi, lo) = cedar_common_kernel::ext::ipaddr::ip_fields(&n);
        if v6 {
            IpNet::v6(((hi as u128) << 64) | lo as u128, prefix)
        } else {
            IpNet::v4(lo as u32, prefix)
        }
    }
}

/// A Cedar value. Decimals are the `i64` count of 1/10000; datetimes are
/// milliseconds since the Unix epoch; durations are milliseconds.
#[derive(Clone, PartialEq, Debug)]
#[non_exhaustive]
pub enum Value {
    Bool(bool),
    Long(i64),
    String(String),
    EntityUid(EntityUid),
    /// Duplicates are removed when the set is packed.
    Set(Vec<Value>),
    Record(BTreeMap<String, Value>),
    Decimal(i64),
    Datetime(i64),
    Duration(i64),
    Ip(IpNet),
}

/// One entity of the store.
#[derive(Clone, Debug)]
pub struct Entity {
    pub uid: EntityUid,
    pub attrs: BTreeMap<String, Value>,
    /// Direct parents. The store computes the transitive closure.
    pub parents: Vec<EntityUid>,
    pub tags: BTreeMap<String, Value>,
}

impl Entity {
    pub fn new(uid: EntityUid) -> Self {
        Entity {
            uid,
            attrs: BTreeMap::new(),
            parents: Vec::new(),
            tags: BTreeMap::new(),
        }
    }

    pub fn attr(mut self, k: impl Into<String>, v: Value) -> Self {
        self.attrs.insert(k.into(), v);
        self
    }

    pub fn parent(mut self, p: EntityUid) -> Self {
        self.parents.push(p);
        self
    }

    pub fn tag(mut self, k: impl Into<String>, v: Value) -> Self {
        self.tags.insert(k.into(), v);
        self
    }
}

/// A Cedar request.
#[derive(Clone, Debug)]
pub struct Request {
    pub principal: EntityUid,
    pub action: EntityUid,
    pub resource: EntityUid,
    pub context: BTreeMap<String, Value>,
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

impl EntityUid {
    /// The key of this UID in the kernel's entity store (`cedarx_kernel::uid_key`):
    /// `[u32 tlen][type][u32 elen][eid]`, lengths little-endian, with the encoded type name.
    pub fn store_key(&self) -> Vec<u8> {
        crate::arena::uid_key_bytes(self.ty.encoded().as_bytes(), self.eid.as_bytes())
    }

    /// The kernel value of this UID: the encoded type name and the id.
    pub fn to_pvalue(&self) -> PValue {
        PValue::Uid(
            self.ty.encoded().as_bytes().to_vec(),
            self.eid.as_bytes().to_vec(),
        )
    }

    /// `*dst = self.to_pvalue()`, reusing the buffers of `dst`.
    pub(crate) fn fill_pvalue(&self, dst: &mut PValue) {
        match dst {
            PValue::Uid(t, e) => {
                fill_bytes(t, self.ty.encoded());
                fill_bytes(e, &self.eid);
            }
            _ => *dst = self.to_pvalue(),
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
    /// The kernel value: decimals, datetimes and durations keep their kind; the
    /// record fields are in key order (that of the `BTreeMap`, which is the
    /// order of the key bytes); the set elements are in order.
    pub fn to_pvalue(&self) -> PValue {
        match self {
            Value::Bool(b) => PValue::Bool(*b),
            Value::Long(i) => PValue::Long(*i),
            Value::Decimal(i) => PValue::Decimal(*i),
            Value::Datetime(i) => PValue::Datetime(*i),
            Value::Duration(i) => PValue::Duration(*i),
            Value::String(s) => PValue::Str(s.as_bytes().to_vec()),
            Value::EntityUid(u) => u.to_pvalue(),
            Value::Ip(ip) => {
                let (v6, pre, hi, lo) = crate::arena::ip_net_fields(ip);
                PValue::Ip(v6, pre, hi, lo)
            }
            Value::Set(vs) => PValue::Set(vs.iter().map(Value::to_pvalue).collect()),
            Value::Record(m) => PValue::Record(record_to_pvalue(m.iter())),
        }
    }

    /// `*dst = self.to_pvalue()`, reusing the buffers of `dst`.
    pub(crate) fn fill_pvalue(&self, dst: &mut PValue) {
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
                d.truncate(vs.len());
                for (i, v) in vs.iter().enumerate() {
                    match d.get_mut(i) {
                        Some(e) => v.fill_pvalue(e),
                        None => d.push(v.to_pvalue()),
                    }
                }
            }
            (Value::Record(m), PValue::Record(d)) => fill_record(d, m),
            _ => *dst = self.to_pvalue(),
        }
    }
}

/// The kernel fields of a record, from fields in increasing key order.
pub(crate) fn record_to_pvalue<'a>(
    fields: impl Iterator<Item = (&'a String, &'a Value)>,
) -> Vec<(Vec<u8>, PValue)> {
    fields
        .map(|(k, v)| (k.as_bytes().to_vec(), v.to_pvalue()))
        .collect()
}

/// `*dst = record_to_pvalue(m.iter())`, reusing the buffers of `dst`.
pub(crate) fn fill_record(dst: &mut Vec<(Vec<u8>, PValue)>, m: &BTreeMap<String, Value>) {
    dst.truncate(m.len());
    for (i, (k, v)) in m.iter().enumerate() {
        match dst.get_mut(i) {
            Some((dk, dv)) => {
                fill_bytes(dk, k);
                v.fill_pvalue(dv);
            }
            None => dst.push((k.as_bytes().to_vec(), v.to_pvalue())),
        }
    }
}
