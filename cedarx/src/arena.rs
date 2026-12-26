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

//! Byte arenas, the value layout, and the value operations the VM needs.
//!
//! The per-value layout is the one of `spec/CedarxSpec/Exec/Arena.lean` (tag byte, then the
//! payload, all little-endian):
//!
//! ```text
//! 0 bool : [u8]
//! 1 int  : [i64]
//! 2 str  : [u32 len][len bytes]
//! 3 uid  : [u32 tlen][tlen bytes][u32 elen][elen bytes]   -- type is encName
//! 4 set  : [u32 count][count × u32 elem addr]
//! 5 rec  : [u32 count][count × (u32 key addr, u32 val addr)]
//! 6 ip   : [u8 v6][u8 prefix][u64 hi][u64 lo]
//! 7 decimal, 8 datetime, 9 duration : [i64]
//! ```
//!
//! What differs from the Lean VM is the addressing. An [`Addr`] is a `u32` whose
//! top two bits select one of four segments: the entity store, the packed
//! request, the program's literals, and the per-run working arena. The low 30
//! bits are the byte offset in that segment. A composite value may point into
//! any segment, so the VM pushes the address of a store attribute, a request
//! variable or a literal without copying it; the Lean VM copies all three into
//! one arena. A segment holds at most 2^30 bytes.
//!
//! The readers and value operations are in the kernel crate
//! (`cedarx_kernel::mem`). Three invariants hold for every value in every
//! segment, and they rely on them:
//! - an element or field of a set or record has a smaller address;
//! - a set has no two equal elements (`ref_eq`);
//! - a record's fields are sorted by key bytes, with no duplicate key.
//!
//! The packers of the kernel (`cedarx_kernel::pack`) establish them for
//! stores and requests; the functions here convert [`Value`]s to the kernel's
//! `PValue` and call them. The VM establishes them for `mkset`/`mkrec`, and
//! `program.rs` for the literals.

#![cfg_attr(not(feature = "internals"), allow(dead_code, unused_imports))]

use cedarx_kernel::PValue;

use crate::value::{IpNet, Value, record_to_pvalue};

pub use cedarx_kernel::mem::{
    OFF_MASK, SEG_LITS, SEG_MAX, SEG_REQUEST, SEG_SHIFT, SEG_STORE, SEG_WORK, TAG_BOOL, TAG_DEC,
    TAG_DT, TAG_DUR, TAG_INT, TAG_IP, TAG_REC, TAG_SET, TAG_STR, TAG_UID,
};

/// A tagged address: segment in bits 30–31, byte offset in bits 0–29.
pub type Addr = u32;

/// Maximum nesting depth of a packed set or record.
pub const MAX_DEPTH: u32 = cedarx_kernel::MAX_DEPTH;

/// An append-only arena for one segment.
#[derive(Clone, Debug)]
pub struct ArenaBuf {
    base: u32,
    pub(crate) data: Vec<u8>,
}

impl ArenaBuf {
    pub fn new(seg: u32) -> Self {
        ArenaBuf {
            base: seg << SEG_SHIFT,
            data: Vec::new(),
        }
    }

    pub fn from_vec(seg: u32, data: Vec<u8>) -> Self {
        ArenaBuf {
            base: seg << SEG_SHIFT,
            data,
        }
    }

    /// The segment of this arena.
    #[inline(always)]
    pub(crate) fn seg(&self) -> u32 {
        self.base >> SEG_SHIFT
    }

    pub fn clear(&mut self) {
        self.data.clear();
    }

    /// Cut the arena back to `len` bytes, dropping the values pushed after
    /// that length. Does nothing if the arena is not longer than `len`.
    pub fn truncate(&mut self, len: usize) {
        self.data.truncate(len);
    }

    /// The address of the next value; only meaningful while `fits`.
    #[inline(always)]
    fn next(&self) -> Addr {
        self.base | self.data.len() as u32
    }

    /// Every offset written so far is below `SEG_MAX`.
    #[inline(always)]
    pub fn fits(&self) -> bool {
        self.data.len() <= SEG_MAX
    }

    #[inline(always)]
    fn u32(&mut self, v: u32) {
        self.data.extend_from_slice(&v.to_le_bytes());
    }

    #[inline(always)]
    pub fn push_bool(&mut self, b: bool) -> Addr {
        let a = self.next();
        self.data.extend_from_slice(&[TAG_BOOL, b as u8]);
        a
    }

    #[inline(always)]
    pub fn push_int(&mut self, i: i64) -> Addr {
        self.push_num(TAG_INT, i)
    }

    /// A number of tag `t` (`TAG_INT`, `TAG_DEC`, `TAG_DT` or `TAG_DUR`).
    #[inline(always)]
    pub fn push_num(&mut self, t: u8, i: i64) -> Addr {
        let a = self.next();
        self.data.push(t);
        self.data.extend_from_slice(&i.to_le_bytes());
        a
    }

    pub fn push_str(&mut self, s: &[u8]) -> Addr {
        let a = self.next();
        self.data.push(TAG_STR);
        self.u32(s.len() as u32);
        self.data.extend_from_slice(s);
        a
    }

    pub fn push_uid(&mut self, ty: &[u8], eid: &[u8]) -> Addr {
        let a = self.next();
        self.data.push(TAG_UID);
        self.u32(ty.len() as u32);
        self.data.extend_from_slice(ty);
        self.u32(eid.len() as u32);
        self.data.extend_from_slice(eid);
        a
    }

    pub fn push_ip(&mut self, v6: bool, pre: u8, hi: u64, lo: u64) -> Addr {
        let a = self.next();
        self.data.extend_from_slice(&[TAG_IP, v6 as u8, pre]);
        self.data.extend_from_slice(&hi.to_le_bytes());
        self.data.extend_from_slice(&lo.to_le_bytes());
        a
    }

    pub fn push_set(&mut self, elems: &[Addr]) -> Addr {
        let a = self.next();
        self.data.push(TAG_SET);
        self.u32(elems.len() as u32);
        for &e in elems {
            self.u32(e);
        }
        a
    }

    /// `fields` must be sorted by key bytes without duplicates.
    pub fn push_rec(&mut self, fields: &[(Addr, Addr)]) -> Addr {
        let a = self.next();
        self.data.push(TAG_REC);
        self.u32(fields.len() as u32);
        for &(k, v) in fields {
            self.u32(k);
            self.u32(v);
        }
        a
    }
}

/// The errors of laying out a store or a request in the memory of the VM.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum LayoutError {
    /// A segment would exceed `SEG_MAX` bytes.
    TooLarge,
    /// A value nests sets/records deeper than `MAX_DEPTH`.
    TooDeep,
    /// An invariant of the layout does not hold: the entity index built by the kernel fails its
    /// own checks, a key of the index is not a UID key, or the fields of a record are not in
    /// strictly increasing key order. The index the kernel builds passes its checks
    /// (`build_index.rs`, module documentation), and the callers in this crate lay out records
    /// from `BTreeMap`s or sort the fields first, so this is the error in place of a panic.
    Internal,
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LayoutError::TooLarge => write!(
                f,
                "cannot be laid out in the VM's memory: a segment exceeds {SEG_MAX} bytes"
            ),
            LayoutError::TooDeep => write!(
                f,
                "cannot be laid out in the VM's memory: values nest deeper than {MAX_DEPTH}"
            ),
            LayoutError::Internal => write!(f, "internal error: a layout invariant does not hold"),
        }
    }
}

impl std::error::Error for LayoutError {}

/// The little-endian `u32` at offset `o` of `d`, or `None` if `d` is too short.
pub(crate) fn le_u32(d: &[u8], o: usize) -> Option<u32> {
    d.get(o..o.checked_add(4)?)?
        .try_into()
        .ok()
        .map(u32::from_le_bytes)
}

/// The little-endian `u64` at offset `o` of `d`, or `None` if `d` is too short.
pub(crate) fn le_u64(d: &[u8], o: usize) -> Option<u64> {
    d.get(o..o.checked_add(8)?)?
        .try_into()
        .ok()
        .map(u64::from_le_bytes)
}

/// The `(v6, prefix, hi, lo)` fields of an IP value (`ipFields` in Lean).
pub fn ip_net_fields(ip: &IpNet) -> (bool, u8, u64, u64) {
    let a = ip.addr();
    (ip.is_v6(), ip.prefix(), (a >> 64) as u64, a as u64)
}

impl From<cedarx_kernel::LayoutError> for LayoutError {
    /// `Unsorted` does not arise from the callers in this crate, which lay out
    /// records from `BTreeMap`s (keys in byte order) or sort the fields first
    /// (`load.rs`, `sort_fields`); see `pack_record`. It maps to `LayoutError::Internal`.
    fn from(e: cedarx_kernel::LayoutError) -> Self {
        match e {
            cedarx_kernel::LayoutError::TooLarge => LayoutError::TooLarge,
            cedarx_kernel::LayoutError::TooDeep => LayoutError::TooDeep,
            cedarx_kernel::LayoutError::Unsorted => LayoutError::Internal,
        }
    }
}

/// Pack a kernel value with `cedarx_kernel::pack_value`.
pub(crate) fn pack_pvalue(buf: &mut ArenaBuf, v: &PValue, depth: u32) -> Result<Addr, LayoutError> {
    let seg = buf.seg();
    Ok(cedarx_kernel::pack_value(&mut buf.data, seg, v, depth)?)
}

/// Pack the UID of (type bytes, id bytes) with `cedarx_kernel::pack_uid`.
#[inline]
pub(crate) fn pack_uid(buf: &mut ArenaBuf, uid: &(Vec<u8>, Vec<u8>)) -> Result<Addr, LayoutError> {
    let seg = buf.seg();
    Ok(cedarx_kernel::pack_uid(&mut buf.data, seg, &uid.0, &uid.1)?)
}

/// Pack kernel record fields with `cedarx_kernel::pack_record_in`; `st`
/// is the kernel's stack of field addresses, kept by the caller across calls.
pub(crate) fn pack_pfields(
    buf: &mut ArenaBuf,
    fields: &Vec<(Vec<u8>, PValue)>,
    depth: u32,
    st: &mut Vec<u32>,
) -> Result<Addr, LayoutError> {
    let seg = buf.seg();
    Ok(cedarx_kernel::pack_record_in(
        &mut buf.data,
        seg,
        fields,
        depth,
        st,
    )?)
}

/// Pack a value. Sets are deduplicated; records come sorted from the
/// `BTreeMap`. The value is converted to a `PValue` and packed by the kernel.
pub fn pack_value(buf: &mut ArenaBuf, v: &Value, depth: u32) -> Result<Addr, LayoutError> {
    pack_pvalue(buf, &v.pvalue()?, depth)
}

/// Pack a record from fields in increasing key order.
///
/// # Panics
///
/// If the keys are not strictly increasing (the kernel rejects such a
/// record).
pub fn pack_record<'a>(
    buf: &mut ArenaBuf,
    fields: impl Iterator<Item = (&'a String, &'a Value)>,
    depth: u32,
) -> Result<Addr, LayoutError> {
    pack_pfields(buf, &record_to_pvalue(fields)?, depth, &mut Vec::new())
}

/// The store key of a UID (see [`cedarx_kernel::mem::uid_key`]).
pub fn uid_key_bytes(ty: &[u8], eid: &[u8]) -> Vec<u8> {
    let mut k = Vec::with_capacity(8 + ty.len() + eid.len());
    k.extend_from_slice(&(ty.len() as u32).to_le_bytes());
    k.extend_from_slice(ty);
    k.extend_from_slice(&(eid.len() as u32).to_le_bytes());
    k.extend_from_slice(eid);
    k
}

#[cfg(test)]
mod tests {
    //! The kernel packers against the packers this module had before they
    //! moved to the kernel (`reference_*`, written with the `ArenaBuf`
    //! pushes): same bytes, same addresses, same errors.

    use std::collections::BTreeMap;

    use super::*;
    use crate::value::{EntityUid, IpNet, Value};

    fn reference_value(buf: &mut ArenaBuf, v: &Value, depth: u32) -> Result<Addr, LayoutError> {
        let a = match v {
            Value::Bool(b) => buf.push_bool(*b),
            Value::Long(i) => buf.push_int(*i),
            Value::Decimal(i) => buf.push_num(TAG_DEC, *i),
            Value::Datetime(i) => buf.push_num(TAG_DT, *i),
            Value::Duration(i) => buf.push_num(TAG_DUR, *i),
            Value::String(s) => buf.push_str(s.as_bytes()),
            Value::EntityUid(u) => buf.push_uid(u.ty.encoded().as_bytes(), u.eid.as_bytes()),
            Value::Ip(ip) => {
                let (v6, pre, hi, lo) = ip_net_fields(ip);
                buf.push_ip(v6, pre, hi, lo)
            }
            Value::Set(vs) => {
                if depth >= MAX_DEPTH {
                    return Err(LayoutError::TooDeep);
                }
                let mut refs = Vec::new();
                for e in vs {
                    refs.push(reference_value(buf, e, depth + 1)?);
                }
                let d = &buf.data;
                cedarx_kernel::mem::dedup(d, d, d, d, &mut refs);
                buf.push_set(&refs)
            }
            Value::Record(m) => {
                if depth >= MAX_DEPTH {
                    return Err(LayoutError::TooDeep);
                }
                reference_record(buf, m, depth)?
            }
        };
        if buf.fits() {
            Ok(a)
        } else {
            Err(LayoutError::TooLarge)
        }
    }

    fn reference_record(
        buf: &mut ArenaBuf,
        m: &BTreeMap<String, Value>,
        depth: u32,
    ) -> Result<Addr, LayoutError> {
        let mut fs = Vec::new();
        for (k, v) in m {
            let ka = buf.push_str(k.as_bytes());
            let va = reference_value(buf, v, depth + 1)?;
            fs.push((ka, va));
        }
        let a = buf.push_rec(&fs);
        if buf.fits() {
            Ok(a)
        } else {
            Err(LayoutError::TooLarge)
        }
    }

    /// A deterministic generator of values (xorshift).
    struct Gen(u64);

    impl Gen {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }

        fn string(&mut self) -> String {
            // Few distinct strings, so that sets have duplicates and keys
            // share prefixes; some longer than 16 bytes.
            ["", "a", "ab", "b", "é", "Taxpreparer:/Professional", "x:y"][self.below(7) as usize]
                .to_string()
        }

        fn value(&mut self, depth: u32) -> Value {
            let k = if depth >= 4 {
                self.below(7)
            } else {
                self.below(9)
            };
            match k {
                0 => Value::Bool(self.below(2) == 0),
                1 => Value::Long(self.next() as i64 % 3),
                2 => Value::Decimal(-(self.below(3) as i64)),
                3 => Value::Datetime(self.below(3) as i64),
                4 => Value::String(self.string()),
                5 => Value::EntityUid(EntityUid::parse_type(
                    ["User", "A::B", "Taxpreparer::Client"][self.below(3) as usize],
                    self.string(),
                )),
                6 => Value::Ip(if self.below(2) == 0 {
                    IpNet::v4(self.below(4) as u32, 32).unwrap()
                } else {
                    IpNet::v6(u128::MAX - self.below(4) as u128, 64).unwrap()
                }),
                7 => Value::Set((0..self.below(5)).map(|_| self.value(depth + 1)).collect()),
                _ => Value::Record(self.record(depth + 1)),
            }
        }

        fn record(&mut self, depth: u32) -> BTreeMap<String, Value> {
            (0..self.below(5))
                .map(|_| (self.string(), self.value(depth)))
                .collect()
        }
    }

    #[test]
    fn kernel_packers_match_reference() {
        let mut g = Gen(0x9E37_79B9_7F4A_7C15);
        for _ in 0..5000 {
            let seg = g.below(4) as u32;
            let (mut new, mut old) = (ArenaBuf::new(seg), ArenaBuf::new(seg));
            // A prefix, so that addresses are not all small.
            for b in [&mut new, &mut old] {
                b.push_str(b"prefix");
            }
            if g.below(2) == 0 {
                let v = g.value(0);
                assert_eq!(
                    pack_value(&mut new, &v, 0),
                    reference_value(&mut old, &v, 0),
                    "{v:?}"
                );
            } else {
                let m = g.record(0);
                assert_eq!(
                    pack_record(&mut new, m.iter(), 0),
                    reference_record(&mut old, &m, 0),
                    "{m:?}"
                );
            }
            assert_eq!(new.data, old.data);
        }
    }

    #[test]
    fn depth_limit() {
        // `MAX_DEPTH` nested sets pack; one more is too deep, as in the
        // reference.
        for (n, ok) in [(MAX_DEPTH, true), (MAX_DEPTH + 1, false)] {
            let mut v = Value::Long(1);
            for i in 0..n {
                v = if i % 2 == 0 {
                    Value::Set(vec![v])
                } else {
                    Value::Record(BTreeMap::from([("k".to_string(), v)]))
                };
            }
            let (mut new, mut old) = (ArenaBuf::new(SEG_WORK), ArenaBuf::new(SEG_WORK));
            let r = pack_value(&mut new, &v, 0);
            assert_eq!(r.is_ok(), ok);
            assert_eq!(r, reference_value(&mut old, &v, 0));
            if !ok {
                assert_eq!(r, Err(LayoutError::TooDeep));
            }
        }
    }

    #[test]
    fn short_reads_are_none() {
        assert_eq!(le_u32(&[1, 0, 0, 0, 9], 0), Some(1));
        assert_eq!(le_u32(&[1, 0, 0], 0), None);
        assert_eq!(le_u32(&[1, 0, 0, 0], usize::MAX), None);
        assert_eq!(le_u64(&[1, 0, 0, 0, 0, 0, 0, 0], 0), Some(1));
        assert_eq!(le_u64(&[1, 0, 0, 0, 0, 0, 0], 0), None);
    }

    #[test]
    fn unsorted_record_is_an_error() {
        let (a, b) = ("b".to_string(), "a".to_string());
        let v = Value::Long(0);
        let r = pack_record(
            &mut ArenaBuf::new(SEG_WORK),
            [(&a, &v), (&b, &v)].into_iter(),
            0,
        );
        assert_eq!(r, Err(LayoutError::Internal));
    }
}
