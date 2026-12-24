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

//! The value packers: they write Cedar values into one segment, in the layout
//! of `mem`, and return their addresses `(seg << 30) | offset`. The `_in`
//! variants take a caller-owned stack for the field addresses of records, so
//! that a caller packing many values allocates it once.
//!
//! They establish the invariants `mem` states for every segment: an element or
//! field of a set or record is written before it; the elements of a set go
//! through `mem::dedup_sum`; the fields of a record are checked to be sorted by key
//! bytes with no duplicate key ([`LayoutError::Unsorted`]).
//!
//! On failure ([`LayoutError`]) the segment holds a prefix of what would have been
//! written; the callers discard it.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::mem::lemma_seg_max;
use crate::mem::{
    SEG_MAX, SEG_SHIFT, TAG_BOOL, TAG_DEC, TAG_DT, TAG_DUR, TAG_INT, TAG_IP, TAG_REC, TAG_SET,
    TAG_STR, TAG_UID, dedup_sum, push_u32, push_u64,
};

/// Maximum nesting depth of a packed set or record.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const MAX_DEPTH: u32 = 256;

/// A Cedar value as the packers take it. Decimals, datetimes and durations
/// are their `i64` representation (`Decimal`, `Datetime`, `Duration`), each
/// with its own tag; the type of a UID is its encoded
/// name (`encName`); an IP value is `(v6, prefix, hi, lo)`, the high and low
/// 64 bits of the address. Set elements may repeat; record fields must be
/// sorted by key bytes with no duplicate key.
// No `Clone` under Verus: its derived `clone` on this recursive type is a
// cycle Verus rejects.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub enum PValue {
    Bool(bool),
    Long(i64),
    Decimal(i64),
    Datetime(i64),
    Duration(i64),
    Str(Vec<u8>),
    Uid(Vec<u8>, Vec<u8>),
    Ip(bool, u8, u64, u64),
    Set(Vec<PValue>),
    Record(Vec<(Vec<u8>, PValue)>),
}

/// Why a packer failed.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum LayoutError {
    /// The segment would exceed `SEG_MAX` bytes.
    TooLarge,
    /// Sets and records nest deeper than `MAX_DEPTH`.
    TooDeep,
    /// The fields of a record are not sorted by key bytes, or a key repeats.
    Unsorted,
}

/// `n` more bytes fit in the segment.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (buf.len() <= SEG_MAX && n <= SEG_MAX - buf.len())
))]
#[inline(always)]
fn room(buf: &Vec<u8>, n: usize) -> bool {
    buf.len() <= SEG_MAX && n <= SEG_MAX - buf.len()
}

/// The address of the next value of the segment.
#[inline(always)]
fn next_addr(buf: &Vec<u8>, seg: u32) -> u32 {
    (seg << SEG_SHIFT) | (buf.len() as u32)
}

/// Append `n` zero bytes; the offset of the first. The caller overwrites
/// them (one `resize` instead of `n` pushes, each checking the capacity).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(buf).len() + n <= SEG_MAX
    ensures r == old(buf).len(), final(buf).len() == old(buf).len() + n
))]
#[inline(always)]
fn grow(buf: &mut Vec<u8>, n: usize) -> usize {
    let o = buf.len();
    buf.resize(o + n, 0);
    o
}

/// Write `x` at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o + 4 <= old(buf).len()
    ensures final(buf).len() == old(buf).len()
))]
#[inline(always)]
fn wr_u32(buf: &mut Vec<u8>, o: usize, x: u32) {
    buf[o] = (x & 0xFF) as u8;
    buf[o + 1] = ((x >> 8) & 0xFF) as u8;
    buf[o + 2] = ((x >> 16) & 0xFF) as u8;
    buf[o + 3] = ((x >> 24) & 0xFF) as u8;
}

/// Append `[u32 len][len bytes]`. The bytes are appended by
/// `extend_from_slice` (a `memcpy`), which takes `s` as a slice; Verus
/// (`vstd::std_specs::vec`) and Aeneas (`alloc.vec.Vec.extend_from_slice`)
/// both model it. A loop of `push`es is slower on request packing with
/// namespaced type names.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires s.len() <= SEG_MAX
    ensures final(buf).len() == old(buf).len() + 4 + s.len()
))]
#[inline(always)]
fn push_lstr(buf: &mut Vec<u8>, s: &Vec<u8>) {
    proof! { lemma_seg_max(); }
    push_u32(buf, s.len() as u32);
    buf.extend_from_slice(s);
}

/// Write the words `ws[b..b+n]` at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires b + n <= ws.len(), o + 4 * n <= old(buf).len()
    ensures final(buf).len() == old(buf).len()
))]
#[inline(always)]
fn wr_words(buf: &mut Vec<u8>, o: usize, ws: &Vec<u32>, b: usize, n: usize) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, b + n <= ws.len(), o + 4 * n <= buf.len(), buf.len() == old(buf).len(),
        decreases n - i
    ))]
    while i < n {
        wr_u32(buf, o + 4 * i, ws[b + i]);
        i += 1;
    }
}

/// `a < b` in the lexicographic order of bytes (`mem::bytes_cmp(a, b) == 0`
/// on whole vectors).
#[inline(always)]
fn key_lt(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n <= a.len(), n <= b.len(),
        decreases n - i
    ))]
    while i < n {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    a.len() < b.len()
}

/// Pack the number `i` with tag `t` (`TAG_INT`, `TAG_DEC`, `TAG_DT` or
/// `TAG_DUR`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX
))]
#[inline(always)]
fn pack_num(buf: &mut Vec<u8>, seg: u32, t: u8, i: i64) -> Result<u32, LayoutError> {
    if !room(buf, 9) {
        return Err(LayoutError::TooLarge);
    }
    let a = next_addr(buf, seg);
    buf.push(t);
    push_u64(buf, i as u64);
    Ok(a)
}

/// Pack the string `s`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX
))]
pub fn pack_str(buf: &mut Vec<u8>, seg: u32, s: &Vec<u8>) -> Result<u32, LayoutError> {
    proof! { lemma_seg_max(); }
    if s.len() > SEG_MAX || !room(buf, 5 + s.len()) {
        return Err(LayoutError::TooLarge);
    }
    let a = next_addr(buf, seg);
    buf.push(TAG_STR);
    push_lstr(buf, s);
    Ok(a)
}

/// Pack the UID of type `ty` (the encoded name) and id `eid`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX
))]
pub fn pack_uid(
    buf: &mut Vec<u8>,
    seg: u32,
    ty: &Vec<u8>,
    eid: &Vec<u8>,
) -> Result<u32, LayoutError> {
    proof! { lemma_seg_max(); }
    if ty.len() > SEG_MAX || eid.len() > SEG_MAX || !room(buf, 9 + ty.len() + eid.len()) {
        return Err(LayoutError::TooLarge);
    }
    let a = next_addr(buf, seg);
    buf.push(TAG_UID);
    push_lstr(buf, ty);
    push_lstr(buf, eid);
    Ok(a)
}

/// Pack the value `v`, nested in `depth` sets and records.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX
))]
pub fn pack_value(buf: &mut Vec<u8>, seg: u32, v: &PValue, depth: u32) -> Result<u32, LayoutError> {
    let mut st: Vec<u32> = Vec::new();
    pack_value_in(buf, seg, v, depth, &mut st)
}

/// Pack the record of the fields `fs`, nested in `depth` sets and records.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX
))]
pub fn pack_record(
    buf: &mut Vec<u8>,
    seg: u32,
    fs: &Vec<(Vec<u8>, PValue)>,
    depth: u32,
) -> Result<u32, LayoutError> {
    let mut st: Vec<u32> = Vec::new();
    pack_record_in(buf, seg, fs, depth, &mut st)
}

/// [`pack_value`], with `st` as the stack of the field addresses of the
/// records being packed. `st` is left as it was, except on an error; a caller
/// that packs many values passes the same `st` to all, so that its buffer is
/// allocated once.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX && final(st).len() == old(st).len()
    decreases v
))]
pub fn pack_value_in(
    buf: &mut Vec<u8>,
    seg: u32,
    v: &PValue,
    depth: u32,
    st: &mut Vec<u32>,
) -> Result<u32, LayoutError> {
    match v {
        PValue::Bool(b) => {
            if !room(buf, 2) {
                return Err(LayoutError::TooLarge);
            }
            let a = next_addr(buf, seg);
            buf.push(TAG_BOOL);
            buf.push(if *b { 1 } else { 0 });
            Ok(a)
        }
        PValue::Long(i) => pack_num(buf, seg, TAG_INT, *i),
        PValue::Decimal(i) => pack_num(buf, seg, TAG_DEC, *i),
        PValue::Datetime(i) => pack_num(buf, seg, TAG_DT, *i),
        PValue::Duration(i) => pack_num(buf, seg, TAG_DUR, *i),
        PValue::Str(s) => pack_str(buf, seg, s),
        PValue::Uid(ty, eid) => pack_uid(buf, seg, ty, eid),
        PValue::Ip(v6, pre, hi, lo) => {
            if !room(buf, 19) {
                return Err(LayoutError::TooLarge);
            }
            let a = next_addr(buf, seg);
            buf.push(TAG_IP);
            buf.push(if *v6 { 1 } else { 0 });
            buf.push(*pre);
            push_u64(buf, *hi);
            push_u64(buf, *lo);
            Ok(a)
        }
        PValue::Set(vs) => pack_set_in(buf, seg, vs, depth, st),
        PValue::Record(fs) => pack_record_in(buf, seg, fs, depth, st),
    }
}

/// Pack the set of the values `vs`, nested in `depth` sets and records:
/// the elements, then the set of their addresses without duplicates. The
/// addresses are in a vector of their own, which `mem::dedup_sum` takes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX && final(st).len() == old(st).len()
    decreases vs
))]
pub fn pack_set_in(
    buf: &mut Vec<u8>,
    seg: u32,
    vs: &Vec<PValue>,
    depth: u32,
    st: &mut Vec<u32>,
) -> Result<u32, LayoutError> {
    if depth >= MAX_DEPTH {
        return Err(LayoutError::TooDeep);
    }
    let n = vs.len();
    let mut refs: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == vs.len(), depth < MAX_DEPTH, refs.len() == i,
            st.len() == old(st).len(),
        decreases n - i
    ))]
    while i < n {
        proof! { assert(decreases_to!(vs => vs[i as int])); }
        let e = pack_value_in(buf, seg, &vs[i], depth + 1, st)?;
        refs.push(e);
        i += 1;
    }
    {
        let b: &Vec<u8> = buf;
        dedup_sum(b, b, b, b, &mut refs);
    }
    proof! { lemma_seg_max(); }
    if refs.len() > SEG_MAX / 4 || !room(buf, 5 + 4 * refs.len()) {
        return Err(LayoutError::TooLarge);
    }
    let a = next_addr(buf, seg);
    let o = grow(buf, 5 + 4 * refs.len());
    buf[o] = TAG_SET;
    wr_u32(buf, o + 1, refs.len() as u32);
    wr_words(buf, o + 5, &refs, 0, refs.len());
    Ok(a)
}

/// Pack the record of the fields `fs`, nested in `depth` sets and records:
/// for each field, the key string and the value, then the record. The key
/// and value addresses are pushed on `st` and popped when the record is
/// written.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(_) ==> final(buf).len() <= SEG_MAX && final(st).len() == old(st).len()
    decreases fs
))]
pub fn pack_record_in(
    buf: &mut Vec<u8>,
    seg: u32,
    fs: &Vec<(Vec<u8>, PValue)>,
    depth: u32,
    st: &mut Vec<u32>,
) -> Result<u32, LayoutError> {
    if depth >= MAX_DEPTH {
        return Err(LayoutError::TooDeep);
    }
    let base = st.len();
    let n = fs.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == fs.len(), depth < MAX_DEPTH, base == old(st).len(),
            st.len() == base + 2 * i,
        decreases n - i
    ))]
    while i < n {
        let k = &fs[i].0;
        if i > 0 {
            let p = &fs[i - 1].0;
            if !key_lt(p, k) {
                return Err(LayoutError::Unsorted);
            }
        }
        let ka = pack_str(buf, seg, k)?;
        proof! { assert(decreases_to!(fs => fs[i as int])); }
        let va = pack_value_in(buf, seg, &fs[i].1, depth + 1, st)?;
        st.push(ka);
        st.push(va);
        i += 1;
    }
    proof! { lemma_seg_max(); }
    let m = st.len() - base;
    if m > SEG_MAX / 4 || !room(buf, 5 + 4 * m) {
        return Err(LayoutError::TooLarge);
    }
    let a = next_addr(buf, seg);
    let o = grow(buf, 5 + 4 * m);
    buf[o] = TAG_REC;
    wr_u32(buf, o + 1, (m / 2) as u32);
    wr_words(buf, o + 5, st, base, m);
    st.truncate(base);
    Ok(a)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn rec(keys: &[&[u8]]) -> Vec<(Vec<u8>, PValue)> {
        let mut fs = Vec::new();
        for k in keys {
            fs.push((k.to_vec(), PValue::Bool(true)));
        }
        fs
    }

    #[test]
    fn record_keys_must_increase() {
        let mut buf = Vec::new();
        assert!(pack_record(&mut buf, 1, &rec(&[b"", b"a", b"ab", b"b"]), 0).is_ok());
        for keys in [&[&b"b"[..], b"a"][..], &[b"a", b"a"], &[b"ab", b"a"]] {
            assert_eq!(
                pack_record(&mut buf, 1, &rec(keys), 0),
                Err(LayoutError::Unsorted)
            );
        }
    }

    #[test]
    fn layout_and_address() {
        let mut buf = vec![0u8; 3];
        let v = PValue::Set(vec![
            PValue::Long(-1),
            PValue::Long(-1),
            PValue::Str(b"k".to_vec()),
        ]);
        let a = pack_value(&mut buf, 2, &v, 0).unwrap();
        // Long at 3, long at 12, string at 21, set at 27; the two equal
        // longs are one element.
        assert_eq!(a, (2 << 30) | 27);
        assert_eq!(
            &buf[27..],
            &[TAG_SET, 2, 0, 0, 0, 3, 0, 0, 0x80, 21, 0, 0, 0x80]
        );
        assert_eq!(
            pack_value(&mut buf, 0, &v, MAX_DEPTH),
            Err(LayoutError::TooDeep)
        );
    }
}
