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

//! Segments, the value layout, and the value operations the VM needs.
//!
//! The per-value layout is the one of `spec/CedarxSpec/Exec/Arena.lean` (tag byte, then the
//! payload, little-endian):
//!
//! ```text
//! 0 bool : [u8]
//! 1 int  : [i64]
//! 2 str  : [u32 len][len bytes]
//! 3 uid  : [u32 tlen][tlen bytes][u32 elen][elen bytes]   -- type is encName
//! 4 set  : [u32 count][count × u32 elem addr]
//! 5 rec  : [u32 count][count × (u32 key addr, u32 val addr)]
//! 6 ip   : [u8 v6][u8 prefix][u64 hi][u64 lo]
//! 7 decimal  : [i64]                  -- the count of 1/10000
//! 8 datetime : [i64]                  -- milliseconds since the Unix epoch
//! 9 duration : [i64]                  -- milliseconds
//! ```
//!
//! Tags 1, 7, 8 and 9 are the numbers (`is_num`): one `i64` payload, held
//! inline in a stack cell. An address is a `u32` whose top two bits select a
//! segment (the entity store, the packed request, the program's literals, the
//! working arena) and whose low 30 bits are the byte offset in it.
//!
//! Every reader is total: a read past the end of a segment returns 0, and a
//! comparison of a byte range that is not in its segment returns `false`. On
//! the segments the packers write, no read is out of range; the Lean proofs
//! assume that, and the Verus proofs do not need it.
//!
//! Invariants the packers establish, which `ref_eq` and `rec_find` rely on for
//! their meaning (not for their safety): every element or field of a set or
//! record has a smaller address than the set or record; a set has no two equal
//! elements; a record's fields are sorted by key bytes with no duplicate key.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
global size_of usize == 8;
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_BOOL: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_INT: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_STR: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_UID: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_SET: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_REC: u8 = 5;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_IP: u8 = 6;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_DEC: u8 = 7;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_DT: u8 = 8;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_DUR: u8 = 9;

/// The tags whose payload is one `i64`: `int`, `decimal`, `datetime` and
/// `duration`.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(spec_is_num)))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns spec_is_num(t)))]
#[inline(always)]
pub fn is_num(t: u8) -> bool {
    t == TAG_INT || t == TAG_DEC || t == TAG_DT || t == TAG_DUR
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SEG_SHIFT: u32 = 30;
/// The largest number of bytes a segment can hold.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SEG_MAX: usize = 1 << 30;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const OFF_MASK: u32 = 0x3FFF_FFFF;

#[cfg(verus_keep_ghost)]
verus! {
/// The values of `SEG_MAX` and `OFF_MASK`.
pub proof fn lemma_seg_max()
    ensures SEG_MAX == 0x4000_0000usize, OFF_MASK == 0x3FFF_FFFFu32,
{
    assert((1usize << 30usize) == 0x4000_0000usize) by (bit_vector);
}
}

#[cfg(verus_keep_ghost)]
verus! {
/// Spec of `off`.
pub open spec fn spec_off(a: u32) -> int {
    (a & 0x3FFF_FFFFu32) as int
}

/// Spec of `seg`.
pub open spec fn spec_seg(st: Seq<u8>, rq: Seq<u8>, li: Seq<u8>, wk: Seq<u8>, a: u32) -> Seq<u8> {
    let s = a >> 30u32;
    if s == 0 { st } else if s == 1 { rq } else if s == 2 { li } else { wk }
}

/// Spec of `rd_u8`.
pub open spec fn spec_rd_u8(s: Seq<u8>, o: int) -> u8 {
    if 0 <= o < s.len() { s[o] } else { 0 }
}

/// Spec of `rd_u32`.
pub open spec fn spec_rd_u32(s: Seq<u8>, o: int) -> u32 {
    if 0 <= o < s.len() && s.len() - o >= 4 {
        (s[o] as u32) | ((s[o + 1] as u32) << 8) | ((s[o + 2] as u32) << 16) | ((s[o + 3] as u32) << 24)
    } else {
        0
    }
}

/// Spec of `rd_u64`.
pub open spec fn spec_rd_u64(s: Seq<u8>, o: int) -> u64 {
    if 0 <= o < s.len() && s.len() - o >= 8 {
        (s[o] as u64) | ((s[o + 1] as u64) << 8) | ((s[o + 2] as u64) << 16)
            | ((s[o + 3] as u64) << 24) | ((s[o + 4] as u64) << 32) | ((s[o + 5] as u64) << 40)
            | ((s[o + 6] as u64) << 48) | ((s[o + 7] as u64) << 56)
    } else {
        0
    }
}

/// The length of the key bytes of the UID at `o` in `s` (`uid_key`): the two length words and
/// the type and identifier bytes.
pub open spec fn spec_uid_len(s: Seq<u8>, o: int) -> int {
    8 + spec_rd_u32(s, o + 1) + spec_rd_u32(s, o + 5 + spec_rd_u32(s, o + 1))
}

/// The tag of element `j` of the set at `a`.
pub open spec fn set_elem_tag(st: Seq<u8>, rq: Seq<u8>, li: Seq<u8>, wk: Seq<u8>, a: u32, j: u32) -> u8 {
    let e = spec_rd_u32(spec_seg(st, rq, li, wk, a), spec_off(a) + 5 + 4 * j);
    spec_rd_u8(spec_seg(st, rq, li, wk, e), spec_off(e))
}

/// Every element of the set at `a` is a UID (in the memory `st`, `rq`, `li`,
/// `wk`). This is the memory-dependent operand condition of `in` on a set.
pub open spec fn set_elems_uid(st: Seq<u8>, rq: Seq<u8>, li: Seq<u8>, wk: Seq<u8>, a: u32) -> bool {
    forall|j: u32| j < spec_rd_u32(spec_seg(st, rq, li, wk, a), spec_off(a) + 1)
        ==> #[trigger] set_elem_tag(st, rq, li, wk, a, j) == TAG_UID
}
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SEG_STORE: u32 = 0;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SEG_REQUEST: u32 = 1;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SEG_LITS: u32 = 2;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SEG_WORK: u32 = 3;

/// The byte offset of an address in its segment.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r < SEG_MAX, r == spec_off(a)
))]
#[inline(always)]
pub fn off(a: u32) -> usize {
    proof! {
        assert((a & 0x3FFF_FFFFu32) <= 0x3FFF_FFFFu32) by (bit_vector);
        lemma_seg_max();
    }
    (a & OFF_MASK) as usize
}

/// The segment of an address.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@ == spec_seg(st@, rq@, li@, wk@, a)
))]
#[inline(always)]
pub fn seg<'a>(
    st: &'a Vec<u8>,
    rq: &'a Vec<u8>,
    li: &'a Vec<u8>,
    wk: &'a Vec<u8>,
    a: u32,
) -> &'a Vec<u8> {
    let s = a >> SEG_SHIFT;
    proof! {
        assert(((a >> 30u32) & 2u32 == 0 && (a >> 30u32) & 1u32 == 0) == (a >> 30u32 == 0u32)) by (bit_vector);
        assert(((a >> 30u32) & 2u32 == 0 && (a >> 30u32) & 1u32 != 0) == (a >> 30u32 == 1u32)) by (bit_vector);
        assert(((a >> 30u32) & 2u32 != 0 && (a >> 30u32) & 1u32 == 0) == (a >> 30u32 == 2u32)) by (bit_vector);
    }
    // One bit at a time, not `s == 0`, `s == 1`, …: LLVM compiles that chain to a
    // jump table, an indirect branch at every read.
    if s & 2 == 0 {
        if s & 1 == 0 { st } else { rq }
    } else if s & 1 == 0 {
        li
    } else {
        wk
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_rd_u8(s@, o as int)
))]
#[inline(always)]
pub fn rd_u8(s: &Vec<u8>, o: usize) -> u8 {
    if o < s.len() { s[o] } else { 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_rd_u32(s@, o as int)
))]
#[inline(always)]
pub fn rd_u32(s: &Vec<u8>, o: usize) -> u32 {
    if o < s.len() && s.len() - o >= 4 {
        // Four indexings of `s`, not the slice form of `rd_u64`: the slice form
        // slows the decoder of `from_bytes`.
        (s[o] as u32)
            | ((s[o + 1] as u32) << 8)
            | ((s[o + 2] as u32) << 16)
            | ((s[o + 3] as u32) << 24)
    } else {
        0
    }
}

/// Append the four little-endian bytes of `x`.
#[cfg_attr(verus_keep_ghost, verus_spec(ensures final(v).len() == old(v).len() + 4))]
#[inline(always)]
pub fn push_u32(v: &mut Vec<u8>, x: u32) {
    v.push((x & 0xFF) as u8);
    v.push(((x >> 8) & 0xFF) as u8);
    v.push(((x >> 16) & 0xFF) as u8);
    v.push(((x >> 24) & 0xFF) as u8);
}

/// Append the eight little-endian bytes of `x`.
#[cfg_attr(verus_keep_ghost, verus_spec(ensures final(v).len() == old(v).len() + 8))]
#[inline(always)]
pub fn push_u64(v: &mut Vec<u8>, x: u64) {
    push_u32(v, (x & 0xFFFF_FFFF) as u32);
    push_u32(v, (x >> 32) as u32);
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_rd_u64(s@, o as int)
))]
#[inline(always)]
pub fn rd_u64(s: &Vec<u8>, o: usize) -> u64 {
    if o < s.len() && s.len() - o >= 8 {
        // One range check up front: `t` has length 8, so the eight indexings
        // below have no bounds checks and LLVM merges them into one load.
        let t = &s.as_slice()[o..o + 8];
        (t[0] as u64)
            | ((t[1] as u64) << 8)
            | ((t[2] as u64) << 16)
            | ((t[3] as u64) << 24)
            | ((t[4] as u64) << 32)
            | ((t[5] as u64) << 40)
            | ((t[6] as u64) << 48)
            | ((t[7] as u64) << 56)
    } else {
        0
    }
}

/// `s1[o1..o1+n] == s2[o2..o2+n]`, and both ranges are in their segments.
#[inline(always)]
pub fn bytes_eq(s1: &Vec<u8>, o1: usize, s2: &Vec<u8>, o2: usize, n: usize) -> bool {
    if n > s1.len() || o1 > s1.len() - n || n > s2.len() || o2 > s2.len() - n {
        return false;
    }
    if n >= 16 {
        return words_eq(s1, o1, s2, o2, n);
    }
    if n >= 8 {
        // The first and the last word of the range, which overlap below 16 bytes.
        return rd_u64(s1, o1) == rd_u64(s2, o2)
            && rd_u64(s1, o1 + n - 8) == rd_u64(s2, o2 + n - 8);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n <= s1.len(), o1 <= s1.len() - n, n <= s2.len(), o2 <= s2.len() - n,
        decreases n - i
    ))]
    while i < n {
        if s1[o1 + i] != s2[o2 + i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `bytes_eq` without the two words for 8 to 15 bytes, for the keys of `rec_eq`. With the
/// two words inlined there, LLVM spills more registers in `rec_eq`'s loop, and the entity
/// load of `cbm/oopsla/tinytodo` (which compares records, with keys of 2 to 5 bytes) is 2%
/// slower.
#[inline(always)]
pub fn bytes_eq_short(s1: &Vec<u8>, o1: usize, s2: &Vec<u8>, o2: usize, n: usize) -> bool {
    if n > s1.len() || o1 > s1.len() - n || n > s2.len() || o2 > s2.len() - n {
        return false;
    }
    if n >= 16 {
        return words_eq(s1, o1, s2, o2, n);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n <= s1.len(), o1 <= s1.len() - n, n <= s2.len(), o2 <= s2.len() - n,
        decreases n - i
    ))]
    while i < n {
        if s1[o1 + i] != s2[o2 + i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `bytes_eq` for `n >= 8` bytes in range, by 8-byte words: those at offsets 0, 8, ... below
/// `n - 8`, then the last word of the range (which may overlap the one before).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires 8 <= n, n <= s1.len(), o1 <= s1.len() - n, n <= s2.len(), o2 <= s2.len() - n
))]
#[inline(never)]
pub fn words_eq(s1: &Vec<u8>, o1: usize, s2: &Vec<u8>, o2: usize, n: usize) -> bool {
    if rd_u64(s1, o1 + n - 8) != rd_u64(s2, o2 + n - 8) {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, 8 <= n, n <= s1.len(), o1 <= s1.len() - n, n <= s2.len(), o2 <= s2.len() - n,
        decreases n - i
    ))]
    while 8 < n - i {
        if rd_u64(s1, o1 + i) != rd_u64(s2, o2 + i) {
            return false;
        }
        i += 8;
    }
    true
}

/// Lexicographic comparison of `s1[o1..o1+n1]` and `s2[o2..o2+n2]`: 0 if the
/// first is smaller, 1 if equal, 2 if greater, 3 if a range is not in its
/// segment.
pub fn bytes_cmp(s1: &Vec<u8>, o1: usize, n1: usize, s2: &Vec<u8>, o2: usize, n2: usize) -> u8 {
    if n1 > s1.len() || o1 > s1.len() - n1 || n2 > s2.len() || o2 > s2.len() - n2 {
        return 3;
    }
    let n = if n1 < n2 { n1 } else { n2 };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n <= n1, n <= n2, n1 <= s1.len(), o1 <= s1.len() - n1,
            n2 <= s2.len(), o2 <= s2.len() - n2,
        decreases n - i
    ))]
    while i < n {
        let (x, y) = (s1[o1 + i], s2[o2 + i]);
        if x < y {
            return 0;
        }
        if x > y {
            return 2;
        }
        i += 1;
    }
    if n1 < n2 {
        0
    } else if n1 == n2 {
        1
    } else {
        2
    }
}

/// The tag of the value at offset `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_rd_u8(s@, o as int)
))]
#[inline(always)]
pub fn tag_at(s: &Vec<u8>, o: usize) -> u8 {
    rd_u8(s, o)
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires o < SEG_MAX))]
#[inline(always)]
pub fn read_bool(s: &Vec<u8>, o: usize) -> bool {
    proof! { lemma_seg_max(); }
    rd_u8(s, o + 1) != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires o < SEG_MAX))]
#[inline(always)]
pub fn read_int(s: &Vec<u8>, o: usize) -> i64 {
    proof! { lemma_seg_max(); }
    rd_u64(s, o + 1) as i64
}

/// `(offset, length)` of the bytes of the string at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o < SEG_MAX
    ensures r.0 == o + 5, r.1 <= u32::MAX
))]
#[inline(always)]
pub fn str_view(s: &Vec<u8>, o: usize) -> (usize, usize) {
    proof! { lemma_seg_max(); }
    (o + 5, rd_u32(s, o + 1) as usize)
}

/// `(offset, length)` of the key bytes of the UID at `o`: everything after
/// the tag, `[u32 tlen][ty][u32 elen][eid]`. Two UIDs are equal iff their
/// keys are; the store is indexed by them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o < SEG_MAX
    ensures r.0 == o + 1, r.1 <= 8 + 2 * (u32::MAX as int), r.1 == spec_uid_len(s@, o as int)
))]
#[inline(always)]
pub fn uid_key(s: &Vec<u8>, o: usize) -> (usize, usize) {
    proof! { lemma_seg_max(); }
    let tl = rd_u32(s, o + 1) as usize;
    let el = rd_u32(s, o + 5 + tl) as usize;
    (o + 1, 8 + tl + el)
}

/// `(offset, length)` of the type bytes of the UID at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o < SEG_MAX
    ensures r.0 == o + 5, r.1 <= u32::MAX
))]
#[inline(always)]
pub fn uid_ty(s: &Vec<u8>, o: usize) -> (usize, usize) {
    proof! { lemma_seg_max(); }
    (o + 5, rd_u32(s, o + 1) as usize)
}

/// The element count of the set, or field count of the record, at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o < SEG_MAX
    ensures r == spec_rd_u32(s@, o + 1)
))]
#[inline(always)]
pub fn count(s: &Vec<u8>, o: usize) -> u32 {
    proof! { lemma_seg_max(); }
    rd_u32(s, o + 1)
}

/// Element `i` of the set at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o < SEG_MAX
    ensures r == spec_rd_u32(s@, o + 5 + 4 * i)
))]
#[inline(always)]
pub fn set_elem(s: &Vec<u8>, o: usize, i: u32) -> u32 {
    proof! { lemma_seg_max(); }
    rd_u32(s, o + 5 + 4 * (i as usize))
}

/// Field `i` of the record at `o`: (key address, value address).
#[cfg_attr(verus_keep_ghost, verus_spec(requires o < SEG_MAX))]
#[inline(always)]
pub fn rec_field(s: &Vec<u8>, o: usize, i: u32) -> (u32, u32) {
    proof! { lemma_seg_max(); }
    let b = o + 5 + 8 * (i as usize);
    (rd_u32(s, b), rd_u32(s, b + 4))
}

/// `(v6, prefix, hi, lo)` of the IP value at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires o < SEG_MAX))]
#[inline(always)]
pub fn ip_fields(s: &Vec<u8>, o: usize) -> (bool, u8, u64, u64) {
    proof! { lemma_seg_max(); }
    (
        rd_u8(s, o + 1) != 0,
        rd_u8(s, o + 2),
        rd_u64(s, o + 3),
        rd_u64(s, o + 11),
    )
}

/// The strings at `oa` in `sa` and `ob` in `sb` are equal.
#[cfg_attr(verus_keep_ghost, verus_spec(requires oa < SEG_MAX, ob < SEG_MAX))]
#[inline(always)]
pub fn str_eq(sa: &Vec<u8>, oa: usize, sb: &Vec<u8>, ob: usize) -> bool {
    let (pa, na) = str_view(sa, oa);
    let (pb, nb) = str_view(sb, ob);
    na == nb && bytes_eq(sa, pa, sb, pb, na)
}

/// `str_eq` by `bytes_eq_short`, for the keys of `rec_eq`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires oa < SEG_MAX, ob < SEG_MAX))]
#[inline(always)]
pub fn key_str_eq(sa: &Vec<u8>, oa: usize, sb: &Vec<u8>, ob: usize) -> bool {
    let (pa, na) = str_view(sa, oa);
    let (pb, nb) = str_view(sb, ob);
    na == nb && bytes_eq_short(sa, pa, sb, pb, na)
}

/// The UIDs at `oa` in `sa` and `ob` in `sb` are equal.
#[cfg_attr(verus_keep_ghost, verus_spec(requires oa < SEG_MAX, ob < SEG_MAX))]
#[inline(always)]
pub fn uid_eq(sa: &Vec<u8>, oa: usize, sb: &Vec<u8>, ob: usize) -> bool {
    let (pa, na) = uid_key(sa, oa);
    let (pb, nb) = uid_key(sb, ob);
    na == nb && bytes_eq(sa, pa, sb, pb, na)
}

/// Structural equality of the values at `a` and `b`. Sets compare as sets
/// (equal counts, and every element of one is in the other, which suffices
/// because sets have no duplicates); records field by field, which suffices
/// because fields are sorted. Recursion is on elements and fields with a
/// smaller address than `a`; a larger one makes the comparison `false`.
///
/// `ref_eq`, `set_eq`, `set_has` and `rec_eq` are mutually recursive; each
/// loop is in a function of its own (Aeneas translates early returns only from
/// such loops).
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases a, 2int
))]
pub fn ref_eq(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let sa = seg(st, rq, li, wk, a);
    let sb = seg(st, rq, li, wk, b);
    let oa = off(a);
    let ob = off(b);
    let t = tag_at(sa, oa);
    if t != tag_at(sb, ob) {
        false
    } else if t == TAG_BOOL {
        read_bool(sa, oa) == read_bool(sb, ob)
    } else if is_num(t) {
        rd_u64(sa, oa + 1) == rd_u64(sb, ob + 1)
    } else if t == TAG_STR {
        str_eq(sa, oa, sb, ob)
    } else if t == TAG_UID {
        uid_eq(sa, oa, sb, ob)
    } else if t == TAG_IP {
        bytes_eq(sa, oa + 1, sb, ob + 1, 18)
    } else if t == TAG_SET {
        let n = count(sa, oa);
        n == count(sb, ob) && set_eq(st, rq, li, wk, a, b, n)
    } else if t == TAG_REC {
        let n = count(sa, oa);
        n == count(sb, ob) && rec_eq(st, rq, li, wk, a, b, n)
    } else {
        false
    }
}

/// `ref_eq` with strings and UIDs compared in place, small enough to inline into a loop that
/// compares one value with many.
#[inline(always)]
pub fn ref_eq_fast(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let sa = seg(st, rq, li, wk, a);
    let sb = seg(st, rq, li, wk, b);
    let oa = off(a);
    let ob = off(b);
    let t = tag_at(sa, oa);
    if t != tag_at(sb, ob) {
        false
    } else if t == TAG_STR {
        str_eq(sa, oa, sb, ob)
    } else if t == TAG_UID {
        uid_eq(sa, oa, sb, ob)
    } else {
        ref_eq(st, rq, li, wk, a, b)
    }
}

/// Every one of the `n` elements of the set at `a` is one of the `n` elements
/// of the set at `b`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases a, 1int
))]
pub fn set_eq(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    a: u32,
    b: u32,
    n: u32,
) -> bool {
    let sa = seg(st, rq, li, wk, a);
    let oa = off(a);
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, oa < SEG_MAX,
        decreases n - i
    ))]
    while i < n {
        let e = set_elem(sa, oa, i);
        if e >= a || !set_has(st, rq, li, wk, e, b, n) {
            return false;
        }
        i += 1;
    }
    true
}

/// The value at `e` is one of the first `n` elements of the set at `b`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases e, 3int
))]
pub fn set_has(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    e: u32,
    b: u32,
    n: u32,
) -> bool {
    let sb = seg(st, rq, li, wk, b);
    let ob = off(b);
    let mut j: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, ob < SEG_MAX,
        decreases n - j
    ))]
    while j < n {
        if ref_eq(st, rq, li, wk, e, set_elem(sb, ob, j)) {
            return true;
        }
        j += 1;
    }
    false
}

/// The `n` fields of the records at `a` and `b` are pairwise equal.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases a, 1int
))]
pub fn rec_eq(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    a: u32,
    b: u32,
    n: u32,
) -> bool {
    let sa = seg(st, rq, li, wk, a);
    let sb = seg(st, rq, li, wk, b);
    let oa = off(a);
    let ob = off(b);
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, oa < SEG_MAX, ob < SEG_MAX,
        decreases n - i
    ))]
    while i < n {
        let (ka, va) = rec_field(sa, oa, i);
        let (kb, vb) = rec_field(sb, ob, i);
        if va >= a
            || !key_str_eq(
                seg(st, rq, li, wk, ka),
                off(ka),
                seg(st, rq, li, wk, kb),
                off(kb),
            )
            || !ref_eq(st, rq, li, wk, va, vb)
        {
            return false;
        }
        i += 1;
    }
    true
}

/// Is the value at `e` an element of the set at `s`?
pub fn set_mem(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, e: u32, s: u32) -> bool {
    let n = count(seg(st, rq, li, wk, s), off(s));
    set_has(st, rq, li, wk, e, s, n)
}

/// The value address of field `ks[ko..ko+kl]` of the record at `r`, by binary
/// search on the sorted keys.
pub fn rec_find(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    r: u32,
    ks: &Vec<u8>,
    ko: usize,
    kl: usize,
) -> Option<u32> {
    rec_find_at(st, rq, li, wk, r, ks, ko, kl, u32::MAX)
}

/// The next field `rec_find_at` compares: `g` if it is between the bounds, the
/// middle otherwise.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires lo < hi
    ensures lo <= r, r < hi
))]
#[inline(always)]
fn probe(lo: u32, hi: u32, g: u32) -> u32 {
    if lo <= g && g < hi {
        g
    } else {
        lo + (hi - lo) / 2
    }
}

/// `rec_find`, probing field `g` first: the compiler's guess of the position
/// of the key, from the schema (`getatr`'s operand). The search probes `g`
/// while it is between the bounds, and the middle otherwise; after one probe
/// of `g` the bounds exclude it. Any `g` gives the same result.
///
/// Field `g` is compared for equality first (`rec_hit`), which is all a correct
/// guess needs; if it is not the key, or `g` is not a field, the binary search
/// (`rec_loop`) runs.
pub fn rec_find_at(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    r: u32,
    ks: &Vec<u8>,
    ko: usize,
    kl: usize,
    g: u32,
) -> Option<u32> {
    let sr = seg(st, rq, li, wk, r);
    let or = off(r);
    let hi = count(sr, or);
    match rec_hit(st, rq, li, wk, ks, ko, kl, g, sr, or, hi) {
        Some(v) => Some(v),
        None => rec_loop(st, rq, li, wk, ks, ko, kl, g, sr, or, 0, hi),
    }
}

/// The value of field `g` of the record at `or` in `sr`, which has `hi` fields,
/// if `g < hi` and the key of field `g` is `ks[ko..ko+kl]`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires or < SEG_MAX))]
#[inline(always)]
fn rec_hit(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ks: &Vec<u8>,
    ko: usize,
    kl: usize,
    g: u32,
    sr: &Vec<u8>,
    or: usize,
    hi: u32,
) -> Option<u32> {
    if g < hi {
        let (k, v) = rec_field(sr, or, g);
        let sk = seg(st, rq, li, wk, k);
        let (p, n) = str_view(sk, off(k));
        if n == kl && bytes_eq(sk, p, ks, ko, kl) {
            return Some(v);
        }
    }
    None
}

/// The binary search of `rec_find_at` between the bounds `lo` and `hi`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires lo <= hi, or < SEG_MAX))]
#[inline(always)]
fn rec_loop(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ks: &Vec<u8>,
    ko: usize,
    kl: usize,
    g: u32,
    sr: &Vec<u8>,
    or: usize,
    lo: u32,
    hi: u32,
) -> Option<u32> {
    let mut lo = lo;
    let mut hi = hi;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= hi, or < SEG_MAX,
        decreases hi - lo
    ))]
    while lo < hi {
        let mid = probe(lo, hi, g);
        let (k, v) = rec_field(sr, or, mid);
        let sk = seg(st, rq, li, wk, k);
        let (p, n) = str_view(sk, off(k));
        let c = bytes_cmp(sk, p, n, ks, ko, kl);
        if c == 1 {
            return Some(v);
        } else if c == 0 {
            lo = mid + 1;
        } else if c == 2 {
            hi = mid;
        } else {
            return None;
        }
    }
    None
}

/// Is the value at `r` equal to one of `refs[0..kept]`?
#[cfg_attr(verus_keep_ghost, verus_spec(requires kept <= refs.len()))]
fn seen(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    refs: &Vec<u32>,
    kept: usize,
    r: u32,
) -> bool {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= kept, kept <= refs.len(),
        decreases kept - k
    ))]
    while k < kept {
        if ref_eq(st, rq, li, wk, refs[k], r) {
            return true;
        }
        k += 1;
    }
    false
}

/// Keep the first occurrence of each value in `refs` (by `ref_eq`), in order.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(refs).len() <= old(refs).len()
))]
pub fn dedup(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, refs: &mut Vec<u32>) {
    let n = refs.len();
    let mut kept: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant kept <= i, i <= n, refs.len() == n,
        decreases n - i
    ))]
    while i < n {
        let r = refs[i];
        if !seen(st, rq, li, wk, refs, kept, r) {
            refs[kept] = r;
            kept += 1;
        }
        i += 1;
    }
    refs.truncate(kept);
}

/// A number that equal values share: the payload of a number, the length of a
/// string or of a UID key, the count of a set or record, and 0 for the others.
#[cfg_attr(verus_keep_ghost, verus_spec(requires o < SEG_MAX))]
#[inline(always)]
fn scalar_sum(s: &Vec<u8>, o: usize) -> u64 {
    let t = tag_at(s, o);
    if is_num(t) {
        rd_u64(s, o + 1)
    } else if t == TAG_UID {
        let (_, n) = uid_key(s, o);
        n as u64
    } else if t == TAG_STR || t == TAG_SET || t == TAG_REC {
        count(s, o) as u64
    } else {
        0
    }
}

/// `scalar_sum` of the value at `a`, or of the value of its first field if it
/// is a record with fields.
pub fn value_sum(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, a: u32) -> u64 {
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    if tag_at(s, o) == TAG_REC && count(s, o) > 0 {
        let (_, v) = rec_field(s, o, 0);
        scalar_sum(seg(st, rq, li, wk, v), off(v))
    } else {
        scalar_sum(s, o)
    }
}

/// `seen`, comparing the value at `r` only with the kept values whose
/// `value_sum` (in `hs`) is `h`, the one of `r`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires kept <= refs.len(), kept <= hs.len()))]
fn seen_sum(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    refs: &Vec<u32>,
    hs: &Vec<u64>,
    kept: usize,
    r: u32,
    h: u64,
) -> bool {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= kept, kept <= refs.len(), kept <= hs.len(),
        decreases kept - k
    ))]
    while k < kept {
        if hs[k] == h && ref_eq(st, rq, li, wk, refs[k], r) {
            return true;
        }
        k += 1;
    }
    false
}

/// The loop of `dedup_sum`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(hs).len() == 0,
    ensures final(refs).len() <= old(refs).len()
))]
fn dedup_sum_loop(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    refs: &mut Vec<u32>,
    hs: &mut Vec<u64>,
) {
    let n = refs.len();
    let mut kept: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant kept <= i, i <= n, refs.len() == n, hs.len() == kept,
        decreases n - i
    ))]
    while i < n {
        let r = refs[i];
        let h = value_sum(st, rq, li, wk, r);
        if !seen_sum(st, rq, li, wk, refs, hs, kept, r, h) {
            refs[kept] = r;
            hs.push(h);
            kept += 1;
        }
        i += 1;
    }
    refs.truncate(kept);
}

/// `dedup` for the packers. Above 8 values, the first occurrences are found
/// by `seen_sum`, which calls `ref_eq` only on values with equal `value_sum`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(refs).len() <= old(refs).len()
))]
pub fn dedup_sum(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, refs: &mut Vec<u32>) {
    if refs.len() <= 8 {
        dedup(st, rq, li, wk, refs);
    } else {
        let mut hs: Vec<u64> = Vec::with_capacity(refs.len());
        dedup_sum_loop(st, rq, li, wk, refs, &mut hs);
    }
}
