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

//! Decoding one program of the compiled policy set written by `cedarc`
//! (`encodeProgram` in `spec/CedarxSpec/Exec/Wire.lean`):
//!
//! ```text
//! program := [u32 arenaLen][arenaLen bytes] [u32 ninstrs] ninstrs × instr
//! instr   := u8 opcode, then the operands of `encodeInstr`
//! str     := [u32 len][len UTF-8 bytes]
//! ```
//!
//! [`decode_program`] reads the bytes at `pos`, checks what `verify` does not
//! (the literal arena holds only well-formed `str`/`uid`/`ip` values, every
//! `pshref` names the start of a literal with the stated tag, strings are
//! UTF-8, pattern characters are Unicode scalar values), puts the keys of each
//! `mkrec_` in the literal arena, and passes the result to [`verify`].
//!
//! Every reader is total: it takes the position and returns the value and the
//! position after it, or the error and the position where it was found.

use alloc::boxed::Box;
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::index::{key_cmp, uid_fp};
use crate::mem::{
    SEG_LITS, SEG_MAX, SEG_SHIFT, TAG_DEC, TAG_DT, TAG_DUR, TAG_IP, TAG_STR, TAG_UID, off,
    push_u32, rd_u32, rd_u64, uid_key,
};
#[cfg(verus_keep_ghost)]
use crate::prog::wf;
use crate::prog::{CedarError, MkRec, Op, PatElem, Program, Var, VerifyError, verify};

/// What is wrong with a literal arena.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum LitError {
    /// A string with fewer than 4 bytes for its length.
    TruncatedStr,
    /// A string whose bytes run past the arena or are not UTF-8.
    Str,
    /// A UID with fewer than 4 bytes for one of its lengths.
    TruncatedUid,
    /// A UID whose type runs past the arena or is not UTF-8.
    UidType,
    /// A UID whose eid runs past the arena or is not UTF-8.
    UidEid,
    /// An IP value with fewer than 18 bytes after the tag.
    TruncatedIp,
    /// An IP value with version above 1, or prefix above 32 (v4) or 128 (v6).
    IpRange,
    /// A tag other than `str`, `uid` and `ip`.
    Tag(u8),
}

/// Why [`decode_program`] rejected the bytes. The first field is the position
/// in the input at which the error was found.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum DecodeError {
    /// The input ends before the value.
    End(usize),
    /// A `pshbol` operand other than 0 and 1.
    Bool(usize, u8),
    /// A count larger than the number of bytes left.
    Count(usize, u32),
    /// A string that is not UTF-8.
    NotUtf8(usize),
    /// The literal arena (with the `mkrec_` keys) exceeds `SEG_MAX` bytes.
    LitsTooLarge(usize),
    /// The literal arena is not well formed.
    Lits(usize, LitError),
    /// `pshref t off` where `off` is not the start of a literal of tag `t`.
    PushRef(usize, u8, u32),
    /// A variable code above 3.
    Var(usize, u8),
    /// An error code above 5.
    ErrorCode(usize, u8),
    /// A pattern character that is not a Unicode scalar value.
    Char(usize, u32),
    /// A pattern element flag other than 0 and 1.
    PatElem(usize, u8),
    /// `hasatc` with no attribute.
    EmptyChain(usize),
    /// A record key flag other than 0 and 1.
    KeyFlag(usize, u8),
    /// An opcode above 58.
    Opcode(usize, u8),
    /// `pshnum t i` where `t` is not `TAG_DEC`, `TAG_DT` or `TAG_DUR`.
    NumTag(usize, u8),
    /// A `jmpact` table whose UIDs are not strictly increasing, or whose keys
    /// are not in the literal arena (`act_sorted`).
    Table(usize),
    /// `verify` rejected the program.
    Verify(usize, VerifyError),
}

/// The `tags` entry of an offset where no literal starts.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const NO_TAG: u8 = 0xFF;

// Readers.

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
pub(crate) fn rd_byte(b: &Vec<u8>, pos: usize) -> Result<(u8, usize), DecodeError> {
    if pos >= b.len() {
        return Err(DecodeError::End(pos));
    }
    Ok((b[pos], pos + 1))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
pub(crate) fn rd_word(b: &Vec<u8>, pos: usize) -> Result<(u32, usize), DecodeError> {
    if pos > b.len() || b.len() - pos < 4 {
        return Err(DecodeError::End(pos));
    }
    Ok((rd_u32(b, pos), pos + 4))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_i64(b: &Vec<u8>, pos: usize) -> Result<(i64, usize), DecodeError> {
    if pos > b.len() || b.len() - pos < 8 {
        return Err(DecodeError::End(pos));
    }
    Ok((rd_u64(b, pos) as i64, pos + 8))
}

/// A count, checked against the bytes left so that a corrupt count cannot
/// cause a huge allocation (every counted item takes at least one byte).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((n, q)) ==> q <= b.len() && n <= u32::MAX
))]
pub(crate) fn rd_count(b: &Vec<u8>, pos: usize) -> Result<(usize, usize), DecodeError> {
    let (n, q) = rd_word(b, pos)?;
    if n as usize > b.len() - q {
        return Err(DecodeError::Count(q, n));
    }
    Ok((n as usize, q))
}

/// `(offset, length, position after)` of a `str`, whose bytes are UTF-8.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((o, n, q)) ==> o <= b.len() && n <= b.len() - o && q <= b.len()
))]
pub(crate) fn rd_str(b: &Vec<u8>, pos: usize) -> Result<(usize, usize, usize), DecodeError> {
    let (n, o) = rd_word(b, pos)?;
    let n = n as usize;
    if n > b.len() - o {
        return Err(DecodeError::End(o));
    }
    if !utf8_ok(b, o, n) {
        return Err(DecodeError::NotUtf8(o + n));
    }
    Ok((o, n, o + n))
}

/// Append `src[o..o+n]` to `dst`; nothing if the range is not in `src`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures o <= src.len() && n <= src.len() - o ==> final(dst).len() == old(dst).len() + n
))]
pub fn push_bytes(dst: &mut Vec<u8>, src: &Vec<u8>, o: usize, n: usize) {
    if o > src.len() || n > src.len() - o {
        return;
    }
    dst.extend_from_slice(&src[o..o + n]);
}

/// The bytes of a `str`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
pub(crate) fn rd_string(b: &Vec<u8>, pos: usize) -> Result<(Vec<u8>, usize), DecodeError> {
    let (o, n, q) = rd_str(b, pos)?;
    let mut v: Vec<u8> = Vec::with_capacity(n);
    push_bytes(&mut v, b, o, n);
    Ok((v, q))
}

/// `s[o..o+n]` is well-formed UTF-8 (`utf8::utf8_ok`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= s.len(), n <= s.len() - o
))]
#[inline(always)]
pub fn utf8_ok(s: &Vec<u8>, o: usize, n: usize) -> bool {
    crate::utf8::utf8_ok(s.as_slice(), o + n, o)
}

// The literal arena.

/// `n` copies of `NO_TAG`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == n
))]
fn no_tags(n: usize) -> Vec<u8> {
    alloc::vec![NO_TAG; n]
}

/// The end of the literal at `o`, if it is a well-formed `str`, `uid` or `ip`
/// value inside the arena.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o < lits.len(), lits.len() <= SEG_MAX
    ensures r matches Ok(e) ==> o < e && e <= lits.len()
))]
fn lit_end(lits: &Vec<u8>, o: usize) -> Result<usize, LitError> {
    proof! { crate::mem::lemma_seg_max(); }
    let len = lits.len();
    let t = lits[o];
    if t == TAG_STR {
        if len - o < 5 {
            return Err(LitError::TruncatedStr);
        }
        let n = rd_u32(lits, o + 1) as usize;
        if n > len - (o + 5) || !utf8_ok(lits, o + 5, n) {
            return Err(LitError::Str);
        }
        Ok(o + 5 + n)
    } else if t == TAG_UID {
        if len - o < 5 {
            return Err(LitError::TruncatedUid);
        }
        let tl = rd_u32(lits, o + 1) as usize;
        if tl > len - (o + 5) || !utf8_ok(lits, o + 5, tl) {
            return Err(LitError::UidType);
        }
        let p = o + 5 + tl;
        if len - p < 4 {
            return Err(LitError::TruncatedUid);
        }
        let el = rd_u32(lits, p) as usize;
        if el > len - (p + 4) || !utf8_ok(lits, p + 4, el) {
            return Err(LitError::UidEid);
        }
        Ok(p + 4 + el)
    } else if t == TAG_IP {
        if len - o < 19 {
            return Err(LitError::TruncatedIp);
        }
        let v6 = lits[o + 1];
        let pre = lits[o + 2];
        let max: u8 = if v6 == 1 { 128 } else { 32 };
        if v6 > 1 || pre > max {
            return Err(LitError::IpRange);
        }
        Ok(o + 19)
    } else {
        Err(LitError::Tag(t))
    }
}

/// The tag of the literal that starts at each offset of the arena, `NO_TAG`
/// where none does.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires lits.len() <= SEG_MAX
    ensures r matches Ok(t) ==> t.len() == lits.len()
))]
pub fn scan_lits(lits: &Vec<u8>) -> Result<Vec<u8>, LitError> {
    let mut tags = no_tags(lits.len());
    let mut o: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= lits.len(), lits.len() <= SEG_MAX, tags.len() == lits.len(),
        decreases lits.len() - o
    ))]
    while o < lits.len() {
        let e = lit_end(lits, o)?;
        tags[o] = lits[o];
        o = e;
    }
    Ok(tags)
}

// Operands.

fn var(pos: usize, c: u8) -> Result<Var, DecodeError> {
    match c {
        0 => Ok(Var::Principal),
        1 => Ok(Var::Action),
        2 => Ok(Var::Resource),
        3 => Ok(Var::Context),
        _ => Err(DecodeError::Var(pos, c)),
    }
}

fn cedar_error(pos: usize, c: u8) -> Result<CedarError, DecodeError> {
    match c {
        0 => Ok(CedarError::EntityDoesNotExist),
        1 => Ok(CedarError::AttrDoesNotExist),
        2 => Ok(CedarError::TagDoesNotExist),
        3 => Ok(CedarError::TypeError),
        4 => Ok(CedarError::ArithBoundsError),
        5 => Ok(CedarError::ExtensionError),
        _ => Err(DecodeError::ErrorCode(pos, c)),
    }
}

/// `c` is a Unicode scalar value (`char::from_u32(c).is_some()`).
pub fn is_scalar(c: u32) -> bool {
    c < 0x11_0000 && !(c >= 0xD800 && c <= 0xDFFF)
}

/// The `k` elements of a `like` pattern.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_pattern(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<PatElem>, usize), DecodeError> {
    let mut v: Vec<PatElem> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (e, q) = rd_byte(b, p)?;
        if e == 0 {
            v.push(PatElem::Star);
            p = q;
        } else if e == 1 {
            let (c, q2) = rd_word(b, q)?;
            if !is_scalar(c) {
                return Err(DecodeError::Char(q2, c));
            }
            v.push(PatElem::Char(c));
            p = q2;
        } else {
            return Err(DecodeError::PatElem(q, e));
        }
        i += 1;
    }
    Ok((v, p))
}

/// `k` strings.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_strings(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<Vec<u8>>, usize), DecodeError> {
    let mut v: Vec<Vec<u8>> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (s, q) = rd_string(b, p)?;
        v.push(s);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// A record key of an `mkrec_`: the offset and length of its bytes in the
/// input, and the index of its operand.
type Key = (usize, usize, u32);

/// `b[o1..o1+n] == b[o2..o2+n]`, and both ranges are in `b`.
///
/// This and `key_lt` are local copies of `mem::bytes_eq` and
/// `mem::bytes_cmp`: calling `mem::bytes_eq` from here changes how LLVM
/// compiles `mem::ref_eq` and `mem::rec_eq` (more bounds checks), which slows
/// the VM.
fn key_eq(b: &Vec<u8>, o1: usize, o2: usize, n: usize) -> bool {
    if o1 > b.len() || n > b.len() - o1 || o2 > b.len() || n > b.len() - o2 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, o1 <= b.len(), n <= b.len() - o1, o2 <= b.len(), n <= b.len() - o2,
        decreases n - i
    ))]
    while i < n {
        if b[o1 + i] != b[o2 + i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Some key of `keys` (`(offset, length, operand)` in `b`) has the bytes
/// `b[o..o+n]`.
fn key_seen(b: &Vec<u8>, keys: &Vec<Key>, o: usize, n: usize) -> bool {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= keys.len(),
        decreases keys.len() - j
    ))]
    while j < keys.len() {
        let (o2, n2, _) = keys[j];
        if n2 == n && key_eq(b, o2, o, n) {
            return true;
        }
        j += 1;
    }
    false
}

/// The `k` optional keys of an `mkrec_`: `(offset, length, operand index)` of
/// the present ones, keeping the first of repeated keys.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k <= u32::MAX, pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_keys(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<Key>, usize), DecodeError> {
    let mut keys: Vec<Key> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, k <= u32::MAX, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (f, q) = rd_byte(b, p)?;
        if f == 0 {
            p = q;
        } else if f == 1 {
            let (o, n, q2) = rd_str(b, q)?;
            // Lean's `keepFirst` already dropped repeated keys; keep the first
            // again so that the record has unique keys.
            if !key_seen(b, &keys, o, n) {
                keys.push((o, n, i as u32));
            }
            p = q2;
        } else {
            return Err(DecodeError::KeyFlag(q, f));
        }
        i += 1;
    }
    Ok((keys, p))
}

/// `b[o1..o1+n1]` is below `b[o2..o2+n2]` in lexicographic byte order;
/// `false` if a range is not in `b`.
fn key_lt(b: &Vec<u8>, o1: usize, n1: usize, o2: usize, n2: usize) -> bool {
    if o1 > b.len() || n1 > b.len() - o1 || o2 > b.len() || n2 > b.len() - o2 {
        return false;
    }
    let n = if n1 < n2 { n1 } else { n2 };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n <= n1, n <= n2, o1 <= b.len(), n1 <= b.len() - o1,
            o2 <= b.len(), n2 <= b.len() - o2,
        decreases n - i
    ))]
    while i < n {
        let x = b[o1 + i];
        let y = b[o2 + i];
        if x != y {
            return x < y;
        }
        i += 1;
    }
    n1 < n2
}

/// Move `keys[j]` down to its place in the sorted `keys[..j]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j < old(keys).len()
    ensures final(keys).len() == old(keys).len()
))]
fn insert_key(b: &Vec<u8>, keys: &mut Vec<Key>, j: usize) {
    let mut i = j;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= j, j < keys.len(), keys.len() == old(keys).len(),
        decreases i
    ))]
    while i > 0 {
        let x = keys[i];
        let y = keys[i - 1];
        if !key_lt(b, x.0, x.1, y.0, y.1) {
            return;
        }
        keys[i] = y;
        keys[i - 1] = x;
        i -= 1;
    }
}

/// Sort `keys` by their bytes in `b` (insertion sort).
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(keys).len() == old(keys).len()
))]
fn sort_keys(b: &Vec<u8>, keys: &mut Vec<Key>) {
    let mut j: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant keys.len() == old(keys).len(),
        decreases keys.len() - j
    ))]
    while j < keys.len() {
        insert_key(b, keys, j);
        j += 1;
    }
}

/// Append the keys to the literal arena as `str` values and build the
/// `mkrec_` of `n` operands. The address of a key is only meaningful while
/// the arena has at most `SEG_MAX` bytes, which `decode_program` checks at
/// the end.
fn push_keys(b: &Vec<u8>, keys: &Vec<Key>, n: u32, lits: &mut Vec<u8>) -> MkRec {
    let mut m = MkRec {
        n,
        keys: Vec::new(),
        idx: Vec::new(),
    };
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= keys.len(),
        decreases keys.len() - j
    ))]
    while j < keys.len() {
        let (o, len, i) = keys[j];
        let a = (SEG_LITS << SEG_SHIFT) | ((lits.len() & 0x3FFF_FFFF) as u32);
        lits.push(TAG_STR);
        push_u32(lits, (len & 0xFFFF_FFFF) as u32);
        push_bytes(lits, b, o, len);
        m.keys.push(a);
        m.idx.push(i);
        j += 1;
    }
    m
}

/// The operands of `mkrec_`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_mkrec(b: &Vec<u8>, pos: usize, lits: &mut Vec<u8>) -> Result<(MkRec, usize), DecodeError> {
    let (k, p) = rd_count(b, pos)?;
    let (mut keys, p) = rd_keys(b, p, k)?;
    sort_keys(b, &mut keys);
    Ok((push_keys(b, &keys, k as u32, lits), p))
}

/// The operands of `hasatc`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_chain(b: &Vec<u8>, pos: usize) -> Result<(Vec<Vec<u8>>, usize), DecodeError> {
    let (k, p) = rd_count(b, pos)?;
    if k == 0 {
        return Err(DecodeError::EmptyChain(p));
    }
    rd_strings(b, p, k)
}

/// The operands of `pshref`: a tag and the offset of a literal with that tag.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_ref(b: &Vec<u8>, pos: usize, tags: &Vec<u8>) -> Result<(Op, usize), DecodeError> {
    let (t, p) = rd_byte(b, pos)?;
    let (off, p) = rd_word(b, p)?;
    let o = off as usize;
    if t == NO_TAG || o >= tags.len() || tags[o] != t {
        return Err(DecodeError::PushRef(p, t, off));
    }
    Ok((Op::PushRef(t, (SEG_LITS << SEG_SHIFT) | off), p))
}

/// The operands of `jmpact`: a count, that many (literal offset, target)
/// pairs, each literal a UID, then the default target. Each entry also gets
/// the `uid_fp` of its literal.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
#[inline(always)]
fn rd_table(
    b: &Vec<u8>,
    pos: usize,
    tags: &Vec<u8>,
    lits: &Vec<u8>,
) -> Result<(Op, usize), DecodeError> {
    let (n, p) = rd_count(b, pos)?;
    let room = b.len() - p;
    let mut tbl: Vec<(u32, u32, u32)> = Vec::with_capacity(if n < room { n } else { room });
    let mut p = p;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, p <= b.len(),
        decreases n - i
    ))]
    while i < n {
        let (off, q) = rd_word(b, p)?;
        let o = off as usize;
        if o >= SEG_MAX || o >= tags.len() || tags[o] != TAG_UID {
            return Err(DecodeError::PushRef(q, TAG_UID, off));
        }
        let (t, q) = rd_word(b, q)?;
        tbl.push(((SEG_LITS << SEG_SHIFT) | off, t, uid_fp(lits, o)));
        p = q;
        i += 1;
    }
    let (d, p) = rd_word(b, p)?;
    if !act_sorted(lits, &tbl) {
        return Err(DecodeError::Table(p));
    }
    Ok((Op::JmpAct(tbl, d), p))
}

/// Every UID of `tbl` (addresses in `lits`) has a key of at least 8 bytes in
/// `lits` (`mem::uid_key`), and the keys are strictly increasing in the key
/// order of the index (`index::key_cmp`), as `exec::jmp_act` needs. Given
/// that each entry's third field is the `uid_fp` of its UID (`rd_table`), a
/// smaller field than the next entry's means a smaller key, and only equal
/// or larger fields need `key_cmp`.
pub fn act_sorted(lits: &Vec<u8>, tbl: &Vec<(u32, u32, u32)>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tbl.len(),
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        let (a, _, fa) = tbl[i];
        let (ka, na) = uid_key(lits, off(a));
        if na < 8 || ka > lits.len() || na > lits.len() - ka {
            return false;
        }
        if i > 0 {
            let (c, _, fc) = tbl[i - 1];
            if fc >= fa {
                let (kc, nc) = uid_key(lits, off(c));
                if key_cmp(lits, kc, nc, lits, ka, na) != 0 {
                    return false;
                }
            }
        }
        i += 1;
    }
    true
}

/// One instruction (`encodeInstr`). `tags` are those of the literal arena as
/// read; `lits` is the arena, to which `mkrec_` appends its keys. The opcode
/// `match` is split in two (`decode_lo`, `decode_hi`): the Lean equations of
/// one `match` over every opcode take too long to generate.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn decode_instr(
    b: &Vec<u8>,
    pos: usize,
    tags: &Vec<u8>,
    lits: &mut Vec<u8>,
) -> Result<(Op, usize), DecodeError> {
    let (op, p) = rd_byte(b, pos)?;
    if op < 30 {
        decode_lo(b, op, p, tags, lits)
    } else {
        decode_hi(b, op, p, tags, lits)
    }
}

/// The operands of an instruction of opcode `op` below 30, from `p`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn decode_lo(
    b: &Vec<u8>,
    op: u8,
    p: usize,
    tags: &Vec<u8>,
    lits: &mut Vec<u8>,
) -> Result<(Op, usize), DecodeError> {
    match op {
        0 => {
            let (v, p) = rd_byte(b, p)?;
            if v > 1 {
                return Err(DecodeError::Bool(p, v));
            }
            Ok((Op::PushBool(v == 1), p))
        }
        1 => {
            let (v, p) = rd_i64(b, p)?;
            Ok((Op::PushInt(v), p))
        }
        2 => rd_ref(b, p, tags),
        3 => {
            let (c, p) = rd_byte(b, p)?;
            Ok((Op::LoadVar(var(p, c)?), p))
        }
        4 => {
            let (t, p) = rd_word(b, p)?;
            Ok((Op::Jmp(t), p))
        }
        5 => {
            let (t, p) = rd_word(b, p)?;
            Ok((Op::JmpFalse(t), p))
        }
        6 => {
            let (t, p) = rd_word(b, p)?;
            Ok((Op::JmpTrue(t), p))
        }
        7 => Ok((Op::Ret, p)),
        8 => Ok((Op::Not, p)),
        9 => Ok((Op::Neg, p)),
        10 => Ok((Op::IsEmpty, p)),
        11 => {
            let (s, p) = rd_string(b, p)?;
            Ok((Op::IsType(s), p))
        }
        12 => {
            let (k, p) = rd_count(b, p)?;
            let (v, p) = rd_pattern(b, p, k)?;
            Ok((Op::Like(v), p))
        }
        13 => Ok((Op::Eq, p)),
        14 => Ok((Op::Lt, p)),
        15 => Ok((Op::Le, p)),
        16 => Ok((Op::Add, p)),
        17 => Ok((Op::Sub, p)),
        18 => Ok((Op::Mul, p)),
        19 => Ok((Op::In, p)),
        20 => Ok((Op::Contains, p)),
        21 => Ok((Op::ContainsAll, p)),
        22 => Ok((Op::ContainsAny, p)),
        23 => Ok((Op::HasTag, p)),
        24 => Ok((Op::GetTag, p)),
        25 => {
            let (s, p) = rd_string(b, p)?;
            let (g, p) = rd_word(b, p)?;
            Ok((Op::GetAttr(s, g), p))
        }
        26 => {
            let (s, p) = rd_string(b, p)?;
            Ok((Op::HasAttr(s), p))
        }
        27 => {
            let (v, p) = rd_chain(b, p)?;
            Ok((Op::HasAttrs(v), p))
        }
        28 => {
            let (n, p) = rd_word(b, p)?;
            Ok((Op::MkSet(n), p))
        }
        29 => {
            let (m, p) = rd_mkrec(b, p, lits)?;
            Ok((Op::MkRec(Box::new(m)), p))
        }
        _ => Err(DecodeError::Opcode(p, op)),
    }
}

/// The operands of an instruction of opcode `op` from 30, from `p`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn decode_hi(
    b: &Vec<u8>,
    op: u8,
    p: usize,
    tags: &Vec<u8>,
    lits: &mut Vec<u8>,
) -> Result<(Op, usize), DecodeError> {
    match op {
        30 => Ok((Op::DtOffset, p)),
        31 => Ok((Op::DtSince, p)),
        32 => Ok((Op::DecLt, p)),
        33 => Ok((Op::DecLe, p)),
        34 => Ok((Op::DecGt, p)),
        35 => Ok((Op::DecGe, p)),
        36 => Ok((Op::DurSecs, p)),
        37 => Ok((Op::DurMins, p)),
        38 => Ok((Op::DurHours, p)),
        39 => Ok((Op::DurDays, p)),
        40 => Ok((Op::DtTime, p)),
        41 => Ok((Op::DtDate, p)),
        42 => Ok((Op::IpV4, p)),
        43 => Ok((Op::IpV6, p)),
        44 => Ok((Op::IpLoopback, p)),
        45 => Ok((Op::IpMulticast, p)),
        46 => {
            let (n, p) = rd_word(b, p)?;
            Ok((Op::IpRange(n), p))
        }
        47 => {
            let (c, p) = rd_byte(b, p)?;
            Ok((Op::Raise(cedar_error(p, c)?), p))
        }
        48 => {
            let (k, p) = rd_word(b, p)?;
            Ok((Op::SetRes(k), p))
        }
        49 => {
            let (k, p) = rd_word(b, p)?;
            Ok((Op::SetErr(k), p))
        }
        50 => {
            let (t, p) = rd_word(b, p)?;
            Ok((Op::TryBeg(t), p))
        }
        51 => Ok((Op::TryEnd, p)),
        52 => {
            let (d, p) = rd_word(b, p)?;
            Ok((Op::Pick(d), p))
        }
        53 => Ok((Op::Halt, p)),
        54 => {
            let (k, p) = rd_word(b, p)?;
            Ok((Op::Dup(k), p))
        }
        55 => Ok((Op::Nip, p)),
        56 => rd_table(b, p, tags, lits),
        57 => {
            let (t, p) = rd_byte(b, p)?;
            if t != TAG_DEC && t != TAG_DT && t != TAG_DUR {
                return Err(DecodeError::NumTag(p, t));
            }
            let (v, p) = rd_i64(b, p)?;
            Ok((Op::PushNum(t, v), p))
        }
        58 => Ok((Op::DurMs, p)),
        61 => {
            let (c, p) = rd_byte(b, p)?;
            let v = var(p, c)?;
            // `jmpact` (56) is the action's; the context is not a UID.
            if matches!(v, Var::Action | Var::Context) {
                return Err(DecodeError::Var(p, c));
            }
            let (o, p) = rd_table(b, p, tags, lits)?;
            match o {
                Op::JmpAct(tbl, d) => Ok((Op::JmpUid(v, tbl, d), p)),
                _ => Err(DecodeError::Opcode(p, op)),
            }
        }
        _ => Err(DecodeError::Opcode(p, op)),
    }
}

/// `n` instructions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn decode_instrs(
    b: &Vec<u8>,
    pos: usize,
    n: usize,
    tags: &Vec<u8>,
    lits: &mut Vec<u8>,
) -> Result<(Vec<Op>, usize), DecodeError> {
    // At most one instruction per remaining byte: a count larger than the
    // bytes cannot reserve more than the size of the compiled policy set.
    let room = b.len() - pos;
    let mut ops: Vec<Op> = Vec::with_capacity(if n < room { n } else { room });
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, p <= b.len(),
        decreases n - i
    ))]
    while i < n {
        let (op, q) = decode_instr(b, p, tags, lits)?;
        ops.push(op);
        p = q;
        i += 1;
    }
    Ok((ops, p))
}

/// Bytes reserved in the literal arena, beyond the arena of the compiled policy set, for the
/// keys that `mkrec_` appends to it (`push_keys`): the keys of a small program fit,
/// so its arena is not copied while the instructions are decoded. Only the
/// capacity depends on it.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const KEYS_ROOM: usize = 64;

/// Decode the program at `pos` in `bytes` (`encodeProgram`) and verify it.
/// Returns the program and the position after it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((p, q)) ==> wf(&p) && q <= bytes.len()
))]
pub fn decode_program(bytes: &Vec<u8>, pos: usize) -> Result<(Program, usize), DecodeError> {
    let (alen, p) = rd_word(bytes, pos)?;
    let alen = alen as usize;
    if alen > bytes.len() - p {
        return Err(DecodeError::End(p));
    }
    let a = p;
    let p = p + alen;
    if alen > SEG_MAX {
        return Err(DecodeError::LitsTooLarge(p));
    }
    // `alen <= SEG_MAX`, so the sum does not overflow.
    let mut lits: Vec<u8> = Vec::with_capacity(alen + KEYS_ROOM);
    push_bytes(&mut lits, bytes, a, alen);
    let tags = match scan_lits(&lits) {
        Ok(t) => t,
        Err(e) => return Err(DecodeError::Lits(p, e)),
    };
    let (n, p) = rd_count(bytes, p)?;
    let (ops, p) = decode_instrs(bytes, p, n, &tags, &mut lits)?;
    if lits.len() > SEG_MAX {
        return Err(DecodeError::LitsTooLarge(p));
    }
    match verify(ops, lits) {
        Ok(prog) => Ok((prog, p)),
        Err(e) => Err(DecodeError::Verify(p, e)),
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use crate::mem::TAG_INT;
    use alloc::vec;

    fn utf8(b: &[u8]) -> bool {
        let v = b.to_vec();
        utf8_ok(&v, 0, v.len())
    }

    /// `utf8_ok` agrees with `core::str::from_utf8` on every sequence of 1 to
    /// 3 bytes, and on 4-byte sequences whose lead byte is 0xEF..=0xF5.
    #[test]
    fn utf8_agrees_with_core() {
        for x in 0..=255u8 {
            assert_eq!(utf8(&[x]), core::str::from_utf8(&[x]).is_ok(), "{x:x}");
            for y in 0..=255u8 {
                let b = [x, y];
                assert_eq!(utf8(&b), core::str::from_utf8(&b).is_ok(), "{b:x?}");
                for z in 0..=255u8 {
                    let b = [x, y, z];
                    assert_eq!(utf8(&b), core::str::from_utf8(&b).is_ok(), "{b:x?}");
                }
            }
        }
        for x in 0xEF..=0xF5u8 {
            for y in 0..=255u8 {
                for z in [0x00, 0x7F, 0x80, 0xA5, 0xBF, 0xC0] {
                    for w in [0x00, 0x7F, 0x80, 0x9A, 0xBF, 0xC0] {
                        let b = [x, y, z, w];
                        assert_eq!(utf8(&b), core::str::from_utf8(&b).is_ok(), "{b:x?}");
                    }
                }
            }
        }
    }

    #[test]
    fn scalar_agrees_with_core() {
        for c in (0..0x12_0000u32).chain([u32::MAX, 0xFFFF_0000, 0x8000_0000]) {
            assert_eq!(is_scalar(c), char::from_u32(c).is_some(), "{c:x}");
        }
    }

    fn u32le(b: &mut Vec<u8>, n: u32) {
        b.extend_from_slice(&n.to_le_bytes());
    }

    fn key(b: &mut Vec<u8>, s: &str) {
        b.push(1);
        u32le(b, s.len() as u32);
        b.extend_from_slice(s.as_bytes());
    }

    /// `mkrec_` keys: repeated keys keep the first, then sorted by bytes, and
    /// appended to the literal arena after the arena that was read.
    #[test]
    fn mkrec_keys() {
        // Arena: the string "z" at offset 0.
        let mut b = vec![0xAA];
        u32le(&mut b, 6);
        b.extend_from_slice(&[TAG_STR, 1, 0, 0, 0, b'z']);
        u32le(&mut b, 6);
        for _ in 0..4 {
            b.push(1);
            b.extend_from_slice(&0i64.to_le_bytes());
        }
        b.push(29);
        u32le(&mut b, 4);
        key(&mut b, "b");
        key(&mut b, "ab");
        b.push(0);
        key(&mut b, "b");
        b.push(7);
        let (p, q) = decode_program(&b, 1).unwrap();
        assert_eq!(q, b.len());
        let lit = SEG_LITS << SEG_SHIFT;
        match &p.ops[4] {
            Op::MkRec(m) => {
                assert_eq!(m.n, 4);
                assert_eq!(m.keys, vec![lit | 6, lit | 13]);
                assert_eq!(m.idx, vec![1, 0]);
            }
            op => panic!("{op:?}"),
        }
        let mut lits = vec![TAG_STR, 1, 0, 0, 0, b'z'];
        lits.extend_from_slice(&[TAG_STR, 2, 0, 0, 0, b'a', b'b', TAG_STR, 1, 0, 0, 0, b'b']);
        assert_eq!(p.lits, lits);
    }

    fn one(arena: &[u8], instr: &[u8]) -> Result<(Program, usize), DecodeError> {
        let mut b = Vec::new();
        u32le(&mut b, arena.len() as u32);
        b.extend_from_slice(arena);
        u32le(&mut b, 2);
        b.extend_from_slice(instr);
        b.push(7);
        decode_program(&b, 0)
    }

    #[test]
    fn checks() {
        let s = [TAG_STR, 1, 0, 0, 0, b'a'];
        assert!(one(&s, &[2, TAG_STR, 0, 0, 0, 0]).is_ok());
        assert_eq!(
            one(&s, &[2, TAG_UID, 0, 0, 0, 0]).unwrap_err(),
            DecodeError::PushRef(20, TAG_UID, 0)
        );
        assert_eq!(
            one(&s, &[2, NO_TAG, 1, 0, 0, 0]).unwrap_err(),
            DecodeError::PushRef(20, NO_TAG, 1)
        );
        assert_eq!(
            one(&[TAG_STR, 1, 0, 0, 0, 0xC0], &[]).unwrap_err(),
            DecodeError::Lits(10, LitError::Str)
        );
        assert_eq!(
            one(&[TAG_IP, 0, 33], &[]).unwrap_err(),
            DecodeError::Lits(7, LitError::TruncatedIp)
        );
        let mut ip = vec![TAG_IP, 1, 128];
        ip.extend_from_slice(&[0; 16]);
        assert!(one(&ip, &[1, 0, 0, 0, 0, 0, 0, 0, 0]).is_ok());
        ip[2] = 129;
        assert_eq!(
            one(&ip, &[]).unwrap_err(),
            DecodeError::Lits(23, LitError::IpRange)
        );
        assert_eq!(
            one(&[TAG_INT], &[]).unwrap_err(),
            DecodeError::Lits(5, LitError::Tag(TAG_INT))
        );
        // like with a surrogate
        let mut like = vec![1, 0, 0, 0, 0, 0, 0, 0, 0, 12];
        like.extend_from_slice(&[1, 0, 0, 0, 1]);
        like.extend_from_slice(&0xD800u32.to_le_bytes());
        assert_eq!(one(&[], &like).unwrap_err(), DecodeError::Char(27, 0xD800));
        assert_eq!(
            one(&[], &[27, 0, 0, 0, 0]).unwrap_err(),
            DecodeError::EmptyChain(13)
        );
        assert_eq!(one(&[], &[59]).unwrap_err(), DecodeError::Opcode(9, 59));
        assert_eq!(
            decode_program(&vec![0; 8], 0).unwrap_err(),
            DecodeError::Verify(8, VerifyError::Size)
        );
        assert_eq!(
            one(&[], &[11, 1, 0, 0, 0, 0xFF]).unwrap_err(),
            DecodeError::NotUtf8(14)
        );
    }
}
