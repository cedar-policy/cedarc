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

//! The loader of the protobuf `Entities` message of cedar-policy
//! (`cedar-policy/protobuf_schema/core.proto`): it decodes the entities, packs
//! their attributes and tags into a store segment with the packers of `pack`,
//! and returns the `KEntities` that `build_index` takes.
//!
//! The specification is cedar-spec's decoder (`CedarProto`), restated by total
//! functions in `spec/CedarxProto/Entities.lean` (`Cedarx.Proto.entities`). The
//! loader accepts a subset of what that decoder accepts and returns the same
//! entities on it: `load_entities_correct` (`verif/CedarxProofs/ProtoLoad.lean`)
//! proves it when `load_entities` and then `build_index` return `Ok`; the parsers
//! of the extension strings are proved equal to Cedar's (`ext_agree`).
//! It rejects what cedar-policy's encoder does not write and where the
//! decoder's merge rules would apply:
//!
//! - a singular field (a UID, an entity's UID, a name's id, a map entry's key
//!   or value, a literal, an expression kind, an extension function's name)
//!   that appears twice;
//! - an expression that is not a value (a literal, an extension call, a set,
//!   a record) or that has no kind; a literal with no value;
//! - a duplicate attribute or tag name, or record field, and a duplicate
//!   entity UID (`build_index` rejects it);
//! - a field that does not end inside its message, the wire types 3, 4, 6
//!   and 7, a length of `2^31` or more, a boolean other than 0 and 1;
//! - an extension call other than `decimal`, `ip`, `datetime` and `duration`
//!   of a string literal, and `offset` of two such calls, or with a
//!   namespaced name; an `offset` that overflows.
//!
//! Every reader takes the input, the position and the end of the message it
//! reads in, and returns the value and the position after it.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::build_index::KEntities;
use crate::mem::push_u32;
use crate::pack::{LayoutError, PValue, pack_record_in, pack_uid};
use crate::utf8::utf8_ok;
use cedar_common_kernel::ext::{datetime, decimal, ipaddr};

/// Why [`load_entities`] rejected the input; the position is where the
/// problem was found.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum ProtoError {
    /// A varint, a length or a fixed-width field runs past its message.
    Truncated(usize),
    /// A varint of more than 10 bytes.
    Varint(usize),
    /// A wire type other than 0, 1, 2 and 5, or not the one of the field.
    WireType(usize),
    /// A length of `2^31` or more.
    Length(usize),
    /// A singular field that appears twice.
    Repeated(usize),
    /// A required field (a UID's type, an entity's UID, a map entry's value,
    /// an expression's kind, a literal's value) that is missing.
    Missing(usize),
    /// A map entry field other than the key (1) and the value (2).
    MapField(usize),
    /// A string that is not UTF-8.
    Utf8(usize),
    /// A boolean other than 0 and 1.
    Bool(usize),
    /// An expression that is not a value.
    NotValue(usize),
    /// A record or an entity with two attributes (or tags) of the same name.
    Duplicate(usize),
    /// An extension call that is not a value, or whose argument does not
    /// parse.
    Ext(usize),
    /// Values nest deeper than [`MAX_NEST`].
    TooDeep(usize),
    /// The input or a UID's type or id has `2^32` bytes or more.
    TooLarge,
    /// The packer rejected the attributes or tags of an entity (at the
    /// position of the entity).
    Layout(usize, LayoutError),
}

/// Values nest at most this deep (the packer's limit is `MAX_DEPTH`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const MAX_NEST: u32 = 128;

#[cfg_attr(verus_keep_ghost, verus_spec)]
const VARINT: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const I64: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const LEN: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const I32: u8 = 5;

// Wire format.

/// A varint at `p`, in `b[..e]`: at most 10 bytes, the bits above 64
/// dropped (`Proto.parse_uint64`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len()
    ensures r matches Ok((_, q)) ==> p < q && q <= e
))]
fn varint(b: &[u8], p: usize, e: usize) -> Result<(u64, usize), ProtoError> {
    let mut n: u64 = 0;
    let mut k: u32 = 0;
    let mut i = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= 10, i == p + k, e <= b.len(),
        decreases 10 - k
    ))]
    while k < 10 {
        if i >= e {
            return Err(ProtoError::Truncated(i));
        }
        let c = b[i];
        i += 1;
        n |= ((c & 0x7f) as u64) << (7 * k);
        if c & 0x80 == 0 {
            return Ok((n, i));
        }
        k += 1;
    }
    Err(ProtoError::Varint(p))
}

/// A tag: the field number and the wire type (`Proto.Tag.parse`: the varint
/// truncated to 32 bits). The wire types 3, 4 (groups), 6 and 7 are rejected.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len()
    ensures r matches Ok((_, _, q)) ==> p < q && q <= e
))]
fn tag(b: &[u8], p: usize, e: usize) -> Result<(u32, u8, usize), ProtoError> {
    let (v, q) = varint(b, p, e)?;
    let w = v as u32;
    let wt = (w & 7) as u8;
    if wt != VARINT && wt != I64 && wt != LEN && wt != I32 {
        return Err(ProtoError::WireType(p));
    }
    Ok((w >> 3, wt, q))
}

/// The payload `b[o..q]` of a length-delimited field whose length is at `p`
/// (`Proto.Len.parseSize`: the varint truncated to 32 bits, below `2^31`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len()
    ensures r matches Ok((o, q)) ==> p < o && o <= q && q <= e
))]
fn len(b: &[u8], p: usize, e: usize) -> Result<(usize, usize), ProtoError> {
    let (v, o) = varint(b, p, e)?;
    let w = v as u32;
    if w >= 0x8000_0000 {
        return Err(ProtoError::Length(p));
    }
    let n = w as usize;
    if n > e - o {
        return Err(ProtoError::Truncated(o));
    }
    Ok((o, o + n))
}

/// The payload of a field of wire type `wt`, which must be `LEN`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len()
    ensures r matches Ok((o, q)) ==> p < o && o <= q && q <= e
))]
fn sub(b: &[u8], p: usize, e: usize, wt: u8) -> Result<(usize, usize), ProtoError> {
    if wt != LEN {
        return Err(ProtoError::WireType(p));
    }
    len(b, p, e)
}

/// A string field: the payload, which must be UTF-8.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len()
    ensures r matches Ok((o, q)) ==> p < o && o <= q && q <= e
))]
fn string(b: &[u8], p: usize, e: usize, wt: u8) -> Result<(usize, usize), ProtoError> {
    let (o, q) = sub(b, p, e, wt)?;
    if !utf8_ok(b, q, o) {
        return Err(ProtoError::Utf8(o));
    }
    Ok((o, q))
}

/// Skip the payload of a field of wire type `wt` (`Proto.WireType.skip`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len(), p <= e
    ensures r matches Ok(q) ==> p <= q && q <= e
))]
fn skip(b: &[u8], p: usize, e: usize, wt: u8) -> Result<usize, ProtoError> {
    if wt == VARINT {
        let (_, q) = varint(b, p, e)?;
        Ok(q)
    } else if wt == I64 {
        if e - p < 8 {
            return Err(ProtoError::Truncated(p));
        }
        Ok(p + 8)
    } else if wt == I32 {
        if e - p < 4 {
            return Err(ProtoError::Truncated(p));
        }
        Ok(p + 4)
    } else if wt == LEN {
        let (_, q) = len(b, p, e)?;
        Ok(q)
    } else {
        Err(ProtoError::WireType(p))
    }
}

/// Append `b[o..q]` to `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
    ensures final(out).len() == old(out).len() + (q - o)
))]
fn push_range(out: &mut Vec<u8>, b: &[u8], o: usize, q: usize) {
    out.extend_from_slice(&b[o..q]);
}

/// Append `b[o..q]` to `out` with every `:` doubled (a component of an
/// encoded type name, `encComps`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
    ensures final(out).len() >= old(out).len()
))]
fn push_esc(out: &mut Vec<u8>, b: &[u8], o: usize, q: usize) {
    let mut i = o;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= i, i <= q, q <= b.len(), out.len() >= old(out).len(),
        decreases q - i
    ))]
    while i < q {
        let c = find(b, i, q, 0x3a);
        push_range(out, b, i, c);
        if c < q {
            out.push(0x3a);
            out.push(0x3a);
            i = c + 1;
        } else {
            i = q;
        }
    }
}

// Names and UIDs.

/// The `Name` message `b[s..e]` (`{ string id = 1; repeated string path =
/// 2; }`), appended to `out` as an encoded type name (`encName`): each path
/// component, escaped, followed by `:/`, then the id, escaped.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
    ensures final(out).len() >= old(out).len()
))]
fn name_into(b: &[u8], s: usize, e: usize, out: &mut Vec<u8>) -> Result<(), ProtoError> {
    let mut io: usize = s;
    let mut iq: usize = s;
    let mut seen = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), io <= iq, iq <= e,
            out.len() >= old(out).len(),
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            if seen {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = string(b, q, e, wt)?;
            io = o;
            iq = q2;
            seen = true;
            p = q2;
        } else if f == 2 {
            let (o, q2) = string(b, q, e, wt)?;
            push_esc(out, b, o, q2);
            out.push(0x3a);
            out.push(0x2f);
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    push_esc(out, b, io, iq);
    Ok(())
}

/// The `EntityUid` message `b[s..e]` (`{ Name ty = 1; string eid = 2; }`):
/// `out` gets the encoded type name, and the position of the id in `b` is
/// returned. The type is required; the id is empty if absent.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
    ensures r matches Ok((o, q)) ==> o <= q && q <= e,
        final(out).len() >= old(out).len()
))]
fn uid_parts(
    b: &[u8],
    s: usize,
    e: usize,
    out: &mut Vec<u8>,
) -> Result<(usize, usize), ProtoError> {
    let mut eo: usize = s;
    let mut eq: usize = s;
    let mut ty = false;
    let mut eid = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), eo <= eq, eq <= e,
            out.len() >= old(out).len(),
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            if ty {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = sub(b, q, e, wt)?;
            name_into(b, o, q2, out)?;
            ty = true;
            p = q2;
        } else if f == 2 {
            if eid {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = string(b, q, e, wt)?;
            eo = o;
            eq = q2;
            eid = true;
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if !ty {
        return Err(ProtoError::Missing(s));
    }
    Ok((eo, eq))
}

/// The store key (`uid_key`: `[u32 len] type [u32 len] eid`) of the
/// `EntityUid` message `b[s..e]`, appended to `key`. The encoded type is
/// built in `tmp`, a scratch buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
))]
fn uid_key(
    b: &[u8],
    s: usize,
    e: usize,
    key: &mut Vec<u8>,
    tmp: &mut Vec<u8>,
) -> Result<(), ProtoError> {
    tmp.clear();
    let (eo, eq) = uid_parts(b, s, e, tmp)?;
    if tmp.len() > 0xFFFF_FFFF || eq - eo > 0xFFFF_FFFF {
        return Err(ProtoError::TooLarge);
    }
    push_u32(key, tmp.len() as u32);
    key.extend_from_slice(tmp);
    push_u32(key, (eq - eo) as u32);
    push_range(key, b, eo, eq);
    Ok(())
}

// Values.

/// `f` is the number of an expression kind that is a value: a literal (1),
/// an extension call (9), a set (14) or a record (15).
#[inline(always)]
fn is_value_kind(f: u32) -> bool {
    f == 1 || f == 9 || f == 14 || f == 15
}

/// `f` is the number of a field of `Expr` that `Cedar.Spec.Expr.parseField`
/// reads (an expression kind: 1, 2 and 4 to 16).
#[inline(always)]
fn is_kind(f: u32) -> bool {
    f == 1 || f == 2 || (f >= 4 && f <= 16)
}

/// The `Literal` message `b[s..e]` (`oneof lit { bool b = 1; int64 i = 2;
/// string s = 3; EntityUid euid = 4; }`), which must have exactly one of the
/// four.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
))]
fn literal(b: &[u8], s: usize, e: usize) -> Result<PValue, ProtoError> {
    let mut v: PValue = PValue::Bool(false);
    let mut seen = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(),
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f >= 1 && f <= 4 {
            if seen {
                return Err(ProtoError::Repeated(p));
            }
            seen = true;
            if f == 1 || f == 2 {
                if wt != VARINT {
                    return Err(ProtoError::WireType(p));
                }
                let (n, q2) = varint(b, q, e)?;
                if f == 1 {
                    let w = n as u32;
                    if w == 1 {
                        v = PValue::Bool(true);
                    } else if w == 0 {
                        v = PValue::Bool(false);
                    } else {
                        return Err(ProtoError::Bool(q));
                    }
                } else {
                    v = PValue::Long(n as i64);
                }
                p = q2;
            } else if f == 3 {
                let (o, q2) = string(b, q, e, wt)?;
                let mut st: Vec<u8> = Vec::with_capacity(q2 - o);
                push_range(&mut st, b, o, q2);
                v = PValue::Str(st);
                p = q2;
            } else {
                let (o, q2) = sub(b, q, e, wt)?;
                let mut ty: Vec<u8> = Vec::new();
                let (eo, eq) = uid_parts(b, o, q2, &mut ty)?;
                let mut eid: Vec<u8> = Vec::with_capacity(eq - eo);
                push_range(&mut eid, b, eo, eq);
                v = PValue::Uid(ty, eid);
                p = q2;
            }
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if !seen {
        return Err(ProtoError::Missing(s));
    }
    Ok(v)
}

/// An extension value: decimals are the count of 1/10000, datetimes the
/// milliseconds since the Unix epoch, durations milliseconds, IP values
/// `(v6, prefix, hi, lo)` as `PValue::Ip`.
#[derive(Clone, Copy)]
enum Ext {
    Decimal(i64),
    Ip(bool, u8, u64, u64),
    Datetime(i64),
    Duration(i64),
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
const FN_DECIMAL: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const FN_IP: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const FN_DATETIME: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const FN_DURATION: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_spec)]
const FN_OFFSET: u8 = 5;

/// `b[o..o+n]` is the ASCII word `w` (of at most 8 bytes, `w.0` its length).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= b.len(), n <= b.len() - o
))]
fn is_word(b: &[u8], o: usize, n: usize, w: (usize, [u8; 8])) -> bool {
    if n != w.0 || n > 8 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n <= 8, o <= b.len(), n <= b.len() - o,
        decreases n - i
    ))]
    while i < n {
        if b[o + i] != w.1[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The extension function named by the `Name` message `b[s..e]`: 0 unless
/// its encoded name (`name_into`) is one of the constructors of values,
/// which have no path.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
))]
fn ext_fn(b: &[u8], s: usize, e: usize) -> Result<u8, ProtoError> {
    let mut nm: Vec<u8> = Vec::new();
    name_into(b, s, e, &mut nm)?;
    let n = nm.len();
    if n > 8 {
        return Err(ProtoError::Ext(s));
    }
    if is_word(
        &nm,
        0,
        n,
        (7, [b'd', b'e', b'c', b'i', b'm', b'a', b'l', 0]),
    ) {
        Ok(FN_DECIMAL)
    } else if is_word(&nm, 0, n, (2, [b'i', b'p', 0, 0, 0, 0, 0, 0])) {
        Ok(FN_IP)
    } else if is_word(
        &nm,
        0,
        n,
        (8, [b'd', b'a', b't', b'e', b't', b'i', b'm', b'e']),
    ) {
        Ok(FN_DATETIME)
    } else if is_word(
        &nm,
        0,
        n,
        (8, [b'd', b'u', b'r', b'a', b't', b'i', b'o', b'n']),
    ) {
        Ok(FN_DURATION)
    } else if is_word(&nm, 0, n, (6, [b'o', b'f', b'f', b's', b'e', b't', 0, 0])) {
        Ok(FN_OFFSET)
    } else {
        Err(ProtoError::Ext(s))
    }
}

/// The string of the `Literal` message `b[o..q]`, which must be a string.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o <= q, q <= b.len()
    ensures r matches Ok((x, y)) ==> x <= y && y <= q
))]
fn lit_str(b: &[u8], o: usize, q: usize) -> Result<(usize, usize), ProtoError> {
    let mut r: (usize, usize) = (o, o);
    let mut seen = false;
    let mut p = o;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= p, p <= q, q <= b.len(), r.0 <= r.1, r.1 <= q,
        decreases q - p
    ))]
    while p < q {
        let (f, wt, p1) = tag(b, p, q)?;
        if f >= 1 && f <= 4 {
            if seen {
                return Err(ProtoError::Ext(p));
            }
            if f != 3 {
                return Err(ProtoError::Ext(p));
            }
            let (x, y) = string(b, p1, q, wt)?;
            r = (x, y);
            seen = true;
            p = y;
        } else {
            p = skip(b, p1, q, wt)?;
        }
    }
    if !seen {
        return Err(ProtoError::Ext(o));
    }
    Ok(r)
}

/// An argument of an extension call: a string literal (its bytes), or an
/// extension value.
#[derive(Clone, Copy)]
enum Arg {
    Str(usize, usize),
    Ext(Ext),
}

/// The `Expr` message `b[s..e]` as an argument of an extension call: a string
/// literal or an extension call, its one field among the kinds that
/// `Cedar.Spec.Expr.parseField` reads (1, 2 and 4 to 16). Other fields are
/// skipped.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
    ensures r matches Ok(Arg::Str(x, y)) ==> x <= y && y <= e
    decreases MAX_NEST - depth, 0nat
))]
fn ext_arg(b: &[u8], s: usize, e: usize, depth: u32) -> Result<Arg, ProtoError> {
    if depth >= MAX_NEST {
        return Err(ProtoError::TooDeep(s));
    }
    let mut a: Arg = Arg::Str(s, s);
    let mut seen = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), depth < MAX_NEST,
            a matches Arg::Str(x, y) ==> x <= y && y <= e,
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if is_kind(f) {
            if seen {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = sub(b, q, e, wt)?;
            if f == 1 {
                let (x, y) = lit_str(b, o, q2)?;
                a = Arg::Str(x, y);
            } else if f == 9 {
                let v = ext_app(b, o, q2, depth + 1)?;
                a = Arg::Ext(v);
            } else {
                return Err(ProtoError::Ext(p));
            }
            seen = true;
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if !seen {
        return Err(ProtoError::Missing(s));
    }
    Ok(a)
}

/// The `ExtensionFunctionApp` message `b[s..e]` (`{ Name fn_name = 1;
/// repeated Expr args = 2; }`) as a value (`extExprToValue`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
    decreases MAX_NEST - depth, 1nat
))]
fn ext_app(b: &[u8], s: usize, e: usize, depth: u32) -> Result<Ext, ProtoError> {
    if depth >= MAX_NEST {
        return Err(ProtoError::TooDeep(s));
    }
    let mut f: u8 = 0;
    let mut nargs: usize = 0;
    let mut a1: Arg = Arg::Str(s, s);
    let mut a2: Arg = Arg::Str(s, s);
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), depth < MAX_NEST,
            a1 matches Arg::Str(x, y) ==> x <= y && y <= e,
        decreases e - p
    ))]
    while p < e {
        let (fld, wt, q) = tag(b, p, e)?;
        if fld == 1 {
            if f != 0 {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = sub(b, q, e, wt)?;
            f = ext_fn(b, o, q2)?;
            p = q2;
        } else if fld == 2 {
            let (o, q2) = sub(b, q, e, wt)?;
            if nargs >= 2 {
                return Err(ProtoError::Ext(p));
            }
            let a = ext_arg(b, o, q2, depth)?;
            if nargs == 0 {
                a1 = a;
            } else {
                a2 = a;
            }
            nargs += 1;
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if f == 0 {
        return Err(ProtoError::Missing(s));
    }
    if f == FN_OFFSET {
        if nargs != 2 {
            return Err(ProtoError::Ext(s));
        }
        return match (a1, a2) {
            (Arg::Ext(Ext::Datetime(t)), Arg::Ext(Ext::Duration(d))) => match t.checked_add(d) {
                Some(v) => Ok(Ext::Datetime(v)),
                None => Err(ProtoError::Ext(s)),
            },
            _ => Err(ProtoError::Ext(s)),
        };
    }
    if nargs != 1 {
        return Err(ProtoError::Ext(s));
    }
    let (o, q) = match a1 {
        Arg::Str(x, y) => (x, y),
        Arg::Ext(_) => return Err(ProtoError::Ext(s)),
    };
    let r = if f == FN_DECIMAL {
        match parse_decimal(b, o, q) {
            Some(v) => Some(Ext::Decimal(v)),
            None => None,
        }
    } else if f == FN_IP {
        match parse_ip(b, o, q) {
            Some((v6, pre, hi, lo)) => Some(Ext::Ip(v6, pre, hi, lo)),
            None => None,
        }
    } else if f == FN_DATETIME {
        match parse_datetime(b, o, q) {
            Some(v) => Some(Ext::Datetime(v)),
            None => None,
        }
    } else {
        match parse_duration(b, o, q) {
            Some(v) => Some(Ext::Duration(v)),
            None => None,
        }
    };
    match r {
        Some(x) => Ok(x),
        None => Err(ProtoError::Ext(o)),
    }
}

/// The `Expr` message `b[s..e]` as a value (`exprToValue`), nested in
/// `depth` values: its one field among the kinds that
/// `Cedar.Spec.Expr.parseField` reads (1, 2 and 4 to 16), which must be a
/// value (1 literal, 9 extension call, 14 set, 15 record) of wire type `LEN`.
/// Other fields are skipped.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
    decreases MAX_NEST - depth, 2nat
))]
fn value(b: &[u8], s: usize, e: usize, depth: u32) -> Result<PValue, ProtoError> {
    if depth >= MAX_NEST {
        return Err(ProtoError::TooDeep(s));
    }
    let mut v: PValue = PValue::Bool(false);
    let mut seen = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), depth < MAX_NEST,
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if is_kind(f) {
            if seen {
                return Err(ProtoError::Repeated(p));
            }
            if !is_value_kind(f) {
                return Err(ProtoError::NotValue(p));
            }
            let (o, q2) = sub(b, q, e, wt)?;
            if f == 1 {
                v = literal(b, o, q2)?;
            } else if f == 9 {
                v = match ext_app(b, o, q2, depth)? {
                    Ext::Decimal(x) => PValue::Decimal(x),
                    Ext::Datetime(x) => PValue::Datetime(x),
                    Ext::Duration(x) => PValue::Duration(x),
                    Ext::Ip(v6, pre, hi, lo) => PValue::Ip(v6, pre, hi, lo),
                };
            } else if f == 14 {
                v = set_value(b, o, q2, depth)?;
            } else {
                v = record_value(b, o, q2, depth)?;
            }
            seen = true;
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if !seen {
        return Err(ProtoError::Missing(s));
    }
    Ok(v)
}

/// The `Set` message `b[s..e]` (`{ repeated Expr elements = 1; }`), nested in
/// `depth` values.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len(), depth < MAX_NEST
    decreases MAX_NEST - depth, 1nat
))]
fn set_value(b: &[u8], s: usize, e: usize, depth: u32) -> Result<PValue, ProtoError> {
    let mut vs: Vec<PValue> = Vec::new();
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), depth < MAX_NEST,
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            let (x, y) = sub(b, q, e, wt)?;
            let v = value(b, x, y, depth + 1)?;
            vs.push(v);
            p = y;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    Ok(PValue::Set(vs))
}

/// The `Record` message `b[s..e]` (`{ map<string, Expr> items = 1; }`),
/// nested in `depth` values, its fields sorted by key bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len(), depth < MAX_NEST
    decreases MAX_NEST - depth, 1nat
))]
fn record_value(b: &[u8], s: usize, e: usize, depth: u32) -> Result<PValue, ProtoError> {
    let mut fs: Vec<(Vec<u8>, PValue)> = Vec::new();
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), depth < MAX_NEST,
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            let (x, y) = sub(b, q, e, wt)?;
            let kv = map_entry(b, x, y, depth + 1)?;
            if !insert_field(&mut fs, kv) {
                return Err(ProtoError::Duplicate(p));
            }
            p = y;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    Ok(PValue::Record(fs))
}

/// A map entry `b[s..e]` (`{ string key = 1; Expr value = 2; }`, `Proto.Map`:
/// no other field), whose value is nested in `depth` values. The key is empty
/// if absent; the value is required.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len(), depth <= MAX_NEST
    decreases MAX_NEST - depth, 3nat
))]
fn map_entry(b: &[u8], s: usize, e: usize, depth: u32) -> Result<(Vec<u8>, PValue), ProtoError> {
    let mut k: (usize, usize) = (s, s);
    let mut kseen = false;
    let mut v: PValue = PValue::Bool(false);
    let mut vseen = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(), k.0 <= k.1, k.1 <= e, depth <= MAX_NEST,
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            if kseen {
                return Err(ProtoError::Repeated(p));
            }
            k = string(b, q, e, wt)?;
            kseen = true;
            p = k.1;
        } else if f == 2 {
            if vseen {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = sub(b, q, e, wt)?;
            v = value(b, o, q2, depth)?;
            vseen = true;
            p = q2;
        } else {
            return Err(ProtoError::MapField(p));
        }
    }
    if !vseen {
        return Err(ProtoError::Missing(s));
    }
    let mut key: Vec<u8> = Vec::with_capacity(k.1 - k.0);
    push_range(&mut key, b, k.0, k.1);
    Ok((key, v))
}

/// `a` is below `c` in lexicographic byte order.
#[inline(always)]
fn bytes_lt(a: &Vec<u8>, c: &Vec<u8>) -> bool {
    let n = if a.len() < c.len() { a.len() } else { c.len() };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n <= a.len(), n <= c.len(),
        decreases n - i
    ))]
    while i < n {
        if a[i] != c[i] {
            return a[i] < c[i];
        }
        i += 1;
    }
    a.len() < c.len()
}

/// Insert `kv` into the fields `fs`, strictly sorted by key bytes; `false`
/// (and `fs` unchanged) if a field has its key. On fields in increasing
/// order, as cedar-policy writes them, this is a push.
fn insert_field(fs: &mut Vec<(Vec<u8>, PValue)>, kv: (Vec<u8>, PValue)) -> bool {
    let mut i = fs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases i
    ))]
    while i > 0 && bytes_lt(&kv.0, &fs[i - 1].0) {
        i -= 1;
    }
    if i > 0 && !bytes_lt(&fs[i - 1].0, &kv.0) {
        return false;
    }
    // `insert` at the end is a `push`; the Aeneas model of `Vec::insert`
    // only takes an index below the length.
    if i == fs.len() {
        fs.push(kv);
    } else {
        fs.insert(i, kv);
    }
    true
}

// Extension strings.

/// The position of the first `c` in `b[o..q]`, or `q`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o <= q, q <= b.len()
    ensures o <= r && r <= q
))]
fn find(b: &[u8], o: usize, q: usize, c: u8) -> usize {
    let mut i = o;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= i, i <= q, q <= b.len(),
        decreases q - i
    ))]
    while i < q && b[i] != c {
        i += 1;
    }
    i
}

/// `Decimal.parse` of `b[o..q]`, by the proved parser of `cedar-common-kernel`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
fn parse_decimal(b: &[u8], o: usize, q: usize) -> Option<i64> {
    decimal::parse(b, o, q)
}

/// `IPAddr.ip` of `b[o..q]` as `(v6, prefix, hi, lo)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
fn parse_ip(b: &[u8], o: usize, q: usize) -> Option<(bool, u8, u64, u64)> {
    match ipaddr::ip(b, o, q) {
        Some(n) => Some(ipaddr::ip_fields(&n)),
        None => None,
    }
}

/// `Datetime.parse` of `b[o..q]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
fn parse_datetime(b: &[u8], o: usize, q: usize) -> Option<i64> {
    datetime::parse(b, o, q)
}

/// `Duration.parse` of `b[o..q]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
fn parse_duration(b: &[u8], o: usize, q: usize) -> Option<i64> {
    datetime::duration_parse(b, o, q)
}
// Entities.

/// The entities being loaded: their keys, the keys of their parents, the
/// addresses of their attributes and tags in the store segment `seg`.
struct Builder {
    seg: Vec<u8>,
    ekeys: Vec<u8>,
    eoff: Vec<u32>,
    pkeys: Vec<u8>,
    poff: Vec<u32>,
    pcount: Vec<u32>,
    attrs: Vec<u32>,
    tags: Vec<u32>,
    st: Vec<u32>,
    tmp: Vec<u8>,
}

/// The `Entity` message `b[s..e]` (`{ EntityUid uid = 1; map<string, Expr>
/// attrs = 2; repeated EntityUid ancestors = 3; map<string, Expr> tags = 4;
/// }`), added to `bd`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= e, e <= b.len()
))]
fn entity(
    b: &[u8],
    s: usize,
    e: usize,
    bd: &mut Builder,
    attrs: &mut Vec<(Vec<u8>, PValue)>,
    tags: &mut Vec<(Vec<u8>, PValue)>,
) -> Result<(), ProtoError> {
    attrs.clear();
    tags.clear();
    let mut uid = false;
    let mut p = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= p, p <= e, e <= b.len(),
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            if uid {
                return Err(ProtoError::Repeated(p));
            }
            let (o, q2) = sub(b, q, e, wt)?;
            uid_key(b, o, q2, &mut bd.ekeys, &mut bd.tmp)?;
            if bd.ekeys.len() > 0xFFFF_FFFF {
                return Err(ProtoError::TooLarge);
            }
            bd.eoff.push(bd.ekeys.len() as u32);
            uid = true;
            p = q2;
        } else if f == 2 {
            let (o, q2) = sub(b, q, e, wt)?;
            let kv = map_entry(b, o, q2, 0)?;
            if !insert_field(attrs, kv) {
                return Err(ProtoError::Duplicate(p));
            }
            p = q2;
        } else if f == 4 {
            let (o, q2) = sub(b, q, e, wt)?;
            let kv = map_entry(b, o, q2, 0)?;
            if !insert_field(tags, kv) {
                return Err(ProtoError::Duplicate(p));
            }
            p = q2;
        } else if f == 3 {
            let (o, q2) = sub(b, q, e, wt)?;
            uid_key(b, o, q2, &mut bd.pkeys, &mut bd.tmp)?;
            if bd.pkeys.len() > 0xFFFF_FFFF {
                return Err(ProtoError::TooLarge);
            }
            bd.poff.push(bd.pkeys.len() as u32);
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if !uid {
        return Err(ProtoError::Missing(s));
    }
    let a = match pack_record_in(&mut bd.seg, 0, attrs, 0, &mut bd.st) {
        Ok(a) => a,
        Err(x) => return Err(ProtoError::Layout(s, x)),
    };
    let t = match pack_record_in(&mut bd.seg, 0, tags, 0, &mut bd.st) {
        Ok(t) => t,
        Err(x) => return Err(ProtoError::Layout(s, x)),
    };
    bd.attrs.push(a);
    bd.tags.push(t);
    let np = bd.poff.len();
    if np == 0 || np - 1 > 0xFFFF_FFFF {
        return Err(ProtoError::TooLarge);
    }
    bd.pcount.push((np - 1) as u32);
    Ok(())
}

/// The `Entities` message `b` (`{ repeated Entity entities = 1; }`), its
/// entities added to `bd`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires b.len() <= 0xFFFF_FFFF
))]
fn entities(b: &[u8], bd: &mut Builder) -> Result<(), ProtoError> {
    let mut attrs: Vec<(Vec<u8>, PValue)> = Vec::new();
    let mut tags: Vec<(Vec<u8>, PValue)> = Vec::new();
    let e = b.len();
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= e, e == b.len(),
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            let (o, q2) = sub(b, q, e, wt)?;
            entity(b, o, q2, bd, &mut attrs, &mut tags)?;
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    Ok(())
}

/// Append `v[i] + d` to `out` for every `i` from `from`; false if a sum
/// overflows.
fn push_shifted(out: &mut Vec<u32>, v: &Vec<u32>, from: usize, d: u32) -> bool {
    let mut i = from;
    let mut ok = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= i || i == from,
        decreases v.len() - i
    ))]
    while i < v.len() {
        let x = v[i] as u64 + d as u64;
        if x > 0xFFFF_FFFF {
            ok = false;
        } else {
            out.push(x as u32);
        }
        i += 1;
    }
    ok
}

/// Load the protobuf `Entities` message `b` (`{ repeated Entity entities =
/// 1; }`): the store segment (segment 0) with the attributes and tags of the
/// entities, and the `KEntities` of `build_index`, in the layout of
/// `Store::new`: the keys of the entities, then those of the parents, in one
/// buffer.
pub fn load_entities(b: &[u8]) -> Result<(Vec<u8>, KEntities), ProtoError> {
    if b.len() > 0xFFFF_FFFF {
        return Err(ProtoError::TooLarge);
    }
    let mut bd = Builder {
        seg: Vec::new(),
        ekeys: Vec::new(),
        eoff: Vec::new(),
        pkeys: Vec::new(),
        poff: Vec::new(),
        pcount: Vec::new(),
        attrs: Vec::new(),
        tags: Vec::new(),
        st: Vec::new(),
        tmp: Vec::new(),
    };
    bd.eoff.push(0);
    bd.poff.push(0);
    bd.pcount.push(0);
    entities(b, &mut bd)?;
    let ne = bd.attrs.len();
    let shift = bd.ekeys.len();
    if ne > 0xFFFF_FFFF || shift > 0xFFFF_FFFF {
        return Err(ProtoError::TooLarge);
    }
    let mut buf: Vec<u8> = bd.ekeys;
    push_range(&mut buf, &bd.pkeys, 0, bd.pkeys.len());
    let mut off: Vec<u32> = bd.eoff;
    if !push_shifted(&mut off, &bd.poff, 1, shift as u32) {
        return Err(ProtoError::TooLarge);
    }
    let mut pst: Vec<u32> = Vec::new();
    if !push_shifted(&mut pst, &bd.pcount, 0, ne as u32) {
        return Err(ProtoError::TooLarge);
    }
    Ok((
        bd.seg,
        KEntities {
            buf,
            off,
            pst,
            attrs: bd.attrs,
            tags: bd.tags,
        },
    ))
}

/// The principal, action or resource `EntityUid` field at `p` (payload type
/// `wt`, in the message that ends at `e`) of a `Request`, seen already if
/// `seen`: the position of its id in `b`, the end of the id and the end of
/// the field. The encoded type name is appended to `ty`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= b.len(), p < q, q <= e
    ensures r matches Ok((eo, eq, q2)) ==> eo <= eq && eq <= q2 && p < q2 && q2 <= e
))]
fn request_uid(
    b: &[u8],
    p: usize,
    q: usize,
    e: usize,
    wt: u8,
    seen: bool,
    ty: &mut Vec<u8>,
) -> Result<(usize, usize, usize), ProtoError> {
    if seen {
        return Err(ProtoError::Repeated(p));
    }
    let (o, q2) = sub(b, q, e, wt)?;
    let (eo, eq) = uid_parts(b, o, q2, ty)?;
    Ok((eo, eq, q2))
}

/// Load the protobuf `Request` message `b` (`{ EntityUid principal = 1;
/// EntityUid action = 2; EntityUid resource = 3; map<string, Expr> context =
/// 4; }`): the request segment (segment 1) with the principal, the action, the
/// resource and the context packed in this order, and their addresses. The
/// three UIDs are required; the context is empty if absent.
pub fn load_request(b: &[u8]) -> Result<(Vec<u8>, crate::exec::Vars), ProtoError> {
    if b.len() > 0xFFFF_FFFF {
        return Err(ProtoError::TooLarge);
    }
    let e = b.len();
    let mut ty1: Vec<u8> = Vec::new();
    let mut ty2: Vec<u8> = Vec::new();
    let mut ty3: Vec<u8> = Vec::new();
    let mut r1: (usize, usize) = (0, 0);
    let mut r2: (usize, usize) = (0, 0);
    let mut r3: (usize, usize) = (0, 0);
    let mut s1 = false;
    let mut s2 = false;
    let mut s3 = false;
    let mut ctx: Vec<(Vec<u8>, PValue)> = Vec::new();
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= e, e == b.len(), r1.0 <= r1.1, r1.1 <= e,
            r2.0 <= r2.1, r2.1 <= e, r3.0 <= r3.1, r3.1 <= e,
        decreases e - p
    ))]
    while p < e {
        let (f, wt, q) = tag(b, p, e)?;
        if f == 1 {
            let (eo, eq, q2) = request_uid(b, p, q, e, wt, s1, &mut ty1)?;
            r1 = (eo, eq);
            s1 = true;
            p = q2;
        } else if f == 2 {
            let (eo, eq, q2) = request_uid(b, p, q, e, wt, s2, &mut ty2)?;
            r2 = (eo, eq);
            s2 = true;
            p = q2;
        } else if f == 3 {
            let (eo, eq, q2) = request_uid(b, p, q, e, wt, s3, &mut ty3)?;
            r3 = (eo, eq);
            s3 = true;
            p = q2;
        } else if f == 4 {
            let (o, q2) = sub(b, q, e, wt)?;
            let kv = map_entry(b, o, q2, 0)?;
            if !insert_field(&mut ctx, kv) {
                return Err(ProtoError::Duplicate(p));
            }
            p = q2;
        } else {
            p = skip(b, q, e, wt)?;
        }
    }
    if !s1 || !s2 || !s3 {
        return Err(ProtoError::Missing(0));
    }
    let mut id1: Vec<u8> = Vec::new();
    push_range(&mut id1, b, r1.0, r1.1);
    let mut id2: Vec<u8> = Vec::new();
    push_range(&mut id2, b, r2.0, r2.1);
    let mut id3: Vec<u8> = Vec::new();
    push_range(&mut id3, b, r3.0, r3.1);
    let mut seg: Vec<u8> = Vec::new();
    let principal = match pack_uid(&mut seg, 1, &ty1, &id1) {
        Ok(a) => a,
        Err(x) => return Err(ProtoError::Layout(0, x)),
    };
    let action = match pack_uid(&mut seg, 1, &ty2, &id2) {
        Ok(a) => a,
        Err(x) => return Err(ProtoError::Layout(0, x)),
    };
    let resource = match pack_uid(&mut seg, 1, &ty3, &id3) {
        Ok(a) => a,
        Err(x) => return Err(ProtoError::Layout(0, x)),
    };
    let mut st: Vec<u32> = Vec::new();
    let context = match pack_record_in(&mut seg, 1, &ctx, 0, &mut st) {
        Ok(a) => a,
        Err(x) => return Err(ProtoError::Layout(0, x)),
    };
    Ok((
        seg,
        crate::exec::Vars {
            principal,
            action,
            resource,
            context,
        },
    ))
}
