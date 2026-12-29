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

//! The byte writers of `CedarxSpec/Exec/Bytes.lean`, the arena appenders of
//! `CedarxSpec/Exec/Arena.lean` that `seedLits` calls, and the encoding of
//! entity-type names (`Arena.lean`). A `ByteArray` is a `Vec<u8>`; a writer takes it
//! by value and returns it extended. A `Ref` is a `u32`; `Nat.toUInt32` is `as u32`.

use crate::bytecode::Arena;
use crate::ext::ipaddr::{IpNet, ip_fields};
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `pushU8` (`Bytes.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_u8(mut b: Vec<u8>, v: u8) -> Vec<u8> {
    b.push(v);
    b
}

/// `pushU32` (`Bytes.lean`): `v`, little-endian.
pub fn push_u32(mut b: Vec<u8>, v: u32) -> Vec<u8> {
    b.push(v as u8);
    b.push((v >> 8) as u8);
    b.push((v >> 16) as u8);
    b.push((v >> 24) as u8);
    b
}

/// `pushU64` (`Bytes.lean`): `v`, little-endian.
pub fn push_u64(mut b: Vec<u8>, v: u64) -> Vec<u8> {
    b.push(v as u8);
    b.push((v >> 8) as u8);
    b.push((v >> 16) as u8);
    b.push((v >> 24) as u8);
    b.push((v >> 32) as u8);
    b.push((v >> 40) as u8);
    b.push((v >> 48) as u8);
    b.push((v >> 56) as u8);
    b
}

/// `pushBytes` (`Bytes.lean`): `b ++ bs`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_bytes(mut b: Vec<u8>, bs: &Vec<u8>) -> Vec<u8> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bs.len(),
        decreases bs.len() - i
    ))]
    while i < bs.len() {
        b.push(bs[i]);
        i += 1;
    }
    b
}

/// `out ++ escComp s` (`Arena.lean`), on the UTF-8 bytes of `s`: every `:` doubled.
/// `escChars` doubles the character `:`, which is the byte `0x3a`, and no other character
/// has that byte in its UTF-8 encoding; without a `:`, `escComp s` is `s`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn esc_comp(mut out: Vec<u8>, s: &Vec<u8>) -> Vec<u8> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(),
        decreases s.len() - i
    ))]
    while i < s.len() {
        if s[i] == b':' {
            out.push(b':');
        }
        out.push(s[i]);
        i += 1;
    }
    out
}

/// `encName` (`Arena.lean`), `encComps n.path n.id`: the escaped components,
/// each followed by `:/`, then the escaped `id`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn enc_name(n: &Name) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n.path.len(),
        decreases n.path.len() - i
    ))]
    while i < n.path.len() {
        out = esc_comp(out, &n.path[i]);
        out.push(b':');
        out.push(b'/');
        i += 1;
    }
    esc_comp(out, &n.id)
}

/// `TAG_STR` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_STR: u8 = 2;
/// `TAG_UID` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_UID: u8 = 3;
/// `TAG_IP` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_IP: u8 = 6;
/// `TAG_DEC` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_DEC: u8 = 7;
/// `TAG_DT` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_DT: u8 = 8;
/// `TAG_DUR` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TAG_DUR: u8 = 9;

/// Appends the string with the UTF-8 bytes `s` to the arena `a` and returns the arena and the
/// offset of the string. The offset and the length prefix of `s` are cast to `u32` without a
/// check. Both are at most the length of the arena, which [`crate::wire::encode_program`] writes
/// through the checked `wire::u32`; so whenever the compiled policy set is written, neither is
/// truncated.
///
/// In the Lean spec, this is `Arena.pushStr` (`CedarxSpec/Exec/Arena.lean`), which casts with
/// `Nat.toUInt32` in the same places.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_str(a: Arena, s: &Vec<u8>) -> (Arena, u32) {
    let off = a.data.len() as u32;
    let mut d = a.data;
    d.push(TAG_STR);
    let d = push_u32(d, s.len() as u32);
    let d = push_bytes(d, s);
    (Arena { data: d }, off)
}

/// Appends the uid with the type bytes `ty` and the eid bytes `eid` to the arena `a` and returns
/// the arena and the offset of the uid. The offset and the two length prefixes are cast to `u32`
/// without a check; as for [`push_str`], they are at most the length of the arena, so none is
/// truncated whenever the compiled policy set is written.
///
/// In the Lean spec, this is `Arena.pushUid` (`CedarxSpec/Exec/Arena.lean`), which casts with
/// `Nat.toUInt32` in the same places.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_uid(a: Arena, ty: &Vec<u8>, eid: &Vec<u8>) -> (Arena, u32) {
    let off = a.data.len() as u32;
    let mut d = a.data;
    d.push(TAG_UID);
    let d = push_u32(d, ty.len() as u32);
    let d = push_bytes(d, ty);
    let d = push_u32(d, eid.len() as u32);
    let d = push_bytes(d, eid);
    (Arena { data: d }, off)
}

/// `if v then 1 else 0` (`pushBool`, `pushIp`, `Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bool_byte(v: bool) -> u8 {
    if v { 1 } else { 0 }
}

/// Appends the ip address or range `(v6, pre, hi, lo)` to the arena `a` and returns the arena and
/// the offset of the value. The offset is cast to `u32` without a check; as for [`push_str`], it
/// is below the length of the arena, so it is not truncated whenever the compiled policy set is
/// written.
///
/// In the Lean spec, this is `Arena.pushIp` (`CedarxSpec/Exec/Arena.lean`), which casts with
/// `Nat.toUInt32` in the same place.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_ip(a: Arena, v6: bool, pre: u8, hi: u64, lo: u64) -> (Arena, u32) {
    let off = a.data.len() as u32;
    let mut d = a.data;
    d.push(TAG_IP);
    d.push(bool_byte(v6));
    d.push(pre);
    let d = push_u64(d, hi);
    let d = push_u64(d, lo);
    (Arena { data: d }, off)
}

/// `Arena.pushIpNet` (`Arena.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_ip_net(a: Arena, ip: &IpNet) -> (Arena, u32) {
    let (v6, pre, hi, lo) = ip_fields(ip);
    push_ip(a, v6, pre, hi, lo)
}
