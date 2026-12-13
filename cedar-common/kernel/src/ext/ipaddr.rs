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

//! Cedar's `ip` parser (`Cedar/Spec/Ext/IPAddr.lean:141-237`). Lean's `CIDR w` has an
//! address `BitVec (2^w)` and a prefix `Option (BitVec w)`, `none` for the full width
//! (`IPNetPrefix.ofNat`, line 66); here the address is a `u32` or `u128` and the prefix an
//! `Option<u8>`, below 32 or 128.

use crate::ext::util::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `CIDR V4_WIDTH`.
pub struct Cidr4 {
    pub addr: u32,
    pub pre: Option<u8>,
}

/// `CIDR V6_WIDTH`.
pub struct Cidr6 {
    pub addr: u128,
    pub pre: Option<u8>,
}

/// `IPNet` (line 104).
pub enum IpNet {
    V4(Cidr4),
    V6(Cidr6),
}

/// `IPNetPrefix.ofNat w n` (line 66), with `size = 2^w`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires size <= 128
))]
pub fn prefix_of_nat(n: u64, size: u64) -> Option<u8> {
    if n < size { Some(n as u8) } else { None }
}

/// `s = "0"`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn is_zero(s: &[u8]) -> bool {
    s.len() == 1 && s[0] == b'0'
}

/// `parsePrefixNat s digits size` (line 141): 1 to `digits` digits, no leading zero, at
/// most `size`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(n) ==> n <= size
))]
pub fn parse_prefix_nat(s: &[u8], digits: usize, size: u64) -> Option<u64> {
    let len = s.len();
    if 0 < len && len <= digits && (!starts_with(s, b'0') || is_zero(s)) {
        match to_nat(s) {
            None => None,
            Some(n) => {
                if n <= size {
                    Some(n)
                } else {
                    None
                }
            }
        }
    } else {
        None
    }
}

/// `parseNumV4` (line 149): 1 to 3 digits, no leading zero, at most 255.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn parse_num_v4(s: &[u8]) -> Option<u8> {
    let len = s.len();
    if 0 < len && len <= 3 && (!starts_with(s, b'0') || is_zero(s)) {
        match to_nat(s) {
            None => None,
            Some(n) => {
                if n <= 0xff {
                    Some(n as u8)
                } else {
                    None
                }
            }
        }
    } else {
        None
    }
}

/// `IPv4Addr.mk` (line 47): `a0 ++ a1 ++ a2 ++ a3`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ipv4_mk(a0: u8, a1: u8, a2: u8, a3: u8) -> u32 {
    (a0 as u32) * 0x100_0000 + (a1 as u32) * 0x1_0000 + (a2 as u32) * 0x100 + (a3 as u32)
}

/// `parseSegsV4` (line 157): four numbers separated by `.`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn parse_segs_v4(s: &[u8]) -> Option<u32> {
    let j0 = find(s, 0, b'.');
    if j0 == s.len() {
        return None;
    }
    let j1 = find(s, j0 + 1, b'.');
    if j1 == s.len() {
        return None;
    }
    let j2 = find(s, j1 + 1, b'.');
    if j2 == s.len() {
        return None;
    }
    if find(s, j2 + 1, b'.') != s.len() {
        return None;
    }
    match parse_num_v4(&s[0..j0]) {
        None => None,
        Some(a0) => match parse_num_v4(&s[j0 + 1..j1]) {
            None => None,
            Some(a1) => match parse_num_v4(&s[j1 + 1..j2]) {
                None => None,
                Some(a2) => match parse_num_v4(&s[j2 + 1..s.len()]) {
                    None => None,
                    Some(a3) => Some(ipv4_mk(a0, a1, a2, a3)),
                },
            },
        },
    }
}

/// The prefix of `parseIPv4Net` and `parseIPv6Net`, `j` being the first `/` of `s` (or
/// `s.len()`): the full width `size` if there is no `/`, `parsePrefixNat` of the rest if
/// there is one.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires j <= s.len()
    ensures r matches Some(n) ==> n <= size
))]
pub fn net_prefix(s: &[u8], j: usize, digits: usize, size: u64) -> Option<u64> {
    if j == s.len() {
        Some(size)
    } else if find(s, j + 1, b'/') == s.len() {
        parse_prefix_nat(&s[j + 1..s.len()], digits, size)
    } else {
        None
    }
}

/// `parseIPv4Net` (line 167), `j` being the first `/` of `s` (or `s.len()`). The address is
/// read before the prefix, so a string without `.`, such as an IPv6 address, fails before its
/// prefix is parsed.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j <= s.len()
))]
pub fn parse_ipv4_net(s: &[u8], j: usize) -> Option<IpNet> {
    match parse_segs_v4(&s[0..j]) {
        None => None,
        Some(v4) => match net_prefix(s, j, 2, 32) {
            None => None,
            Some(pre) => Some(IpNet::V4(Cidr4 {
                addr: v4,
                pre: prefix_of_nat(pre, 32),
            })),
        },
    }
}

/// `toHexNat c` (line 182) if `isHexDigit c` (line 179), else 16. The arithmetic is on `u32`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if 48 <= c && c <= 57 { c - 48 } else if 97 <= c && c <= 102 { c - 87 }
        else if 65 <= c && c <= 70 { c - 55 } else { 16 })
))]
#[inline(always)]
pub fn hex_val(c: u8) -> u32 {
    let c = c as u32;
    if 48 <= c && c <= 57 {
        c - 48
    } else if 97 <= c && c <= 102 {
        c - 87
    } else if 65 <= c && c <= 70 {
        c - 55
    } else {
        16
    }
}

/// `parseNumSegsV6` (line 199): `[]` for the empty string, else `parseNumV6` of each
/// piece between `:`. The inner loop reads the hex digits from `i`, at most 5, in one pass;
/// the piece that starts at `i` is a segment when 1 to 4 of them end at a `:` or at the end.
/// Otherwise `parseNumV6` fails on the piece too: it is empty, has a fifth hex digit, or has
/// another byte. The segments are appended to `acc`, which holds `k` of them, as
/// base-`2^16` digits, and the result is the new value and count; `None` if a piece is not
/// a segment or there would be more than 8, which `parseSegsV6` rejects too.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k <= 8,
        k <= 0 ==> acc < 1u128,
        k <= 1 ==> acc < 0x1_0000u128,
        k <= 2 ==> acc < 0x1_0000_0000u128,
        k <= 3 ==> acc < 0x1_0000_0000_0000u128,
        k <= 4 ==> acc < 0x1_0000_0000_0000_0000u128,
        k <= 5 ==> acc < 0x1_0000_0000_0000_0000_0000u128,
        k <= 6 ==> acc < 0x1_0000_0000_0000_0000_0000_0000u128,
        k <= 7 ==> acc < 0x1_0000_0000_0000_0000_0000_0000_0000u128
    ensures r matches Some(v) ==> v.1 <= 8
        && (v.1 <= 0 ==> v.0 < 1u128)
        && (v.1 <= 1 ==> v.0 < 0x1_0000u128)
        && (v.1 <= 2 ==> v.0 < 0x1_0000_0000u128)
        && (v.1 <= 3 ==> v.0 < 0x1_0000_0000_0000u128)
        && (v.1 <= 4 ==> v.0 < 0x1_0000_0000_0000_0000u128)
        && (v.1 <= 5 ==> v.0 < 0x1_0000_0000_0000_0000_0000u128)
        && (v.1 <= 6 ==> v.0 < 0x1_0000_0000_0000_0000_0000_0000u128)
        && (v.1 <= 7 ==> v.0 < 0x1_0000_0000_0000_0000_0000_0000_0000u128)
))]
pub fn parse_num_segs_v6(s: &[u8], acc: u128, k: usize) -> Option<(u128, usize)> {
    if s.len() == 0 {
        return Some((acc, k));
    }
    let mut acc = acc;
    let mut k = k;
    let mut i = 0;
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(), k <= 8,
            k <= 0 ==> acc < 1u128,
            k <= 1 ==> acc < 0x1_0000u128,
            k <= 2 ==> acc < 0x1_0000_0000u128,
            k <= 3 ==> acc < 0x1_0000_0000_0000u128,
            k <= 4 ==> acc < 0x1_0000_0000_0000_0000u128,
            k <= 5 ==> acc < 0x1_0000_0000_0000_0000_0000u128,
            k <= 6 ==> acc < 0x1_0000_0000_0000_0000_0000_0000u128,
            k <= 7 ==> acc < 0x1_0000_0000_0000_0000_0000_0000_0000u128,
        decreases (if done { 0int } else { s.len() - i + 1 })
    ))]
    while !done {
        let mut j = i;
        let mut n: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= j, j <= s.len(), j - i <= 5, k <= 8,
                k <= 0 ==> acc < 1u128,
                k <= 1 ==> acc < 0x1_0000u128,
                k <= 2 ==> acc < 0x1_0000_0000u128,
                k <= 3 ==> acc < 0x1_0000_0000_0000u128,
                k <= 4 ==> acc < 0x1_0000_0000_0000_0000u128,
                k <= 5 ==> acc < 0x1_0000_0000_0000_0000_0000u128,
                k <= 6 ==> acc < 0x1_0000_0000_0000_0000_0000_0000u128,
                k <= 7 ==> acc < 0x1_0000_0000_0000_0000_0000_0000_0000u128,
                j - i == 0 ==> n == 0,
                j - i <= 1 ==> n < 0x10,
                j - i <= 2 ==> n < 0x100,
                j - i <= 3 ==> n < 0x1000,
                j - i <= 4 ==> n < 0x1_0000,
                n < 0x10_0000,
            decreases s.len() - j
        ))]
        while j < s.len() && j - i < 5 && hex_val(s[j]) < 16 {
            n = n * 16 + hex_val(s[j]);
            j += 1;
        }
        if j == i || j - i > 4 || (j < s.len() && s[j] != b':') {
            return None;
        }
        if k >= 8 {
            return None;
        }
        acc = acc * 0x1_0000 + n as u128;
        k += 1;
        if j < s.len() {
            i = j + 1;
        } else {
            done = true;
        }
    }
    Some((acc, k))
}

/// `z` zero segments appended to the `k` segments of `acc` (`ns1 ++ List.replicate z 0`),
/// and the new count.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k + z <= 8,
        k <= 0 ==> acc < 1u128,
        k <= 1 ==> acc < 0x1_0000u128,
        k <= 2 ==> acc < 0x1_0000_0000u128,
        k <= 3 ==> acc < 0x1_0000_0000_0000u128,
        k <= 4 ==> acc < 0x1_0000_0000_0000_0000u128,
        k <= 5 ==> acc < 0x1_0000_0000_0000_0000_0000u128,
        k <= 6 ==> acc < 0x1_0000_0000_0000_0000_0000_0000u128,
        k <= 7 ==> acc < 0x1_0000_0000_0000_0000_0000_0000_0000u128
    ensures r.1 == k + z
        && (r.1 <= 0 ==> r.0 < 1u128)
        && (r.1 <= 1 ==> r.0 < 0x1_0000u128)
        && (r.1 <= 2 ==> r.0 < 0x1_0000_0000u128)
        && (r.1 <= 3 ==> r.0 < 0x1_0000_0000_0000u128)
        && (r.1 <= 4 ==> r.0 < 0x1_0000_0000_0000_0000u128)
        && (r.1 <= 5 ==> r.0 < 0x1_0000_0000_0000_0000_0000u128)
        && (r.1 <= 6 ==> r.0 < 0x1_0000_0000_0000_0000_0000_0000u128)
        && (r.1 <= 7 ==> r.0 < 0x1_0000_0000_0000_0000_0000_0000_0000u128)
))]
pub fn pad_segs(acc: u128, k: usize, z: usize) -> (u128, usize) {
    let mut a = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= z, k + z <= 8,
            k + i <= 0 ==> a < 1u128,
            k + i <= 1 ==> a < 0x1_0000u128,
            k + i <= 2 ==> a < 0x1_0000_0000u128,
            k + i <= 3 ==> a < 0x1_0000_0000_0000u128,
            k + i <= 4 ==> a < 0x1_0000_0000_0000_0000u128,
            k + i <= 5 ==> a < 0x1_0000_0000_0000_0000_0000u128,
            k + i <= 6 ==> a < 0x1_0000_0000_0000_0000_0000_0000u128,
            k + i <= 7 ==> a < 0x1_0000_0000_0000_0000_0000_0000_0000u128,
        decreases z - i
    ))]
    while i < z {
        a = a * 0x1_0000;
        i += 1;
    }
    (a, k + z)
}

/// `parseSegsV6` (line 204): the pieces of `splitOn "::"`; one piece as is, two pieces with
/// zeros between them up to 8 segments, if they have fewer than 8 together. The second
/// piece is read twice: first for its count, then appended after the zeros.
/// `n1 + n2 < 8` is tested as `n1 < 8 && n2 < 8 - n1`, which cannot overflow.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn parse_segs_v6(s: &[u8]) -> Option<u128> {
    let p = find_dcolon(s, 0);
    if p == s.len() {
        return match parse_num_segs_v6(s, 0, 0) {
            None => None,
            Some(r) => {
                if r.1 == 8 {
                    Some(r.0)
                } else {
                    None
                }
            }
        };
    }
    if find_dcolon(s, p + 2) != s.len() {
        return None;
    }
    let s1 = &s[0..p];
    let s2 = &s[p + 2..s.len()];
    match parse_num_segs_v6(s1, 0, 0) {
        None => None,
        Some(r1) => match parse_num_segs_v6(s2, 0, 0) {
            None => None,
            Some(r2) => {
                if r1.1 < 8 && r2.1 < 8 - r1.1 {
                    let z = pad_segs(r1.0, r1.1, 8 - (r1.1 + r2.1));
                    match parse_num_segs_v6(s2, z.0, z.1) {
                        None => None,
                        Some(r) => Some(r.0),
                    }
                } else {
                    None
                }
            }
        },
    }
}

/// `parseIPv6Net` (line 221), `j` being the first `/` of `s` (or `s.len()`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j <= s.len()
))]
pub fn parse_ipv6_net(s: &[u8], j: usize) -> Option<IpNet> {
    match net_prefix(s, j, 3, 128) {
        None => None,
        Some(pre) => match parse_segs_v6(&s[0..j]) {
            None => None,
            Some(v6) => Some(IpNet::V6(Cidr6 {
                addr: v6,
                pre: prefix_of_nat(pre, 128),
            })),
        },
    }
}

/// `IPAddr.ip` (line 237), which is `parse` (233), of `b[o..q]`: IPv4 first, then IPv6. Both
/// split at the first `/`, found once.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
pub fn ip(b: &[u8], o: usize, q: usize) -> Option<IpNet> {
    let s = &b[o..q];
    let j = find(s, 0, b'/');
    match parse_ipv4_net(s, j) {
        Some(v4) => Some(v4),
        None => parse_ipv6_net(s, j),
    }
}

/// `IPNetPrefix.toNat` (`Cedar/Spec/Ext/IPAddr.lean:69`) as a `u8`: the prefix, or the
/// address width `w` for none.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn prefix_to_u8(p: &Option<u8>, w: u8) -> u8 {
    match p {
        Some(n) => *n,
        None => w,
    }
}

/// `ipFields`: `(v6, prefix, hi, lo)`, as `Arena.pushIpNet` stores them.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ip_fields(ip: &IpNet) -> (bool, u8, u64, u64) {
    match ip {
        IpNet::V4(c) => (false, prefix_to_u8(&c.pre, 32), 0, c.addr as u64),
        IpNet::V6(c) => (
            true,
            prefix_to_u8(&c.pre, 128),
            (c.addr >> 64) as u64,
            c.addr as u64,
        ),
    }
}
