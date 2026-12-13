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

//! The string functions the extension parsers call: `toNat?'` and `toInt?'`
//! (`Cedar/Spec/Ext/Util.lean:11,18`), and the searches that stand for
//! `String.splitToList (· = c)` and `String.splitOn "::"` (Lean's
//! `Init/Data/String/Legacy.lean`), on UTF-8 bytes. The parsers take the pieces as
//! subslices between the separators `find`, `find2` and `find_dcolon` return; nothing is
//! copied.
//!
//! The separators are ASCII, and a byte below 0x80 in UTF-8 is a whole character, so
//! splitting the bytes at a separator byte splits the characters at that character.
//! Lengths are byte lengths, where Lean counts characters. Every caller checks a length
//! and then that each character is an ASCII digit (or hex digit); a string with a
//! non-ASCII character fails the second check, and on ASCII the two lengths are equal.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The first `j >= i` with `s[j] == c`, or `s.len()`: the end of the piece of
/// `s.splitToList (· = c)` that starts at `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= s.len()
    ensures i <= r, r <= s.len()
))]
pub fn find(s: &[u8], i: usize, c: u8) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= j, j <= s.len(),
        decreases s.len() - j
    ))]
    while j < s.len() {
        if s[j] == c {
            return j;
        }
        j += 1;
    }
    j
}

/// The first `j >= i` with `s[j] == s[j + 1] == ':'`, or `s.len()`: the end of the piece
/// of `s.splitOn "::"` (`String.splitOnAux s "::"`) that starts at `i`. Lean matches the
/// separator from the left and a match does not overlap the previous one, so in `":::"`
/// the separator is at 0.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= s.len()
    ensures i <= r, r <= s.len(), r < s.len() ==> r + 1 < s.len()
))]
pub fn find_dcolon(s: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= j, j <= s.len(),
        decreases s.len() - j
    ))]
    while j < s.len() {
        if s[j] == b':' && j + 1 < s.len() && s[j + 1] == b':' {
            return j;
        }
        j += 1;
    }
    s.len()
}

/// `s.startsWith c` for one ASCII character `c`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r ==> s.len() > 0))]
pub fn starts_with(s: &[u8], c: u8) -> bool {
    s.len() > 0 && s[0] == c
}

/// The bound at which `to_nat` stops counting: `10^17`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const NAT_SAT: u64 = 100_000_000_000_000_000;

/// One digit of `to_nat`: `min(10 * acc + d, NAT_SAT)`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires acc <= 100_000_000_000_000_000u64, d <= 9
    ensures r <= 100_000_000_000_000_000u64
))]
pub fn nat_step(acc: u64, d: u8) -> u64 {
    let n = acc * 10 + d as u64;
    if n < NAT_SAT { n } else { NAT_SAT }
}

/// `toNat?' s` (`Util.lean:18`), saturated: `none` if `s` is empty or has a byte that is
/// not an ASCII digit (this covers `_`, which `toNat?'` rejects, and every non-ASCII
/// character), else `min(n, NAT_SAT)` for the number `n` the digits denote.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(v) ==> v <= 100_000_000_000_000_000u64
))]
pub fn to_nat(s: &[u8]) -> Option<u64> {
    if s.len() == 0 {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(), acc <= 100_000_000_000_000_000u64,
        decreases s.len() - i
    ))]
    while i < s.len() {
        let c = s[i];
        if c < b'0' || c > b'9' {
            return None;
        }
        acc = nat_step(acc, c - b'0');
        i += 1;
    }
    Some(acc)
}

/// `toInt?' s` (`Util.lean:11`): `String.toInt?` drops one leading `-` and reads the rest
/// with `toNat?`. The result is the sign (`true` for `-`) and `to_nat` of the digits.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(v) ==> v.1 <= 100_000_000_000_000_000u64
))]
pub fn to_int(s: &[u8]) -> Option<(bool, u64)> {
    if starts_with(s, b'-') {
        match to_nat(&s[1..s.len()]) {
            None => None,
            Some(n) => Some((true, n)),
        }
    } else {
        match to_nat(s) {
            None => None,
            Some(n) => Some((false, n)),
        }
    }
}
