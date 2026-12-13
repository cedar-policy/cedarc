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

//! Cedar's `decimal` parser (`Cedar/Spec/Ext/Decimal.lean`). A `Decimal` is an `Int64`,
//! the value times `10^4`; here an `i64`.

use crate::ext::util::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `DECIMAL_DIGITS` (`Decimal.lean:36`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const DECIMAL_DIGITS: usize = 4;

/// `r * Int.pow 10 (DECIMAL_DIGITS - rlen)` for `1 <= rlen <= 4`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires r <= 100_000_000_000_000_000u64
    ensures res <= 100_000_000_000_000_000_000u128
))]
pub fn frac_part(r: u64, rlen: usize) -> u128 {
    if rlen == 1 {
        (r as u128) * 1000
    } else if rlen == 2 {
        (r as u128) * 100
    } else if rlen == 3 {
        (r as u128) * 10
    } else {
        r as u128
    }
}

/// The value of `parse` once both parts are read: `l * 10^4 ± r * 10^(4 - rlen)` (minus
/// if `neg`, the left part starting with `-`, whose value is then `-l`), then
/// `decimal?` (`Decimal.lean:45`, `Int64.ofInt?`): `none` outside `[-2^63, 2^63)`.
/// `l` and `r` are saturated at `NAT_SAT`; a saturated `l` gives a magnitude of at
/// least `10^21`, out of range as the exact one is.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires l <= 100_000_000_000_000_000u64, r <= 100_000_000_000_000_000u64
))]
pub fn decimal_of(neg: bool, l: u64, r: u64, rlen: usize) -> Option<i64> {
    let m = (l as u128) * 10000 + frac_part(r, rlen);
    if !neg {
        if m <= 0x7FFF_FFFF_FFFF_FFFF {
            Some(m as i64)
        } else {
            None
        }
    } else if m < 0x8000_0000_0000_0000 {
        Some(0 - (m as i64))
    } else if m == 0x8000_0000_0000_0000 {
        Some(-0x7FFF_FFFF_FFFF_FFFF - 1)
    } else {
        None
    }
}

/// `s = "-"`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn is_minus(s: &[u8]) -> bool {
    s.len() == 1 && s[0] == b'-'
}

/// `Decimal.parse` (`Decimal.lean:48`), which is `decimal`, of `b[o..q]`: exactly one `.`, a
/// left part `toInt?'` reads (not `-` alone), a right part of 1 to 4 digits.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
pub fn parse(b: &[u8], o: usize, q: usize) -> Option<i64> {
    let s = &b[o..q];
    let d = find(s, 0, b'.');
    if d == s.len() {
        return None;
    }
    if find(s, d + 1, b'.') != s.len() {
        return None;
    }
    let l = &s[0..d];
    let r = &s[d + 1..s.len()];
    if is_minus(l) {
        return None;
    }
    let rlen = r.len();
    if rlen == 0 || rlen > DECIMAL_DIGITS {
        return None;
    }
    match to_int(l) {
        None => None,
        Some(lv) => match to_nat(r) {
            None => None,
            Some(rv) => decimal_of(starts_with(l, b'-'), lv.1, rv, rlen),
        },
    }
}
