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

//! Extension operators on the `i64` payloads of datetimes and durations, and
//! Cedar's `like`.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::prog::PatElem;

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const MS_PER_DAY: i64 = 86_400_000;

/// `toTime`: milliseconds since midnight.
#[inline(always)]
pub fn time_of_day(v: i64) -> i64 {
    let r = v % MS_PER_DAY;
    if r < 0 { r + MS_PER_DAY } else { r }
}

/// `toDate`: floor to midnight; `None` when that leaves the `i64` range.
#[inline(always)]
pub fn date_floor(v: i64) -> Option<i64> {
    let r = v % MS_PER_DAY;
    let t = v - r;
    if r < 0 {
        t.checked_sub(MS_PER_DAY)
    } else {
        Some(t)
    }
}

/// The mask of the low `w` bits of a 128-bit value, as `(hi, lo)`.
pub fn ip_low_mask(w: u64) -> (u64, u64) {
    if w >= 128 {
        (u64::MAX, u64::MAX)
    } else if w >= 64 {
        proof! {
            let s = (w - 64) as u64;
            assert(s < 64 ==> (1u64 << s) >= 1u64) by (bit_vector);
        }
        ((1u64 << (w - 64)) - 1, u64::MAX)
    } else {
        proof! { assert(w < 64 ==> (1u64 << w) >= 1u64) by (bit_vector); }
        (0, (1u64 << w) - 1)
    }
}

/// `(lo.hi, lo.lo, hi.hi, hi.lo)` of the address range of an IP value.
pub fn ip_range_of(v6: bool, pre: u8, ah: u64, al: u64) -> (u64, u64, u64, u64) {
    let n: u64 = if v6 { 128 } else { 32 };
    let w = if (pre as u64) <= n { n - pre as u64 } else { 0 };
    let (mh, ml) = ip_low_mask(w);
    let lh = ah & !mh;
    let ll = al & !ml;
    (lh, ll, lh | mh, ll | ml)
}

#[inline(always)]
pub fn u128_le(ah: u64, al: u64, bh: u64, bl: u64) -> bool {
    ah < bh || (ah == bh && al <= bl)
}

/// `IPNet.inRange`: the same version, and the range of `a` inside that of `b`.
pub fn ip_in_range(a: (bool, u8, u64, u64), b: (bool, u8, u64, u64)) -> bool {
    if a.0 != b.0 {
        return false;
    }
    let (lh1, ll1, hh1, hl1) = ip_range_of(a.0, a.1, a.2, a.3);
    let (lh2, ll2, hh2, hl2) = ip_range_of(b.0, b.1, b.2, b.3);
    u128_le(hh1, hl1, hh2, hl2) && u128_le(lh2, ll2, lh1, ll1)
}

pub fn ip_is_loopback(f: (bool, u8, u64, u64)) -> bool {
    if f.0 {
        ip_in_range(f, (true, 128, 0, 1))
    } else {
        ip_in_range(f, (false, 8, 0, 0x7F00_0000))
    }
}

pub fn ip_is_multicast(f: (bool, u8, u64, u64)) -> bool {
    if f.0 {
        ip_in_range(f, (true, 8, 0xFF00_0000_0000_0000, 0))
    } else {
        ip_in_range(f, (false, 4, 0, 0xE000_0000))
    }
}

/// The character starting at `s[i]`, decoded as UTF-8, and its length in
/// bytes; `i < end <= s.len()`. A byte that does not start a well-formed
/// sequence decodes as itself, with length 1 (the segments hold only valid
/// UTF-8, so this case does not occur on them).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < end, end <= s.len()
    ensures 1 <= r.1, r.1 <= end - i
))]
#[inline(always)]
pub fn utf8_at(s: &Vec<u8>, i: usize, end: usize) -> (u32, usize) {
    // The lead byte, then the room: one path per length (an `&&` chain falls
    // through to the later tests, which repeats them in the Lean translation).
    let b0 = s[i] as u32;
    let n = end - i;
    if b0 < 0xC0 {
        (b0, 1)
    } else if b0 < 0xE0 {
        if n >= 2 {
            (((b0 & 0x1F) << 6) | (s[i + 1] as u32 & 0x3F), 2)
        } else {
            (b0, 1)
        }
    } else if b0 < 0xF0 {
        if n >= 3 {
            (
                ((b0 & 0x0F) << 12) | ((s[i + 1] as u32 & 0x3F) << 6) | (s[i + 2] as u32 & 0x3F),
                3,
            )
        } else {
            (b0, 1)
        }
    } else if n >= 4 {
        (
            ((b0 & 0x07) << 18)
                | ((s[i + 1] as u32 & 0x3F) << 12)
                | ((s[i + 2] as u32 & 0x3F) << 6)
                | (s[i + 3] as u32 & 0x3F),
            4,
        )
    } else {
        (b0, 1)
    }
}

/// The state of `wildcard`: text position, pattern position, whether a `*`
/// was seen, the pattern position of the last `*`, the text position it is
/// matched up to, and the result (0 no match, 1 match, 2 undecided).
#[derive(Clone, Copy)]
pub struct Wild {
    pub ti: usize,
    pub pi: usize,
    pub has_star: bool,
    pub sp: usize,
    pub st: usize,
    pub res: u8,
}

/// One step of `wildcard`: advance in the pattern if its next element matches
/// at `ti`; otherwise let the last `*` match one more character.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        end <= s.len(), w.st <= w.ti, w.ti <= end, w.pi <= pat.len(),
        w.has_star ==> w.sp < pat.len(), w.res == 2,
    ensures
        w.st <= r.st, r.st <= r.ti, r.ti <= end, r.pi <= pat.len(),
        r.has_star ==> r.sp < pat.len(),
        r.res != 2 || r.st > w.st ||
            (r.st == w.st && (pat.len() - r.pi) + (end - r.ti) < (pat.len() - w.pi) + (end - w.ti)),
))]
#[inline(always)]
pub fn wild_step(s: &Vec<u8>, end: usize, pat: &Vec<PatElem>, w: Wild) -> Wild {
    let mut w = w;
    if w.pi < pat.len() {
        match pat[w.pi] {
            PatElem::Star => {
                w.has_star = true;
                w.sp = w.pi;
                w.st = w.ti;
                w.pi += 1;
                return w;
            }
            PatElem::Char(c) => {
                if w.ti < end {
                    let (d, l) = utf8_at(s, w.ti, end);
                    if d == c {
                        w.ti += l;
                        w.pi += 1;
                        return w;
                    }
                }
            }
        }
    } else if w.ti == end {
        w.res = 1;
        return w;
    }
    if w.has_star && w.st < end {
        let (_, l) = utf8_at(s, w.st, end);
        w.st += l;
        w.pi = w.sp + 1;
        w.ti = w.st;
    } else {
        w.res = 0;
    }
    w
}

/// Cedar's `like` on the string `s[o..o+n]`: `*` matches any sequence of
/// characters. Greedy matching that backtracks to the last `*`, which is exact
/// for patterns whose only wildcard is `*`. `false` if the range is not in
/// `s`.
pub fn wildcard(s: &Vec<u8>, o: usize, n: usize, pat: &Vec<PatElem>) -> bool {
    if n > s.len() || o > s.len() - n {
        return false;
    }
    let end = o + n;
    let mut w = Wild {
        ti: o,
        pi: 0,
        has_star: false,
        sp: 0,
        st: o,
        res: 2,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= s.len(), w.st <= w.ti, w.ti <= end, w.pi <= pat.len(),
            w.has_star ==> w.sp < pat.len(),
        decreases (if w.res == 2 { 1int } else { 0int }), end - w.st, (pat.len() - w.pi) + (end - w.ti)
    ))]
    while w.res == 2 {
        w = wild_step(s, end, pat, w);
    }
    w.res == 1
}
