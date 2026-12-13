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

//! Cedar's `datetime` and `duration` parsers (`Cedar/Spec/Ext/Datetime.lean`). A
//! `Datetime` and a `Duration` are an `Int64` of milliseconds; here an `i64`.
//!
//! `Datetime.parse` (line 119) runs five `Std.Time` formats (lines 74-78). Their parsers
//! are those of `Std/Time/Format/Basic.lean` in Lean v4.36.0: `yyyy` is `parseNum 4`
//! (line 672, exactly 4 ASCII digits), `MM`, `dd`, `HH`, `mm`, `ss` are `parseNum 2`
//! bounded by `parseNatToBounded` (690) to the `Ordinal` of the unit (month 1-12, day
//! 1-31, hour 0-23, minute 0-59, second 0-59 since `allowLeapSeconds` is false),
//! `SSS` is `parseFractionNum 3 9` (684: 3 digits, nanoseconds `d * 10^6`), `xx` is
//! `parseOffset .yes .no false` (703), and each format ends with `eof`. `build` (985)
//! then checks `day ≤ Month.days year.isLeap month` and the timestamp is
//! `toEpochDay` (`Std/Time/Date/PlainDate.lean:146`) in seconds plus the time, minus the
//! offset. Every value is a whole number of milliseconds, so the millisecond count is
//! exact.
//!
//! `Datetime.parse` first runs three checks (`dateContainsLeapSeconds`, `checkOffsetLen`,
//! `tzOffsetMinsLt60`). Of the strings the formats accept, they reject only those with an
//! offset of fewer than four digits, so `formats` tries the offset formats at the length of a
//! four-digit offset and does not run the checks.
//!
//! Lengths are byte lengths, where Lean counts characters. Every format accepts only
//! ASCII, so a string with a non-ASCII character fails all five in both.
//!
//! The helpers are `#[inline(always)]`: each is a few instructions, and out of line each call
//! costs more than its body (`examples/ext_bench`, `valgrind --tool=callgrind`). Aeneas ignores
//! the attribute.

use crate::ext::util::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `MAX_OFFSET_SECONDS` (line 72).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const MAX_OFFSET_SECONDS: i64 = 86400;

/// `c.isDigit` on one byte.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (b'0' <= c && c <= b'9')
))]
pub fn is_digit(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

/// The digit at `i`, if `s[i]` is one (`satisfy Char.isDigit`). The subtraction is on `u32`: on
/// `u8` the compiler does the arithmetic in 8 bits and zero-extends after each digit.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(d) ==> d <= 9 && i < s.len()
))]
pub fn digit(s: &[u8], i: usize) -> Option<u32> {
    if i < s.len() && is_digit(s[i]) {
        Some(s[i] as u32 - 48)
    } else {
        None
    }
}

/// `parseNum 2` at `i`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 0x10000
    ensures r matches Some(d) ==> d <= 99
))]
pub fn num2(s: &[u8], i: usize) -> Option<u32> {
    match digit(s, i) {
        None => None,
        Some(a) => match digit(s, i + 1) {
            None => None,
            Some(b) => Some(a * 10 + b),
        },
    }
}

/// `parseNum 3` at `i`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 0x1000
    ensures r matches Some(d) ==> d <= 999
))]
pub fn num3(s: &[u8], i: usize) -> Option<u32> {
    match num2(s, i) {
        None => None,
        Some(a) => match digit(s, i + 2) {
            None => None,
            Some(b) => Some(a * 10 + b),
        },
    }
}

/// `parseNum 4` at `i`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 0x1000
    ensures r matches Some(d) ==> d <= 9999
))]
pub fn num4(s: &[u8], i: usize) -> Option<u32> {
    match num2(s, i) {
        None => None,
        Some(a) => match num2(s, i + 2) {
            None => None,
            Some(b) => Some(a * 100 + b),
        },
    }
}

/// `pstring c` at `i` for one ASCII character `c`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn lit(s: &[u8], i: usize, c: u8) -> bool {
    i < s.len() && s[i] == c
}

/// `num2` bounded to `[lo, hi]` (`parseNatToBounded (parseNum 2)`).
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 0x1000
    ensures r matches Some(d) ==> lo <= d && d <= hi && d <= 99
))]
pub fn bounded2(s: &[u8], i: usize, lo: u32, hi: u32) -> Option<u32> {
    match num2(s, i) {
        None => None,
        Some(d) => {
            if lo <= d && d <= hi {
                Some(d)
            } else {
                None
            }
        }
    }
}

/// The fields a format reads (`DateBuilder`, `Basic.lean:885`, for the modifiers of the
/// five formats); `milli` is the `S` nanoseconds divided by `10^6`, `offset` the `x`
/// offset in seconds (`Offset.zero` if the format has none).
pub struct Fields {
    pub year: u32,
    pub month: u32,
    pub day: u32,
    pub hour: u32,
    pub minute: u32,
    pub second: u32,
    pub milli: u32,
    pub offset: i64,
}

/// `yyyy-MM-dd` at 0: year, month, day.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(v) ==> v.0 <= 9999 && 1 <= v.1 && v.1 <= 12 && 1 <= v.2 && v.2 <= 31
))]
pub fn date_part(s: &[u8]) -> Option<(u32, u32, u32)> {
    match num4(s, 0) {
        None => None,
        Some(y) => {
            if lit(s, 4, b'-') {
                match bounded2(s, 5, 1, 12) {
                    None => None,
                    Some(m) => {
                        if lit(s, 7, b'-') {
                            match bounded2(s, 8, 1, 31) {
                                None => None,
                                Some(d) => Some((y, m, d)),
                            }
                        } else {
                            None
                        }
                    }
                }
            } else {
                None
            }
        }
    }
}

/// `'T'HH:mm:ss` at 10: hour, minute, second.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(v) ==> v.0 <= 23 && v.1 <= 59 && v.2 <= 59
))]
pub fn time_part(s: &[u8]) -> Option<(u32, u32, u32)> {
    if !lit(s, 10, b'T') {
        return None;
    }
    match bounded2(s, 11, 0, 23) {
        None => None,
        Some(h) => {
            if lit(s, 13, b':') {
                match bounded2(s, 14, 0, 59) {
                    None => None,
                    Some(m) => {
                        if lit(s, 16, b':') {
                            match bounded2(s, 17, 0, 59) {
                                None => None,
                                Some(sec) => Some((h, m, sec)),
                            }
                        } else {
                            None
                        }
                    }
                }
            } else {
                None
            }
        }
    }
}

/// `.SSS` at 19: the milliseconds.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(v) ==> v <= 999
))]
pub fn millis_part(s: &[u8]) -> Option<u32> {
    if lit(s, 19, b'.') { num3(s, 20) } else { None }
}

/// `parseOneOrTwoNum` (`Basic.lean:697`) at `i`: one digit and, if the next byte is a
/// digit, that one too. Returns the value and the position after it.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 0x10000
    ensures r matches Some(v) ==> v.0 <= 99 && v.1 <= i + 2
))]
pub fn one_or_two(s: &[u8], i: usize) -> Option<(u32, usize)> {
    match digit(s, i) {
        None => None,
        Some(a) => match digit(s, i + 1) {
            None => Some((a, i + 1)),
            Some(b) => Some((a * 10 + b, i + 2)),
        },
    }
}

/// `parseOffset .yes .no false` (`Basic.lean:703`) at `i`: a sign, hours (at most 23),
/// minutes (at most 59), no colon. Returns the signed offset in seconds and the position
/// after it.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 0x1000
    ensures r matches Some(v) ==> -86400 < v.0 && v.0 < 86400 && v.1 <= i + 5
))]
pub fn offset_part(s: &[u8], i: usize) -> Option<(i64, usize)> {
    let neg = lit(s, i, b'-');
    if !neg && !lit(s, i, b'+') {
        return None;
    }
    match one_or_two(s, i + 1) {
        None => None,
        Some(h) => {
            if h.0 > 23 {
                return None;
            }
            match one_or_two(s, h.1) {
                None => None,
                Some(m) => {
                    if m.0 > 59 {
                        return None;
                    }
                    let secs = (h.0 as i64) * 3600 + (m.0 as i64) * 60;
                    if neg {
                        Some((0 - secs, m.1))
                    } else {
                        Some((secs, m.1))
                    }
                }
            }
        }
    }
}

/// The `Fields` of a date, a time, milliseconds and an offset.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.year == d.0, r.month == d.1, r.day == d.2, r.hour == t.0, r.minute == t.1,
        r.second == t.2, r.milli == milli, r.offset == offset
))]
pub fn fields_of(d: (u32, u32, u32), t: (u32, u32, u32), milli: u32, offset: i64) -> Fields {
    Fields {
        year: d.0,
        month: d.1,
        day: d.2,
        hour: t.0,
        minute: t.1,
        second: t.2,
        milli,
        offset,
    }
}

/// `DateOnly` (line 74): `yyyy-MM-dd`, then `eof`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> f.year <= 9999 && 1 <= f.month && f.month <= 12
        && 1 <= f.day && f.day <= 31 && f.hour <= 23 && f.minute <= 59 && f.second <= 59
        && f.milli <= 999 && -86400 < f.offset && f.offset < 86400
))]
pub fn date_only(s: &[u8]) -> Option<Fields> {
    match date_part(s) {
        None => None,
        Some(d) => {
            if s.len() == 10 {
                Some(fields_of(d, (0, 0, 0), 0, 0))
            } else {
                None
            }
        }
    }
}

/// `DateUTC` (line 75): `yyyy-MM-dd'T'HH:mm:ss'Z'`, then `eof`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> f.year <= 9999 && 1 <= f.month && f.month <= 12
        && 1 <= f.day && f.day <= 31 && f.hour <= 23 && f.minute <= 59 && f.second <= 59
        && f.milli <= 999 && -86400 < f.offset && f.offset < 86400
))]
pub fn date_utc(s: &[u8]) -> Option<Fields> {
    match date_part(s) {
        None => None,
        Some(d) => match time_part(s) {
            None => None,
            Some(t) => {
                if lit(s, 19, b'Z') && s.len() == 20 {
                    Some(fields_of(d, t, 0, 0))
                } else {
                    None
                }
            }
        },
    }
}

/// `DateUTCWithMillis` (line 76): `yyyy-MM-dd'T'HH:mm:ss.SSS'Z'`, then `eof`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> f.year <= 9999 && 1 <= f.month && f.month <= 12
        && 1 <= f.day && f.day <= 31 && f.hour <= 23 && f.minute <= 59 && f.second <= 59
        && f.milli <= 999 && -86400 < f.offset && f.offset < 86400
))]
pub fn date_utc_millis(s: &[u8]) -> Option<Fields> {
    match date_part(s) {
        None => None,
        Some(d) => match time_part(s) {
            None => None,
            Some(t) => match millis_part(s) {
                None => None,
                Some(ms) => {
                    if lit(s, 23, b'Z') && s.len() == 24 {
                        Some(fields_of(d, t, ms, 0))
                    } else {
                        None
                    }
                }
            },
        },
    }
}

/// `DateWithOffset` (line 77): `yyyy-MM-dd'T'HH:mm:ssxx`, then `eof`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> f.year <= 9999 && 1 <= f.month && f.month <= 12
        && 1 <= f.day && f.day <= 31 && f.hour <= 23 && f.minute <= 59 && f.second <= 59
        && f.milli <= 999 && -86400 < f.offset && f.offset < 86400
))]
pub fn date_offset(s: &[u8]) -> Option<Fields> {
    match date_part(s) {
        None => None,
        Some(d) => match time_part(s) {
            None => None,
            Some(t) => match offset_part(s, 19) {
                None => None,
                Some(o) => {
                    if o.1 == s.len() {
                        Some(fields_of(d, t, 0, o.0))
                    } else {
                        None
                    }
                }
            },
        },
    }
}

/// `DateWithOffsetAndMillis` (line 78): `yyyy-MM-dd'T'HH:mm:ss.SSSxx`, then `eof`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> f.year <= 9999 && 1 <= f.month && f.month <= 12
        && 1 <= f.day && f.day <= 31 && f.hour <= 23 && f.minute <= 59 && f.second <= 59
        && f.milli <= 999 && -86400 < f.offset && f.offset < 86400
))]
pub fn date_offset_millis(s: &[u8]) -> Option<Fields> {
    match date_part(s) {
        None => None,
        Some(d) => match time_part(s) {
            None => None,
            Some(t) => match millis_part(s) {
                None => None,
                Some(ms) => match offset_part(s, 23) {
                    None => None,
                    Some(o) => {
                        if o.1 == s.len() {
                            Some(fields_of(d, t, ms, o.0))
                        } else {
                            None
                        }
                    }
                },
            },
        },
    }
}

/// `Year.Offset.isLeap` (`Std/Time/Date/Unit/Year.lean:94`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn is_leap(y: u32) -> bool {
    y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

/// `Month.Ordinal.days leap m` (`Std/Time/Date/Unit/Month.lean:263`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn month_days(leap: bool, m: u32) -> u32 {
    if m == 2 {
        if leap { 29 } else { 28 }
    } else if m == 4 || m == 6 || m == 9 || m == 11 {
        30
    } else {
        31
    }
}

/// `PlainDate.toEpochDay` (`Std/Time/Date/PlainDate.lean:146`), computed on the year shifted by
/// 400 so that every operand is unsigned (the year is `year - 1` before March, which is `-1`
/// for year 0). With `y = year - (month <= 2)`, the spec's era is `y.tdiv 400` for `y >= 0` and
/// `-1` for `y = -1`, one less than the era of `y + 400`; the year of the era and the day of the
/// era are the same.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires year <= 9999, 1 <= month, month <= 12, 1 <= day, day <= 31
    ensures -800000 <= r && r <= 3000000
))]
pub fn to_epoch_day(year: u32, month: u32, day: u32) -> i64 {
    let y = if month > 2 { year + 400 } else { year + 399 };
    let era = y / 400;
    let yoe = y - era * 400;
    let mp = if month > 2 { month - 3 } else { month + 9 };
    let doy = (153 * mp + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    (era as i64) * 146097 + (doe as i64) - 865565
}

/// `build` (`Basic.lean:985`) for the five formats, then the rest of `Datetime.parse`
/// (line 131): `none` if the day is past the end of the month or the offset is not
/// below `MAX_OFFSET_SECONDS`, else the milliseconds since the epoch, `datetime?` of a
/// value that always fits in an `Int64` here.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires f.year <= 9999, 1 <= f.month, f.month <= 12, 1 <= f.day, f.day <= 31,
        f.hour <= 23, f.minute <= 59, f.second <= 59, f.milli <= 999,
        -86400 < f.offset, f.offset < 86400
))]
pub fn build(f: Fields) -> Option<i64> {
    if f.day > month_days(is_leap(f.year), f.month) {
        return None;
    }
    if !(f.offset < MAX_OFFSET_SECONDS && 0 - f.offset < MAX_OFFSET_SECONDS) {
        return None;
    }
    let days = to_epoch_day(f.year, f.month, f.day);
    let secs = days * 86400 + (f.hour as i64) * 3600 + (f.minute as i64) * 60 + (f.second as i64)
        - f.offset;
    Some(secs * 1000 + (f.milli as i64))
}

/// The `<|>` of the five formats (line 123), as one test of the byte after the date and of the
/// byte after the time: they are exclusive, so at most one can parse. The offset formats are
/// tried only at the length of a four-digit offset (`hhmm`), the only one `checkOffsetLen`
/// (line 109) accepts; `dateContainsLeapSeconds` (83) and `tzOffsetMinsLt60` (92) reject
/// nothing these formats accept (seconds are below 60, offset minutes below 60).
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> f.year <= 9999 && 1 <= f.month && f.month <= 12
        && 1 <= f.day && f.day <= 31 && f.hour <= 23 && f.minute <= 59 && f.second <= 59
        && f.milli <= 999 && -86400 < f.offset && f.offset < 86400
))]
pub fn formats(s: &[u8]) -> Option<Fields> {
    if s.len() == 10 {
        date_only(s)
    } else if lit(s, 19, b'Z') {
        date_utc(s)
    } else if lit(s, 19, b'.') {
        if lit(s, 23, b'Z') {
            date_utc_millis(s)
        } else if s.len() == 28 {
            date_offset_millis(s)
        } else {
            None
        }
    } else if s.len() == 24 {
        date_offset(s)
    } else {
        None
    }
}

/// `Datetime.parse` (line 119), which `datetime` abbreviates, of `b[o..q]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
pub fn parse(b: &[u8], o: usize, q: usize) -> Option<i64> {
    let s = &b[o..q];
    match formats(s) {
        None => None,
        Some(f) => build(f),
    }
}

/// The suffixes of `durationUnits?` (line 197): `ms`, `s`, `m`, `h`, `d`.
pub enum Unit {
    Ms,
    S,
    M,
    H,
    D,
}

/// `suffix.length`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if (*u matches Unit::Ms) { 2int } else { 1int })
))]
pub fn unit_len(u: &Unit) -> usize {
    match u {
        Unit::Ms => 2,
        _ => 1,
    }
}

/// `s.endsWith suffix`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> s.len() >= (if (*u matches Unit::Ms) { 2int } else { 1int })
))]
pub fn ends_with_unit(s: &[u8], u: &Unit) -> bool {
    let n = s.len();
    match u {
        Unit::Ms => n >= 2 && s[n - 2] == b'm' && s[n - 1] == b's',
        Unit::S => n >= 1 && s[n - 1] == b's',
        Unit::M => n >= 1 && s[n - 1] == b'm',
        Unit::H => n >= 1 && s[n - 1] == b'h',
        Unit::D => n >= 1 && s[n - 1] == b'd',
    }
}

/// `i * MILLISECONDS_PER_<unit>` (lines 180-186) in `Int`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires -0x8000_0000_0000_0001i128 <= i && i <= 0x8000_0000_0000_0001i128
    ensures -0x10_0000_0000_0000_0000_0000_0000i128 <= r
        && r <= 0x10_0000_0000_0000_0000_0000_0000i128
))]
pub fn mul_unit(i: i128, u: &Unit) -> i128 {
    match u {
        Unit::Ms => i,
        Unit::S => i * 1000,
        Unit::M => i * 60000,
        Unit::H => i * 3600000,
        Unit::D => i * 86400000,
    }
}

/// The bound at which `dur_nat` stops counting: `2^63 + 1`, above every magnitude
/// `Int64.ofInt?` accepts.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const DUR_SAT: u64 = 0x8000_0000_0000_0001;

/// One digit of `dur_nat`: `min(10 * acc + d, DUR_SAT)`. For `acc <= 922337203685477580`,
/// `10 * acc + d <= DUR_SAT` and `u64` does not overflow; above that bound `10 * acc + d`
/// exceeds `DUR_SAT`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires acc <= 0x8000_0000_0000_0001u64, d <= 9
    ensures r <= 0x8000_0000_0000_0001u64
))]
pub fn dur_step(acc: u64, d: u8) -> u64 {
    if acc > 922_337_203_685_477_580 {
        DUR_SAT
    } else {
        acc * 10 + d as u64
    }
}

/// `toNat?' (String.ofList digits)` for the digits `s[lo..hi]`, saturated at `DUR_SAT`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires lo <= hi, hi <= s.len()
    ensures r <= 0x8000_0000_0000_0001u64
))]
pub fn dur_nat(s: &[u8], lo: usize, hi: usize) -> u64 {
    let mut acc: u64 = 0;
    let mut i = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= i, i <= hi, hi <= s.len(), acc <= 0x8000_0000_0000_0001u64,
        decreases hi - i
    ))]
    while i < hi {
        if is_digit(s[i]) {
            acc = dur_step(acc, s[i] - b'0');
        }
        i += 1;
    }
    acc
}

/// The length of `((s[0..e].toList.reverse).takeWhile Char.isDigit)`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires e <= s.len()
    ensures r <= e
))]
pub fn trailing_digits(s: &[u8], e: usize) -> usize {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= e, e <= s.len(),
        decreases e - k
    ))]
    while k < e && is_digit(s[e - 1 - k]) {
        k += 1;
    }
    k
}

/// `durationUnits? n suffix` (line 197) with `n = ±m` (`Int.negOfNat m` if `neg`):
/// `Int64.ofInt? n`, then `n` times the unit. `m` is saturated at `DUR_SAT`, which
/// neither sign accepts.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires m <= 0x8000_0000_0000_0001u64
    ensures r matches Some(v) ==> -0x10_0000_0000_0000_0000_0000_0000i128 <= v
        && v <= 0x10_0000_0000_0000_0000_0000_0000i128
))]
pub fn duration_units(neg: bool, m: u64, u: &Unit) -> Option<i128> {
    if neg {
        if m <= 0x8000_0000_0000_0000 {
            Some(mul_unit(0 - (m as i128), u))
        } else {
            None
        }
    } else if m < 0x8000_0000_0000_0000 {
        Some(mul_unit(m as i128, u))
    } else {
        None
    }
}

/// `parseUnit? isNegative str suffix` (line 221): the units of the digits before the
/// suffix and the length of the string before those digits, `(0, s.len())` if `s` does not
/// end with the suffix.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(v) ==> -0x10_0000_0000_0000_0000_0000_0000i128 <= v.0
        && v.0 <= 0x10_0000_0000_0000_0000_0000_0000i128 && v.1 <= s.len()
))]
pub fn parse_unit(neg: bool, s: &[u8], u: Unit) -> Option<(i128, usize)> {
    if ends_with_unit(s, &u) {
        let e = s.len() - unit_len(&u);
        let k = trailing_digits(s, e);
        if k == 0 {
            None
        } else {
            match duration_units(neg, dur_nat(s, e - k, e), &u) {
                None => None,
                Some(units) => Some((units, e - k)),
            }
        }
    } else {
        Some((0, s.len()))
    }
}

/// `duration?` (line 191): `Int64.ofInt?`.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn duration_of(v: i128) -> Option<i64> {
    if -0x8000_0000_0000_0000i128 <= v && v <= 0x7FFF_FFFF_FFFF_FFFFi128 {
        Some(v as i64)
    } else {
        None
    }
}

/// `parseDuration? isNegative str` (line 238).
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn parse_duration(neg: bool, s: &[u8]) -> Option<i64> {
    if s.len() == 0 {
        return None;
    }
    match parse_unit(neg, s, Unit::Ms) {
        None => None,
        Some(ms) => match parse_unit(neg, &s[0..ms.1], Unit::S) {
            None => None,
            Some(sec) => match parse_unit(neg, &s[0..sec.1], Unit::M) {
                None => None,
                Some(min) => match parse_unit(neg, &s[0..min.1], Unit::H) {
                    None => None,
                    Some(h) => match parse_unit(neg, &s[0..h.1], Unit::D) {
                        None => None,
                        Some(d) => {
                            if d.1 == 0 {
                                duration_of(d.0 + h.0 + min.0 + sec.0 + ms.0)
                            } else {
                                None
                            }
                        }
                    },
                },
            },
        },
    }
}

/// `Duration.parse` (line 249), which `duration` abbreviates, of `b[o..q]`:
/// `isNegativeDuration` (line 216) takes a leading `-` off.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
pub fn duration_parse(b: &[u8], o: usize, q: usize) -> Option<i64> {
    let s = &b[o..q];
    if starts_with(s, b'-') {
        parse_duration(true, &s[1..s.len()])
    } else {
        parse_duration(false, s)
    }
}
