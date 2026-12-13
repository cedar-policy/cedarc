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

//! The parsers (`datetime`, `duration`) on the literals of the 52 cases and on edge
//! cases. The expected values are what Lean's `Datetime.parse` and `Duration.parse`
//! return on the same strings (`#eval` with the Cedar package of `spec/`, Lean v4.36.0).

use cedar_common_kernel::ext::datetime::*;

fn s(x: &str) -> &[u8] {
    x.as_bytes()
}

#[test]
fn datetime_values() {
    let cases: &[(&str, Option<i64>)] = &[
        ("2024-01-01", Some(1704067200000)),
        ("2025-01-01T00:00:00Z", Some(1735689600000)),
        ("2025-02-02T19:00:00-0500", Some(1738540800000)),
        ("0000-01-01", Some(-62167219200000)),
        ("1960-01-01", Some(-315619200000)),
        ("1970-01-01", Some(0)),
        ("2023-06-15T12:00:00Z", Some(1686830400000)),
        ("2024-01-01T00:00:00.001Z", Some(1704067200001)),
        ("2024-01-01T10:45:00Z", Some(1704105900000)),
        ("2024-01-01T23:59:59.999Z", Some(1704153599999)),
        ("2024-03-01T13:00:00+0100", Some(1709294400000)),
        ("9999-12-31", Some(253402214400000)),
        ("2024-02-29", Some(1709164800000)),
        ("2023-02-29", None),
        ("1900-02-29", None),
        ("2000-02-29", Some(951782400000)),
        ("2024-13-01", None),
        ("2024-00-10", None),
        ("2024-01-00", None),
        ("2024-01-32", None),
        ("2024-04-31", None),
        ("2024-01-01T24:00:00Z", None),
        ("2024-01-01T23:60:00Z", None),
        ("2016-12-31T23:59:60Z", None),
        ("2024-01-01T00:00:00+2400", None),
        ("2024-01-01T00:00:00+2359", Some(1703980860000)),
        ("2024-01-01T00:00:00-2359", Some(1704153540000)),
        ("2024-01-01T00:00:00+0160", None),
        ("2024-01-01T00:00:00+01:00", None),
        ("2024-01-01T00:00:00+100", None),
        ("2024-01-01T00:00:00+01000", None),
        ("2024-01-01T00:00:00.123+0130", Some(1704061800123)),
        ("2024-01-01T00:00:00.12Z", None),
        ("2024-01-01T00:00:00.1234Z", None),
        ("2024-01-01T00:00:00", None),
        ("2024-1-01", None),
        ("12024-01-01", None),
        ("+2024-01-01", None),
        ("-2024-01-01", None),
        ("1969-12-31T23:59:59.999Z", Some(-1)),
        ("0000-01-01T00:00:00+2359", Some(-62167305540000)),
        ("0000-03-01", Some(-62162035200000)),
        ("0001-01-01", Some(-62135596800000)),
        ("2024-01-01Z", None),
        ("2024-01-01T00:00:00z", None),
        ("", None),
        ("2024-01-01T00:00:00Z ", None),
        (" 2024-01-01", None),
        ("2024-01-01T00:00:00.001+0000", Some(1704067200001)),
        ("2024-01-01T00:00:00-0000", Some(1704067200000)),
        ("é024-01-01", None),
        ("2024-01-01T00:00:0é", None),
        ("2024-01-01t00:00:00Z", None),
        ("2024-01-01T00:00:00+01_0", None),
        ("1970-01-01T00:00:00+0001", Some(-60000)),
        ("２０２４-01-01", None),
        ("9999-12-31T23:59:59.999-2359", Some(253402387139999)),
        ("2024-01-01T00:00:00.999-0001", Some(1704067260999)),
        ("2024-01-01T12:00:00+1200", Some(1704067200000)),
        ("2024-02-30", None),
        ("2100-02-29", None),
        ("2400-02-29", Some(13574563200000)),
        ("2024-06-31", None),
        ("2024-12-31T23:59:59Z", Some(1735689599000)),
        ("2024-01-01T00:00:00Z00", None),
        ("2024-01-01T00:00:00.000Z", Some(1704067200000)),
        ("2024-01-01TT00:00:00Z", None),
        ("2024-01-01T00:00:00+01001", None),
        ("2024-01-01T0:00:00Z", None),
    ];
    for (x, v) in cases {
        assert_eq!(parse(s(x), 0, x.len()), *v, "datetime({x:?})");
    }
}

#[test]
fn duration_values() {
    let cases: &[(&str, Option<i64>)] = &[
        ("18h", Some(64800000)),
        ("1h", Some(3600000)),
        ("20h", Some(72000000)),
        ("-24h", Some(-86400000)),
        ("24h", Some(86400000)),
        ("3650d", Some(315360000000)),
        ("6h", Some(21600000)),
        ("7h", Some(25200000)),
        ("8h", Some(28800000)),
        ("-1ms", Some(-1)),
        ("30d", Some(2592000000)),
        ("9223372036854775807ms", Some(9223372036854775807)),
        ("-9223372036854775808ms", Some(-9223372036854775807 - 1)),
        ("9223372036854775808ms", None),
        ("-9223372036854775809ms", None),
        ("106751991167d", Some(9223372036828800000)),
        ("106752d", Some(9223372800000)),
        ("-106751991167d", Some(-9223372036828800000)),
        ("-106751991168d", None),
        ("1d2h3m4s5ms", Some(93784005)),
        ("1d2h3m4s5ms6", None),
        ("", None),
        ("-", None),
        ("1", None),
        ("ms", None),
        ("1ms2s", None),
        ("1h1h", None),
        ("0d", Some(0)),
        ("-0ms", Some(0)),
        ("1s", Some(1000)),
        ("1m", Some(60000)),
        ("2h30m", Some(9000000)),
        ("1d-2h", None),
        ("--1h", None),
        ("1 h", None),
        ("1H", None),
        ("00001h", Some(3600000)),
        ("99999999999999999999999ms", None),
        ("1_0h", None),
        ("1.5h", None),
        ("-1d1ms", Some(-86400001)),
        ("é1h", None),
        ("1hé", None),
        ("1m1ms", Some(60001)),
        ("5ms", Some(5)),
        ("1d 2h", None),
        ("106751991167d47h", None),
        ("2562047788015215h", None),
        ("2562047788015216h", None),
        ("153722867280912930m", None),
        ("9223372036854775s", Some(9223372036854775000)),
        ("9223372036854776s", None),
        ("-9223372036854775s1ms", Some(-9223372036854775001)),
        ("1d1d", None),
        ("1ms1ms", None),
        ("s", None),
        ("-ms", None),
        ("1sm", None),
        ("100000000000000000000d", None),
        ("-99999999999999999999999999d", None),
    ];
    for (x, v) in cases {
        assert_eq!(duration_parse(s(x), 0, x.len()), *v, "duration({x:?})");
    }
}
