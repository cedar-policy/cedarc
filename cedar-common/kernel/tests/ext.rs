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

//! The parsers (`decimal`, `ip`) on the literals of the 52 cases and on edge cases.
//! The expected values are what Lean's `Decimal.decimal` and `IPAddr.ip` return on the
//! same strings (`#eval` with the Cedar package of `spec/`, Lean v4.36.0).

use cedar_common_kernel::ext::decimal;
use cedar_common_kernel::ext::ipaddr::*;
use cedar_common_kernel::ext::util::*;

fn s(x: &str) -> &[u8] {
    x.as_bytes()
}

#[test]
fn decimal_values() {
    let cases: &[(&str, Option<i64>)] = &[
        ("10000.00", Some(100000000)),
        ("0.0", Some(0)),
        ("1.5", Some(15000)),
        ("-1.25", Some(-12500)),
        ("100.0", Some(1000000)),
        ("1.0", Some(10000)),
        ("-0.5", Some(-5000)),
        ("-", None),
        ("-.5", None),
        (".5", None),
        ("1.", None),
        ("1.23456", None),
        ("1.2.3", None),
        ("+1.0", None),
        ("1_0.0", None),
        ("1.0_", None),
        ("922337203685477.5807", Some(9223372036854775807)),
        ("922337203685477.5808", None),
        ("-922337203685477.5808", Some(-9223372036854775807 - 1)),
        ("-922337203685477.5809", None),
        ("00012.3400", Some(123400)),
        ("-0.0", Some(0)),
        ("1e2.0", None),
        ("99999999999999999999999.0", None),
        ("é.1", None),
        ("1.é", None),
    ];
    for (x, v) in cases {
        assert_eq!(decimal::parse(s(x), 0, x.len()), *v, "decimal({x:?})");
    }
}

/// `(v6, addr, prefix)` of a parsed address.
fn view(n: Option<IpNet>) -> Option<(bool, u128, Option<u8>)> {
    match n {
        None => None,
        Some(IpNet::V4(c)) => Some((false, c.addr as u128, c.pre)),
        Some(IpNet::V6(c)) => Some((true, c.addr, c.pre)),
    }
}

#[test]
fn ip_values() {
    let v4 = |a: u128, p: Option<u8>| Some((false, a, p));
    let v6 = |a: u128, p: Option<u8>| Some((true, a, p));
    let cases: &[(&str, Option<(bool, u128, Option<u8>)>)] = &[
        ("10.0.0.0/8", v4(167772160, Some(8))),
        ("203.0.113.0/24", v4(3405803776, Some(24))),
        ("198.18.0.0/15", v4(3323068416, Some(15))),
        ("172.16.0.0/12", v4(0xAC10_0000, Some(12))),
        ("10.20.0.0/16", v4(0x0A14_0000, Some(16))),
        ("192.168.0.0/16", v4(0xC0A8_0000, Some(16))),
        ("192.168.1.1", v4(3232235777, None)),
        ("10.k.0.0/16", None),
        ("10.0.0.0/32", v4(167772160, None)),
        ("10.0.0.0/31", v4(167772160, Some(31))),
        ("10.0.0.0/0", v4(167772160, Some(0))),
        ("10.0.0.0/33", None),
        ("10.0.0.0/08", None),
        ("010.0.0.0", None),
        ("256.0.0.0", None),
        ("1.2.3", None),
        ("1.2.3.4.5", None),
        ("1.2.3.4/", None),
        ("1.2.3.4/1/2", None),
        ("::", v6(0, None)),
        ("::1", v6(1, None)),
        ("1::", v6(5192296858534827628530496329220096, None)),
        (
            "1:2:3:4:5:6:7:8",
            v6(5192455318486707404433266433261576, None),
        ),
        ("1:2:3:4:5:6:7:8:9", None),
        ("1:2:3:4::5:6:7:8", None),
        ("1::2::3", None),
        (":::1", None),
        ("1:::2", None),
        (
            "ffff::/128",
            v6(340277174624079928635746076935438991360, None),
        ),
        (
            "FFFF::/127",
            v6(340277174624079928635746076935438991360, Some(127)),
        ),
        ("::/0", v6(0, Some(0))),
        ("::/129", None),
        ("::/012", None),
        ("::ffff:1.2.3.4", None),
        ("12345::", None),
        ("g::", None),
        ("::1/", None),
        (
            "1:2:3:4:5:6:7::",
            v6(5192455318486707404433266433261568, None),
        ),
        ("", None),
        (":", None),
        ("::::", None),
        ("a:::b", None),
    ];
    for (x, v) in cases {
        assert_eq!(view(ip(s(x), 0, x.len())), *v, "ip({x:?})");
    }
}

#[test]
fn finds() {
    // The pieces between the separators `find` returns.
    let pieces = |x: &str| {
        let b = s(x);
        let mut out = Vec::new();
        let mut i = 0;
        loop {
            let j = find(b, i, b'.');
            out.push(String::from_utf8(b[i..j].to_vec()).unwrap());
            if j == b.len() {
                return out;
            }
            i = j + 1;
        }
    };
    assert_eq!(pieces("a.b..c."), ["a", "b", "", "c", ""]);
    assert_eq!(pieces(""), [""]);
    // `"ababacabac".splitOn "aba" = ["", "bac", "c"]` is Lean's own example of first
    // matches; for "::" the cases are a run of three, a trailing single and a lone `:`.
    assert_eq!(find_dcolon(s("a:::b"), 0), 1);
    assert_eq!(find_dcolon(s("a:::b"), 3), 5);
    assert_eq!(find_dcolon(s("::::"), 0), 0);
    assert_eq!(find_dcolon(s("::::"), 2), 2);
    assert_eq!(find_dcolon(s("a:b:"), 0), 4);
    assert_eq!(find_dcolon(s("é::ü"), 0), 2);
    assert_eq!(find_dcolon(s(""), 0), 0);
    assert_eq!(to_nat(s("123456789012345678901234567890")), Some(NAT_SAT));
    assert_eq!(to_int(s("-0")), Some((true, 0)));
    assert_eq!(to_int(s("--1")), None);
}
