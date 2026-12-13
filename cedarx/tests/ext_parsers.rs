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

//! The main-crate code around the extension-value parsers of `cedar-common-kernel`, which the
//! parsers' theorems do not cover (the parsers themselves are proved equal to Cedar's,
//! `cedar-common/verif/CommonProofs`): both loaders (`UncheckedStore::from_json`, `from_protobuf`)
//! must accept and reject the same strings as the parser and build the store `UncheckedStore::new`
//! builds from its value; `IpNet::parse` and `offset` are compared with cedar-policy.
//!
//! The protobuf is written by hand, since cedar-policy does not encode a string its own parser
//! rejects.

use cedar_common_kernel::ext::{datetime, decimal};
use cedar_policy::{
    Context, Entities, EntityUid, EvalResult, Expression, Request, eval_expression,
};
use cedarx::{Entity, EntityTypeName, IpNet, UncheckedStore, Value};

const DECIMALS: &[&str] = &[
    "0.0",
    "1.5",
    "-1.2501",
    "1.2345",
    "-0.0001",
    "0.0000",
    "00.5",
    "922337203685477.5807",
    "-922337203685477.5808",
    "922337203685477.5808",
    "-922337203685477.5809",
    "99999999999999999999.0",
    "1",
    "1.",
    ".1",
    "-.1",
    "-",
    "-.",
    ".",
    "1.12345",
    "+1.0",
    "--1.0",
    "1.0 ",
    " 1.0",
    "1.0.0",
    "1,5",
    "1.5e2",
    "",
];

const DATETIMES: &[&str] = &[
    "1970-01-01",
    "1969-12-31T23:59:59.999Z",
    "2024-02-29",
    "2023-02-29",
    "2100-02-29",
    "2000-02-29T12:00:00Z",
    "2024-03-01T13:00:00Z",
    "2024-03-01T13:00:00.000Z",
    "2024-03-01T13:00:00.123Z",
    "2024-03-01T13:00:00+0100",
    "2024-03-01T13:00:00-0100",
    "2024-03-01T13:00:00.5+0100",
    "2024-03-01T13:00:00.500+0530",
    "2024-03-01T13:00:00.999-2359",
    "2024-03-01T13:00:00+2400",
    "2024-03-01T13:00:00+0060",
    "2024-03-01T13:00:00+01",
    "2024-03-01T13:00:00+01:00",
    "9999-12-31T23:59:59.999Z",
    "0000-01-01",
    "0000-01-01T00:00:00+0100",
    "0001-01-01T00:00:00Z",
    "2024-01-01T24:00:00Z",
    "2024-01-01T23:60:00Z",
    "2024-01-01T23:59:60Z",
    "2024-01-01T10:45:00",
    "2024-01-01T10:45:00.12Z",
    "2024-01-01T10:45:00.1234Z",
    "2024-01-01T10:45:00.123",
    "2024-01-01T10:45Z",
    "2024-01-01t10:45:00Z",
    "2024-01-01T10:45:00z",
    "2024-1-01",
    "2024-01-1",
    "24-01-01",
    "+2024-01-01",
    "2024-01-01Z",
    "2024-00-10",
    "2024-13-10",
    "2024-01-00",
    "2024-04-31",
    "2024/01/01",
    "1600-02-29T00:00:00.000-0000",
    " 2024-01-01",
    "2024-01-01 ",
    "",
];

const DURATIONS: &[&str] = &[
    "0ms",
    "1ms",
    "-1ms",
    "1s",
    "1m",
    "1h",
    "1d",
    "30d",
    "-30d",
    "1d2h3m4s5ms",
    "-1d2h3m4s5ms",
    "61s",
    "1m1ms",
    "1ms1m",
    "1h1m",
    "1m1h",
    "1s1s",
    "9223372036854775807ms",
    "-9223372036854775808ms",
    "9223372036854775808ms",
    "-9223372036854775809ms",
    "106751991167d",
    "106751991168d",
    "106751991167d4h0m54s775ms",
    "106751991167d4h0m54s776ms",
    "00ms",
    "",
    "-",
    "--1s",
    "+1s",
    "5",
    "ms",
    "d",
    "1x",
    "1h-1m",
    "1s 1ms",
    "1 s",
    "1.5s",
    "18446744073709551616ms",
];

const IPS: &[&str] = &[
    "0.0.0.0",
    "10.0.0.1",
    "192.168.1.21/24",
    "255.255.255.255/32",
    "1.2.3.4/0",
    "1.2.3.4/33",
    "1.2.3.4/032",
    "1.2.3.4/00",
    "1.2.3.4/",
    "1.2.3.4/-1",
    "1.2.3.4/+1",
    "1.2.3.4/ 1",
    "1.2.3.4/1/2",
    "1.2.3",
    "1.2.3.4.5",
    "1.2.3.256",
    "01.2.3.4",
    "1.2.3.04",
    " 1.2.3.4",
    "1.2.3.4 ",
    "::",
    "::1",
    "::1/128",
    "::1/129",
    "::1/0",
    "2001:db8::/32",
    "2001:db8:0:0:0:0:0:1",
    "2001:db8::1/064",
    "2001:0db8:85a3:0000:0000:8a2e:0370:7334",
    "FFFF:ffff:FFFF:ffff:FFFF:ffff:FFFF:ffff/128",
    "1:2:3:4:5:6:7:8",
    "1:2:3:4:5:6:7:8:9",
    "1::2::3",
    ":::",
    "1:2:3:4:5:6:7::",
    "::1:2:3:4:5:6:7",
    "12345::",
    "g::1",
    "::ffff:1.2.3.4",
    "::ffff:1.2.3.4/96",
    "1:2:3:4:5:6:1.2.3.4",
    "[::1]",
    "fe80::1%eth0",
    "0:0:0:0:0:0:0:0/0",
    "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff/128 ",
    "0000:0000:0000:0000:0000:0000:0000:0000/128",
    "0000:0000:0000:0000:0000:0000:0000:0000/1280",
    "",
    "/",
    "/24",
];

/// The cedar-policy evaluation of `src`, if it parses and evaluates.
fn eval(src: &str) -> Option<EvalResult> {
    let e: Expression = src.parse().ok()?;
    let u: EntityUid = r#"A::"a""#.parse().unwrap();
    let req = Request::new(u.clone(), u.clone(), u, Context::empty(), None).unwrap();
    eval_expression(&req, &Entities::empty(), &e).ok()
}

fn long(src: &str) -> Option<i64> {
    match eval(src)? {
        EvalResult::Long(i) => Some(i),
        _ => None,
    }
}

fn truth(src: &str) -> bool {
    matches!(eval(src), Some(EvalResult::Bool(true)))
}

fn q(s: &str) -> String {
    serde_json::to_string(s).unwrap()
}

fn ip_text(n: &IpNet) -> String {
    if n.is_v6() {
        format!("{}/{}", std::net::Ipv6Addr::from(n.addr()), n.prefix())
    } else {
        format!(
            "{}/{}",
            std::net::Ipv4Addr::from(n.addr() as u32),
            n.prefix()
        )
    }
}

fn parse_decimal(s: &str) -> Option<i64> {
    decimal::parse(s.as_bytes(), 0, s.len())
}
fn parse_datetime(s: &str) -> Option<i64> {
    datetime::parse(s.as_bytes(), 0, s.len())
}
fn parse_duration(s: &str) -> Option<i64> {
    datetime::duration_parse(s.as_bytes(), 0, s.len())
}

#[test]
fn ip_agrees_with_cedar() {
    for s in IPS {
        let c = eval(&format!("ip({})", q(s))).is_some();
        let v = IpNet::parse(s);
        assert_eq!(v.is_some(), c, "ip {s:?}");
        if let Some(n) = v {
            let t = ip_text(&n);
            assert!(
                truth(&format!("ip({}) == ip({})", q(s), q(&t))),
                "ip {s:?} as {t}"
            );
            assert_eq!(
                n.is_v6(),
                truth(&format!("ip({}).isIpv6()", q(s))),
                "ip {s:?}"
            );
        }
    }
}

/// The value a string of the kind `f` parses to, with the shared parsers.
fn expected(f: &str, s: &str) -> Option<Value> {
    match f {
        "decimal" => parse_decimal(s).map(Value::Decimal),
        "ip" => IpNet::parse(s).map(Value::Ip),
        "datetime" => parse_datetime(s).map(Value::Datetime),
        "duration" => parse_duration(s).map(Value::Duration),
        _ => unreachable!(),
    }
}

fn var(mut n: usize, out: &mut Vec<u8>) {
    while n >= 0x80 {
        out.push((n & 0x7f) as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// The field `no` of a protobuf message with the length-delimited payload `body`.
fn field(no: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![no << 3 | 2];
    var(body.len(), &mut out);
    out.extend_from_slice(body);
    out
}

/// The `Entities` message of one entity `A::"a"` with the attribute `x`, which is the call `f(s)`.
fn protobuf(f: &str, s: &str) -> Vec<u8> {
    let cat = |v: &[&[u8]]| v.concat();
    let name = |id: &str| field(1, id.as_bytes());
    let uid = field(1, &cat(&[&field(1, &name("A")), &field(2, b"a")]));
    let lit = field(1, &field(3, s.as_bytes()));
    let call = field(9, &cat(&[&field(1, &name(f)), &field(2, &lit)]));
    let attr = field(2, &cat(&[&field(1, b"x"), &field(2, &call)]));
    field(1, &cat(&[&uid, &attr]))
}

fn json(f: &str, s: &str) -> String {
    format!(
        r#"[{{"uid": {{"type": "A", "id": "a"}}, "attrs": {{"x": {{"__extn": {{"fn": {}, "arg": {}}}}}}}, "parents": []}}]"#,
        q(f),
        q(s)
    )
}

#[test]
fn loaders_agree_with_the_parsers() {
    let kinds: [(&str, &[&str]); 4] = [
        ("decimal", DECIMALS),
        ("ip", IPS),
        ("datetime", DATETIMES),
        ("duration", DURATIONS),
    ];
    let (mut accepted, mut rejected) = (0, 0);
    for (f, strings) in kinds {
        for s in strings {
            let from_json = UncheckedStore::from_json(&json(f, s));
            let from_pb = UncheckedStore::from_protobuf(&protobuf(f, s));
            match expected(f, s) {
                Some(v) => {
                    let uid = cedarx::EntityUid::new(
                        EntityTypeName::from_components(Vec::<&str>::new(), "A"),
                        "a",
                    );
                    let want = UncheckedStore::new(vec![Entity::new(uid).attr("x", v)]).unwrap();
                    let j = from_json.unwrap_or_else(|e| panic!("json {f} {s:?}: {e}"));
                    let p = from_pb.unwrap_or_else(|e| panic!("protobuf {f} {s:?}: {e}"));
                    assert!(j.canonical() == want.canonical(), "json {f} {s:?}");
                    assert!(p.canonical() == want.canonical(), "protobuf {f} {s:?}");
                    accepted += 1;
                }
                None => {
                    assert!(from_json.is_err(), "json accepts {f} {s:?}");
                    assert!(from_pb.is_err(), "protobuf accepts {f} {s:?}");
                    rejected += 1;
                }
            }
        }
    }
    assert!(
        accepted > 40 && rejected > 80,
        "{accepted} accepted, {rejected} rejected"
    );
}

/// `offset` on the values the parsers return, overflow included.
#[test]
fn offset_agrees_with_cedar() {
    let ts = [
        "1970-01-01",
        "2024-03-01T13:00:00+0100",
        "9999-12-31T23:59:59.999Z",
    ];
    let ds = [
        "0ms",
        "-1d",
        "1d2h3m4s5ms",
        "106751991167d",
        "-106751991167d",
    ];
    for t in ts {
        for d in ds {
            let c = long(&format!(
                "datetime({}).offset(duration({})).durationSince(datetime(\"1970-01-01\")).toMilliseconds()",
                q(t),
                q(d)
            ));
            let v = parse_datetime(t)
                .zip(parse_duration(d))
                .and_then(|(t, d)| t.checked_add(d));
            assert_eq!(v, c, "{t} + {d}");
        }
    }
}
