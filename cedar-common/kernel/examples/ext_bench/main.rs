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

//! Per-string cost of the verified extension parsers of this crate (`decimal::parse`,
//! `ipaddr::ip`, `datetime::parse`, `datetime::duration_parse`).
//!
//!     cargo build --release --example ext_bench
//!     taskset -c 31 target/release/examples/ext_bench [rounds] [ms per round] [filter]
//!
//! The release profile of this crate is the one of the shipped crates (fat LTO, one codegen
//! unit). Each row is a set of typical strings kept in one buffer and
//! parsed through `(b, o, q)` as the loaders call the parsers. The time is the minimum over
//! the rounds of the mean time per string, in ns. With `EXT_BENCH_PASSES=<k>` each timing runs
//! `k` passes over the set and returns; this is the input of the callgrind runs
//! (`valgrind --tool=callgrind target/release/examples/ext_bench 1 0 "dur 1"`).

use cedar_common_kernel::ext::ipaddr::IpNet;
use cedar_common_kernel::ext::{datetime, decimal, ipaddr};
use std::hint::black_box;
use std::time::{Duration, Instant};

type Ip = (bool, u8, u64, u64);

/// The `IpNet` as `(is_v6, prefix, hi, lo)`.
fn ip_tuple(n: Option<IpNet>) -> Option<Ip> {
    match n? {
        IpNet::V4(c) => Some((false, c.pre.unwrap_or(32), 0, c.addr as u64)),
        IpNet::V6(c) => Some((
            true,
            c.pre.unwrap_or(128),
            (c.addr >> 64) as u64,
            c.addr as u64,
        )),
    }
}

struct Set {
    name: &'static str,
    buf: Vec<u8>,
    spans: Vec<(usize, usize)>,
}

fn set(name: &'static str, xs: &[&str]) -> Set {
    let mut buf = vec![b'{'; 7];
    let mut spans = vec![];
    for x in xs {
        let o = buf.len();
        buf.extend_from_slice(x.as_bytes());
        spans.push((o, buf.len()));
        buf.extend_from_slice(b"\",\"");
    }
    Set { name, buf, spans }
}

fn sets() -> Vec<Set> {
    vec![
        set(
            "decimal",
            &[
                "123.45",
                "0.5",
                "-12.0",
                "1999.9999",
                "100.0",
                "7.25",
                "-0.01",
                "42.1",
            ],
        ),
        set(
            "ip v4",
            &[
                "192.168.1.1",
                "10.0.0.1",
                "8.8.8.8",
                "172.16.254.3",
                "127.0.0.1",
                "203.0.113.77",
            ],
        ),
        set(
            "ip v4/net",
            &[
                "10.0.0.0/8",
                "192.168.0.0/16",
                "172.16.0.0/12",
                "203.0.113.0/24",
                "10.1.2.3/32",
            ],
        ),
        set(
            "ip v6",
            &[
                "::1",
                "2001:db8::1",
                "fe80::1",
                "2001:db8:85a3::8a2e:370:7334",
                "::",
            ],
        ),
        set(
            "ip v6/net",
            &[
                "2001:db8::/32",
                "fe80::/10",
                "2001:db8:85a3:0:0:8a2e:370:7334/64",
                "::1/128",
            ],
        ),
        set(
            "dt date",
            &[
                "2024-03-01",
                "1999-12-31",
                "2000-02-29",
                "2023-07-04",
                "2038-01-19",
            ],
        ),
        set(
            "dt utc",
            &[
                "2024-03-01T13:00:00Z",
                "1999-12-31T23:59:59Z",
                "2023-07-04T08:30:15Z",
                "2020-02-29T00:00:00Z",
            ],
        ),
        set(
            "dt utc.ms",
            &[
                "2024-03-01T13:00:00.123Z",
                "1999-12-31T23:59:59.999Z",
                "2023-07-04T08:30:15.007Z",
            ],
        ),
        set(
            "dt off",
            &[
                "2024-03-01T13:00:00+0100",
                "1999-12-31T23:59:59-0530",
                "2023-07-04T08:30:15+0000",
            ],
        ),
        set(
            "dt off.ms",
            &[
                "2024-03-01T13:00:00.123+0100",
                "1999-12-31T23:59:59.999-0530",
                "2023-07-04T08:30:15.007+0000",
            ],
        ),
        set(
            "dur 1 unit",
            &["752s", "232m", "393d", "1h", "24h", "8h", "30d", "3650d"],
        ),
        set("dur neg", &["-24h", "-1ms", "-5m", "-90s"]),
        set("dur 2 units", &["1h30m", "2d12h", "5m30s", "1s500ms"]),
        set(
            "dur 5 units",
            &["1d2h3m4s5ms", "10d23h59m59s999ms", "7d1h1m1s1ms"],
        ),
        set(
            "dur big",
            &[
                "9223372036854775807ms",
                "-9223372036854775808ms",
                "106751991167d",
            ],
        ),
    ]
}

fn time<F: FnMut(usize) -> u64>(rounds: usize, ms: u64, n: usize, mut f: F) -> f64 {
    if let Some(k) = std::env::var("EXT_BENCH_PASSES")
        .ok()
        .and_then(|k| k.parse::<usize>().ok())
    {
        let mut acc = 0u64;
        for _ in 0..k {
            for i in 0..n {
                acc = acc.wrapping_add(f(i));
            }
        }
        black_box(acc);
        return f64::NAN;
    }
    let mut best = f64::MAX;
    let mut acc = 0u64;
    for _ in 0..rounds {
        let end = Instant::now() + Duration::from_millis(ms);
        let t0 = Instant::now();
        let mut count = 0usize;
        while Instant::now() < end {
            for _ in 0..64 {
                for i in 0..n {
                    acc = acc.wrapping_add(f(i));
                }
            }
            count += 64 * n;
        }
        best = best.min(t0.elapsed().as_nanos() as f64 / count as f64);
    }
    black_box(acc);
    best
}

/// The result of an `ip` parse folded into one word with a few arithmetic operations, so
/// that the timing is the parser's and not a hasher's.
fn ip_fold(x: Option<Ip>) -> u64 {
    match x {
        Some((v6, pre, hi, lo)) => {
            hi.rotate_left(17) ^ lo ^ ((pre as u64) << 1 | v6 as u64) ^ 0x5555_5555_5555_5555
        }
        None => 0,
    }
}

fn small<T: Copy + Into<i128>>(x: Option<T>) -> u64 {
    match x {
        Some(v) => (v.into() as u64) ^ 0x5555_5555_5555_5555,
        None => 0,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rounds: usize = args.first().and_then(|s| s.parse().ok()).unwrap_or(15);
    let ms: u64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(30);
    let filter = args.get(2).cloned().unwrap_or_default();
    println!("{:12} {:>8}   ns per string", "", "time");
    for s in sets() {
        if !s.name.contains(&filter) {
            continue;
        }
        let n = s.spans.len();
        let b = &s.buf[..];
        let sp = &s.spans;
        // The cost of one call, with the arguments hidden from the optimizer.
        let w = match &s.name[..2] {
            "de" => time(rounds, ms, n, |i| {
                let (o, q) = sp[i];
                small(decimal::parse(black_box(b), o, q))
            }),
            "ip" => time(rounds, ms, n, |i| {
                let (o, q) = sp[i];
                ip_fold(ip_tuple(ipaddr::ip(black_box(b), o, q)))
            }),
            "dt" => time(rounds, ms, n, |i| {
                let (o, q) = sp[i];
                small(datetime::parse(black_box(b), o, q))
            }),
            _ => time(rounds, ms, n, |i| {
                let (o, q) = sp[i];
                small(datetime::duration_parse(black_box(b), o, q))
            }),
        };
        println!("{:12} {:>8.1}", s.name, w);
    }
}
