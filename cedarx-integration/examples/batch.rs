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

//! Batched authorization: cedarx against cedar-policy when the policies and the
//! entities are loaded once and then N requests are authorized, N = 10, 100, 1000.
//!
//!     cargo run --release --example batch [-- <seconds per measurement>]
//!
//! Both sides load by their fastest path:
//!
//! - cedar-policy: the entities with `Entities::decode_unchecked` (protobuf,
//!   ancestors taken as given; the checked `decode` and the JSON parse are
//!   slower), and the policies by the faster of `UncheckedPolicySet::from_str` and the
//!   protobuf `UncheckedPolicySet::decode`, chosen per case by measuring both.
//! - cedarx: the compiled policy set (`UncheckedPolicySet::from_bytes_with`, which adds the load-time
//!   rewrites of the program to `from_bytes`; they pay off over a batch) and the entities
//!   with `UncheckedStore::from_protobuf`.
//!
//! A batch is the first N requests of the case, cycling when the case has
//! fewer. Each request is built from its four parts, as the caller would:
//! `cedar_policy::Request::new` (no schema) against `UncheckedSession::is_authorized`,
//! which packs the request into a reused buffer and runs the full program.
//! Both compute the whole response. The batch is timed from the first request
//! built to the last response, without the load. The decisions of the two are
//! checked against each other before timing.
//!
//! `BENCH_JSON=<file>` writes one JSON object per case (`scripts/bench_batch.py`
//! runs this and renders the table). `BENCH_CASES=a,b` runs only those cases.
//! The cases are those of `bench.rs`.

use cedarx_integration::{compile_bytes, fixture};

use std::hint::black_box;
use std::io::Write;
use std::str::FromStr;
use std::time::{Duration, Instant};

use cedar_policy::proto::traits::Protobuf;
use cedarx::{Decision, UncheckedPolicySet, UncheckedSession, UncheckedStore, cedar, kind};

const SIZES: [usize; 3] = [10, 100, 1000];

/// Mean and minimum ns per call of `f`, over about `budget` and at least 3
/// calls, after one warm-up call.
fn batch_time(budget: Duration, mut f: impl FnMut()) -> (f64, f64) {
    f();
    let start = Instant::now();
    let (mut sum, mut min, mut k) = (0.0, f64::MAX, 0u32);
    while k < 3 || (start.elapsed() < budget && k < 100_000) {
        let t = Instant::now();
        f();
        let e = t.elapsed().as_nanos() as f64;
        sum += e;
        min = min.min(e);
        k += 1;
    }
    (sum / k as f64, min)
}

fn main() {
    let secs: f64 = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(0.3);
    let budget = Duration::from_secs_f64(secs);

    let mut cases = Vec::new();
    let mut skipped: Vec<(String, String)> = Vec::new();
    for r in fixture::bench_cases(1000) {
        match r {
            Ok(f) if f.requests.is_empty() => {
                skipped.push((f.name, "no request conforms to the schema".into()))
            }
            Ok(f) => cases.push(f),
            Err(e) => skipped.push(e),
        }
    }
    if let Ok(only) = std::env::var("BENCH_CASES") {
        let only: Vec<&str> = only.split(',').collect();
        cases.retain(|c| only.contains(&c.name.as_str()));
    }
    let mut json = std::env::var_os("BENCH_JSON").map(|p| std::fs::File::create(p).unwrap());

    println!(
        "{:<36} {:>5} {:>6} {:>10} {:>10} | {:>12} {:>12} {:>12} (us per batch, cedar / cedarx)",
        "case", "pols", "ents", "load cedar", "load vm", "10", "100", "1000"
    );
    for c in &cases {
        let bytes = match compile_bytes::<kind::FullProgram>(&c.schema, &c.policies) {
            Ok(b) => b,
            Err(e) => {
                let first = e.to_string().lines().next().unwrap_or("").to_string();
                skipped.push((c.name.clone(), first));
                continue;
            }
        };

        // The inputs, in the form each side loads from.
        let ptext = c.policies.to_string();
        let pproto = <cedar_policy::PolicySet as Protobuf>::encode(&c.policies).unwrap();
        let eproto = c.entities.encode().unwrap();
        let parts: Vec<_> = c
            .requests
            .iter()
            .map(|r| {
                (
                    r.principal().unwrap().clone(),
                    r.action().unwrap().clone(),
                    r.resource().unwrap().clone(),
                    r.context().unwrap().clone(),
                )
            })
            .collect();
        let vreqs: Vec<cedarx::Request> = c
            .requests
            .iter()
            .map(|r| cedar::request(r).unwrap())
            .collect();

        // Loading, once per batch.
        let (c_pol_text, _) = batch_time(budget, || {
            black_box(cedar_policy::PolicySet::from_str(black_box(&ptext)).unwrap());
        });
        let (c_pol_proto, _) = batch_time(budget, || {
            black_box(
                <cedar_policy::PolicySet as Protobuf>::decode(black_box(&pproto[..])).unwrap(),
            );
        });
        let (c_ents, _) = batch_time(budget, || {
            black_box(
                <cedar_policy::Entities as Protobuf>::decode_unchecked(black_box(&eproto[..]))
                    .unwrap(),
            );
        });
        let (v_art, _) = batch_time(budget, || {
            black_box(
                UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
                    black_box(&bytes),
                    &cedarx::LoadOptions { optimize: true },
                )
                .unwrap(),
            );
        });
        let (v_ents, _) = batch_time(budget, || {
            black_box(UncheckedStore::from_protobuf(black_box(&eproto)).unwrap());
        });
        let c_pol_from_proto = c_pol_proto < c_pol_text;
        let c_pol = c_pol_text.min(c_pol_proto);
        let c_load = c_pol + c_ents;
        let v_load = v_art + v_ents;

        // The loaded values the batches run on.
        let cpols = if c_pol_from_proto {
            <cedar_policy::PolicySet as Protobuf>::decode(&pproto[..]).unwrap()
        } else {
            cedar_policy::PolicySet::from_str(&ptext).unwrap()
        };
        let cents = <cedar_policy::Entities as Protobuf>::decode_unchecked(&eproto[..]).unwrap();
        let vset: UncheckedPolicySet =
            UncheckedPolicySet::from_bytes_with(&bytes, &cedarx::LoadOptions { optimize: true })
                .unwrap();
        let vstore = UncheckedStore::from_protobuf(&eproto).unwrap();
        let authorizer = cedar_policy::Authorizer::new();
        let mut session = UncheckedSession::new(&vset, &vstore);

        // Agreement, before timing.
        let n = parts.len();
        for i in 0..n {
            let (p, a, r, x) = &parts[i];
            let q = cedar_policy::Request::new(p.clone(), a.clone(), r.clone(), x.clone(), None)
                .unwrap();
            let exp = authorizer.is_authorized(&q, &cpols, &cents).decision();
            let got = session.is_authorized(&vreqs[i]).unwrap().decision;
            assert_eq!(
                got == Decision::Allow,
                exp == cedar_policy::Decision::Allow,
                "{}: request {i}",
                c.name
            );
        }

        let mut cells = Vec::new();
        for &size in &SIZES {
            let (c_mean, c_min) = batch_time(budget, || {
                for i in 0..size {
                    let (p, a, r, x) = &parts[i % n];
                    let q = cedar_policy::Request::new(
                        p.clone(),
                        a.clone(),
                        r.clone(),
                        x.clone(),
                        None,
                    )
                    .unwrap();
                    black_box(authorizer.is_authorized(&q, &cpols, &cents));
                }
            });
            let (v_mean, v_min) = batch_time(budget, || {
                for i in 0..size {
                    black_box(session.is_authorized(black_box(&vreqs[i % n])).unwrap());
                }
            });
            cells.push((size, c_mean, c_min, v_mean, v_min));
        }

        println!(
            "{:<36} {:>5} {:>6} {:>10.1} {:>10.1} | {}",
            c.name,
            vset.policies().len(),
            c.entities.iter().count(),
            c_load / 1e3,
            v_load / 1e3,
            cells
                .iter()
                .map(|&(_, cm, _, vm, _)| format!("{:>6.0}/{:<6.0}", cm / 1e3, vm / 1e3))
                .collect::<Vec<_>>()
                .join(" ")
        );
        if let Some(j) = json.as_mut() {
            let batches = cells
                .iter()
                .map(|&(s, cm, cmin, vm, vmin)| {
                    format!(
                        "{{\"n\":{s},\"cedar\":{cm:.1},\"cedar_min\":{cmin:.1},\"vm\":{vm:.1},\"vm_min\":{vmin:.1}}}"
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            writeln!(
                j,
                "{{\"case\":{:?},\"policies\":{},\"entities\":{},\"requests\":{},\"c_pol_text\":{:.1},\"c_pol_proto\":{:.1},\"c_ents\":{:.1},\"v_art\":{:.1},\"v_ents\":{:.1},\"c_load\":{:.1},\"v_load\":{:.1},\"c_pol_from_proto\":{},\"batches\":[{}]}}",
                c.name,
                vset.policies().len(),
                c.entities.iter().count(),
                n,
                c_pol_text,
                c_pol_proto,
                c_ents,
                v_art,
                v_ents,
                c_load,
                v_load,
                c_pol_from_proto,
                batches
            )
            .unwrap();
        }
    }
    println!("us per batch, load excluded; cedar / cedarx");
    for (n, why) in &skipped {
        println!("skipped {n}: {why}");
    }
}
