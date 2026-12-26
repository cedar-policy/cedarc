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

//! The load of a compiled policy set, with and without the load-time rewrites, split into its
//! parts.
//!
//!     cargo run --release --example loadsplit [-- <case>[,<case>...]|all [rounds [full|decision]]]
//!
//! The third argument is the kind of the compiled policy set (`cedarc --full`, the default, or
//! `cedarc --decision`).
//!
//! For each case of `bench.rs` (`fixture::bench_cases`, with the cedar-benchmarking tasks if
//! present), prints the number of instructions and of superinstructions, and in µs the
//! median over single calls (at least `rounds`, default 200, and 50 ms) of:
//!
//! - `load`: `UncheckedPolicySet::from_bytes` (decode and verify);
//! - `optims`: `UncheckedPolicySet::from_bytes_with` (decode, verify and `fuse_program`);
//! - `decode`: `decode_policy_set` less `verify` (reading the compiled policy set into
//!   instructions);
//! - `verify`: `prog::verify` on the decoded instructions and literals;
//! - `fuse`: `prog::fuse_program` on the verified program;
//! - `+drop` and `optims+drop`: `from_bytes` and `from_bytes_with` and dropping the
//!   result, as `bench.rs` and `batch.rs` time the load.
//!
//! `verify` and `fuse` consume their input; the copy each call runs on is made just before
//! the clock starts, and every result is dropped after it stops.

use cedarx_integration::{compile_bytes, fixture};

use std::hint::black_box;
use std::time::Instant;

use cedarx::{UncheckedPolicySet, kind, kind::Kind};
use cedarx_kernel::prog::{self, Op};

/// Median µs of single calls of `run`, each on an input that `make` builds just before (so
/// it is in cache, as in a load), over `rounds` calls and at least 50 ms; the output is
/// dropped after the clock stops.
fn time<I, O>(rounds: usize, mut make: impl FnMut() -> I, mut run: impl FnMut(I) -> O) -> f64 {
    for _ in 0..3 {
        drop(run(make()));
    }
    let mut v: Vec<f64> = Vec::new();
    let start = Instant::now();
    while v.len() < rounds || start.elapsed().as_secs_f64() < 0.05 {
        let i = black_box(make());
        let t = Instant::now();
        let o = run(i);
        let e = t.elapsed().as_secs_f64();
        drop(black_box(o));
        v.push(e * 1e6);
    }
    v.sort_unstable_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn is_fused(op: &Op) -> bool {
    matches!(
        op,
        Op::VarAttr(..)
            | Op::EqLit(..)
            | Op::LtInt(..)
            | Op::LeInt(..)
            | Op::SetResLit(..)
            | Op::VarEqLit(..)
    )
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let only: Option<Vec<String>> = args
        .first()
        .filter(|s| !s.is_empty() && *s != "all")
        .map(|s| s.split(',').map(String::from).collect());
    let rounds: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(200);
    match args.get(2).map(String::as_str) {
        None | Some("full") => run::<kind::FullProgram>(only, rounds),
        Some("decision") => run::<kind::DecisionProgram>(only, rounds),
        Some(k) => panic!("unknown kind {k:?}; full or decision"),
    }
}

fn run<K: Kind>(only: Option<Vec<String>>, rounds: usize) {
    println!("{} artifact", K::NAME);
    println!(
        "{:<36} {:>7} {:>6} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>12}",
        "case",
        "ops",
        "fused",
        "load",
        "optims",
        "decode",
        "verify",
        "fuse",
        "+drop",
        "optims+drop"
    );
    for r in fixture::bench_cases(1) {
        let Ok(c) = r else { continue };
        if let Some(o) = &only
            && !o.contains(&c.name)
        {
            continue;
        }
        let Ok(bytes) = compile_bytes::<K>(&c.schema, &c.policies) else {
            continue;
        };
        let bv = bytes.to_vec();
        let table = cedarx_kernel::decode_policy_set(&bv).unwrap();
        let p0 = table.prog;
        let fused = prog::fuse_program(p0.clone())
            .ops
            .iter()
            .filter(|o| is_fused(o))
            .count();
        let load = time(
            rounds,
            || (),
            |()| UncheckedPolicySet::<K>::from_bytes(&bytes).unwrap(),
        );
        let opt = time(
            rounds,
            || (),
            |()| {
                UncheckedPolicySet::<K>::from_bytes_with(
                    &bytes,
                    &cedarx::LoadOptions { optimize: true },
                )
                .unwrap()
            },
        );
        let dv = time(
            rounds,
            || (),
            |()| cedarx_kernel::decode_policy_set(&bv).unwrap(),
        );
        let verify = time(
            rounds,
            || (p0.ops.clone(), p0.lits.clone()),
            |(o, l)| prog::verify(o, l).unwrap(),
        );
        let fu = time(rounds, || p0.clone(), prog::fuse_program);
        let ld = time(
            rounds,
            || (),
            |()| drop(UncheckedPolicySet::<K>::from_bytes(&bytes).unwrap()),
        );
        let lo = time(
            rounds,
            || (),
            |()| {
                drop(
                    UncheckedPolicySet::<K>::from_bytes_with(
                        &bytes,
                        &cedarx::LoadOptions { optimize: true },
                    )
                    .unwrap(),
                )
            },
        );
        println!(
            "{:<36} {:>7} {:>6} {:>9.2} {:>9.2} {:>9.2} {:>9.2} {:>9.2} {:>9.2} {:>12.2}",
            c.name,
            p0.ops.len(),
            fused,
            load,
            opt,
            dv - verify,
            verify,
            fu,
            ld,
            lo
        );
    }
}
