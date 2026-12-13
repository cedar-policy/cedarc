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

//! A quick benchmark of the kernel on a few cases: `UncheckedPolicySet::is_authorized` and
//! `UncheckedPolicySet::decide` per request, as `bench.rs` measures them, without its other
//! measurements (loading, cold start, percentiles, cedar-policy).
//!
//!     cargo run --release --example kbench -- <case>[,<case>...] [rounds] [ms per round]
//!
//! A case is a directory of `benches/` (the fixtures with a `request.json` and the
//! generated ones), or `cbm/<task>` for a cedar-benchmarking task (`fixture::benchmarking_dir`).
//! Prints, for each case, the minimum over the rounds of the mean
//! time per request, in ns. The sets are loaded with `UncheckedPolicySet::from_bytes`, or with
//! `UncheckedPolicySet::from_bytes_with` if `KBENCH_OPTIMS=1`. The full program is timed
//! with `is_authorized_into` on one reused `Response`, or with `is_authorized` (which
//! allocates the `Response`) if `KBENCH_ALLOC` is set. `scripts/ab.py` runs two builds of
//! this example one after the other and prints the ratios.

use cedarx_integration::fixture;

use std::hint::black_box;
use std::time::{Duration, Instant};

use cedarx::{UncheckedPolicySet, Vm, kind};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let names = args.first().expect("cases");
    let rounds: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(15);
    let ms: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(100);
    let optims = std::env::var("KBENCH_OPTIMS").is_ok_and(|v| v == "1");
    // `KBENCH_ALLOC=1`: time `is_authorized`, which allocates the `Response`, instead of
    // `is_authorized_into`, which reuses one.
    let alloc = std::env::var_os("KBENCH_ALLOC").is_some();
    let mut tasks: Option<Vec<fixture::Fixture>> = None;
    for name in names.split(',') {
        let c = if let Some((t, prefix)) = fixture::task_source(name) {
            // a cedar-benchmarking task (`fixture::task_source`)
            let ts = tasks.get_or_insert_with(Vec::new);
            if !ts.iter().any(|f| f.name.starts_with(prefix)) {
                ts.extend(
                    fixture::load_tasks(&t, prefix, 10_000)
                        .into_iter()
                        .filter_map(Result::ok),
                );
            }
            let i = ts
                .iter()
                .position(|f| f.name == name)
                .unwrap_or_else(|| panic!("{name}: not a task that loads"));
            ts.swap_remove(i)
        } else {
            fixture::load_named(name, 10_000)
        };
        let load = |b: &[u8]| {
            if optims {
                UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
                    b,
                    &cedarx::LoadOptions { optimize: true },
                )
            } else {
                UncheckedPolicySet::<kind::FullProgram>::from_bytes(b)
            }
        };
        let dload = |b: &[u8]| {
            if optims {
                UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
                    b,
                    &cedarx::LoadOptions { optimize: true },
                )
            } else {
                UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(b)
            }
        };
        let (full, dec) = c.artifacts().unwrap();
        let set: UncheckedPolicySet = load(&full).unwrap();
        let dset = dload(&dec).unwrap();
        let (store, packed) = c.packed();
        let mut vm = Vm::new();
        let mut resp = cedarx::Response::default();
        let mut best = [f64::MAX; 2];
        #[allow(clippy::needless_range_loop)]
        for mode in 0..2 {
            for _ in 0..rounds {
                let end = Instant::now() + Duration::from_millis(ms);
                let t0 = Instant::now();
                let mut n = 0usize;
                while Instant::now() < end {
                    for _ in 0..16 {
                        let p = &packed[n % packed.len()];
                        if mode == 0 {
                            black_box(dset.decide(&mut vm, &store, black_box(p)).unwrap());
                        } else {
                            if alloc {
                                black_box(
                                    set.is_authorized(&mut vm, &store, black_box(p)).unwrap(),
                                );
                            } else {
                                set.is_authorized_into(&mut vm, &store, black_box(p), &mut resp)
                                    .unwrap();
                                black_box(&resp);
                            }
                        }
                        n += 1;
                    }
                }
                let t = t0.elapsed().as_nanos() as f64 / n as f64;
                best[mode] = best[mode].min(t);
            }
        }
        println!("{name} {:.1} {:.1}", best[0], best[1]);
    }
}
