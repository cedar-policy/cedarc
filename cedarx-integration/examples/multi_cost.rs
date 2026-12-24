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

//! The cost of running a policy set as several programs (`UncheckedMultiPolicySet`,
//! `docs/MULTI_POLICY_SET.md` §3) instead of one.
//!
//!     cargo run --release --example multi_cost -- <case>[,<case>...] [rounds] [ms per round]
//!
//! A case is named as for `kbench.rs`: a directory of `benches/` or `cbm/<task>`.
//! Every compiled policy set is loaded with `UncheckedPolicySet::from_bytes_with`. For each case,
//! prints the mean time per request, in ns, the minimum over the rounds
//! (`fixture::time`), of:
//!
//! - `whole`: `UncheckedPolicySet::is_authorized_into` on one compiled policy set of the whole set;
//! - `split k`: `UncheckedMultiPolicySet::is_authorized_into` on the static policies split
//!   round-robin into k subsets, each compiled on its own, k = 1, 2, 4, …, 32 (fewer
//!   if the set has fewer static policies); the templates and their links, if any,
//!   are one more program;
//! - `empty k`: `UncheckedMultiPolicySet::is_authorized_into` on k compiled policy sets of one policy
//!   whose principal scope no request satisfies (`principal == T::"__multi_cost__"`,
//!   for the principal type T of the first request), which isolates the fixed cost
//!   of a program: the kernel entry, the dispatch on the action and appending the
//!   (empty) lists.
//!
//! and, for each series, `(T_k - T_1) / (k - 1)`, the cost of one more program.

use cedarx_integration::{compile_bytes, fixture};

use std::hint::black_box;
use std::time::Duration;

use cedar_policy::{Policy, PolicyId};
use cedarx::{Response, UncheckedMultiPolicySet, UncheckedPolicySet, Vm, kind};

const KS: [usize; 6] = [1, 2, 4, 8, 16, 32];

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let names = args.first().expect("cases");
    let rounds: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    let ms: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(200);
    let budget = Duration::from_millis(ms);
    let mut tasks: Option<Vec<fixture::Fixture>> = None;
    for name in names.split(',') {
        let f = if let Some((t, prefix)) = fixture::task_source(name) {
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
        let compile = |ps: &cedar_policy::PolicySet| -> UncheckedPolicySet {
            let b = compile_bytes::<kind::FullProgram>(&f.schema, ps).unwrap();
            UncheckedPolicySet::from_bytes_with(&b, &cedarx::LoadOptions { optimize: true })
                .unwrap()
        };
        let (store, packed) = f.packed();
        let mut vm = Vm::new();
        let mut resp = Response::default();
        let mut best = |run: &mut dyn FnMut(&mut Vm, usize, &mut Response)| -> f64 {
            (0..rounds)
                .map(|_| {
                    fixture::time(budget, packed.len(), |i| {
                        run(&mut vm, i, &mut resp);
                        black_box(&resp);
                    })
                })
                .fold(f64::MAX, f64::min)
        };

        let whole = compile(&f.policies);
        let tw = best(&mut |vm, i, out| {
            whole
                .is_authorized_into(vm, &store, black_box(&packed[i]), out)
                .unwrap()
        });

        let statics: Vec<Policy> = {
            let mut v: Vec<Policy> = f
                .policies
                .policies()
                .filter(|p| p.template_id().is_none())
                .cloned()
                .collect();
            v.sort_by_key(|p| p.id().to_string());
            v
        };
        let templated = f.policies.templates().next().is_some().then(|| {
            let mut t = f.policies.clone();
            for p in &statics {
                t.remove_static(p.id().clone()).unwrap();
            }
            compile(&t)
        });
        let ty = f.requests[0].principal().unwrap().type_name().to_string();
        let empties: Vec<UncheckedPolicySet> = (0..*KS.last().unwrap())
            .map(|j| {
                let p = Policy::parse(
                    Some(PolicyId::new(format!("z{j}"))),
                    format!(r#"permit(principal == {ty}::"__multi_cost__", action, resource);"#),
                )
                .unwrap();
                compile(&cedar_policy::PolicySet::from_policies([p]).unwrap())
            })
            .collect();

        let mut time_multi = |sets: &[&UncheckedPolicySet]| -> f64 {
            let multi = UncheckedMultiPolicySet::new(sets).unwrap();
            best(&mut |vm, i, out| {
                multi
                    .is_authorized_into(vm, &store, black_box(&packed[i]), out)
                    .unwrap()
            })
        };
        let mut split = Vec::new();
        let mut empty = Vec::new();
        for k in KS {
            if k <= statics.len().max(1) {
                let mut parts: Vec<cedar_policy::PolicySet> =
                    (0..k).map(|_| cedar_policy::PolicySet::new()).collect();
                for (i, p) in statics.iter().enumerate() {
                    parts[i % k].add(p.clone()).unwrap();
                }
                let mut sets: Vec<UncheckedPolicySet> = parts.iter().map(compile).collect();
                if let Some(t) = &templated {
                    sets.push(t.clone());
                }
                let refs: Vec<&UncheckedPolicySet> = sets.iter().collect();
                split.push((refs.len(), time_multi(&refs)));
            }
            let refs: Vec<&UncheckedPolicySet> = empties[..k].iter().collect();
            empty.push((k, time_multi(&refs)));
        }

        println!(
            "{name}: {} policies, {} requests; whole {tw:.1} ns",
            whole.policies().len(),
            packed.len()
        );
        for (label, series) in [("split", &split), ("empty", &empty)] {
            let (k1, t1) = series[0];
            let row: Vec<String> = series
                .iter()
                .map(|(k, t)| {
                    if *k == k1 {
                        format!("{k}: {t:.1}")
                    } else {
                        format!("{k}: {t:.1} (+{:.1}/program)", (t - t1) / (k - k1) as f64)
                    }
                })
                .collect();
            println!("  {label}  {}", row.join(", "));
        }
    }
}
