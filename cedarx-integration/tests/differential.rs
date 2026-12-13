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

//! Differential test: cedarx against cedar-policy's authorizer, on
//! every fixture (`cedarx_integration::fixture`). For each request, the decision, the
//! determining policies and the erroring policies must be equal. A fixture
//! with templates runs with the links `fixture::with_links` generates
//! (`cedarx-template-check`).

use cedarx_integration::fixture;

use std::collections::BTreeSet;

use cedar_policy::proto::traits::Protobuf;
use cedarx::{
    Decision, PackedRequest, UncheckedPolicySet, UncheckedSession, UncheckedStore, Vm, cedar, kind,
};

const MAX_REQUESTS: usize = 50_000;

#[test]
fn differential() {
    let dirs = fixture::fixture_dirs();
    assert!(!dirs.is_empty());
    let mut total = 0usize;
    let mut summary = Vec::new();
    let mut opcodes = std::collections::BTreeMap::<String, usize>::new();
    // The repository's fixtures must compile. The cedar-benchmarking tasks, if
    // present (`fixture::load_benchmarking`), are run when they load, have requests, and
    // compile; Cedar's validator rejects some of them.
    let mut fixtures: Vec<(fixture::Fixture, bool)> = dirs
        .iter()
        .map(|d| (fixture::load(d, MAX_REQUESTS), true))
        .collect();
    let tasks = fixture::load_benchmarking(10_000);
    for r in tasks {
        match r {
            Ok(f) if !f.requests.is_empty() => fixtures.push((f, false)),
            Ok(f) => summary.push(format!("{}: skipped, no request", f.name)),
            Err((n, e)) => summary.push(format!("{n}: skipped, {e}")),
        }
    }
    for (f, required) in fixtures {
        let compiled = f.artifacts();
        let (bytes, dbytes) = match compiled {
            Ok(s) => s,
            Err(e) if !required => {
                let first = e.to_string().lines().next().unwrap_or("").to_string();
                summary.push(format!("{}: skipped, {first}", f.name));
                continue;
            }
            Err(e) => panic!("{}: cedarc: {e}", f.name),
        };
        // The two loaders: `from_bytes` runs the programs as decoded,
        // `from_bytes_with` with the load-time rewrites. Both must give the
        // same answers.
        let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&bytes).unwrap();
        let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dbytes).unwrap();
        let oset: UncheckedPolicySet =
            UncheckedPolicySet::from_bytes_with(&bytes, &cedarx::LoadOptions { optimize: true })
                .unwrap();
        let odset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
            &dbytes,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap();
        let store = cedar::store(&f.entities).unwrap();
        // The direct loaders build the same store from the JSON and the
        // protobuf forms of the entities.
        let mut json = Vec::new();
        f.entities.write_to_json(&mut json).unwrap();
        let json = String::from_utf8(json).unwrap();
        let from_json =
            UncheckedStore::from_json(&json).unwrap_or_else(|e| panic!("{}: {e}", f.name));
        assert!(
            from_json == store || from_json.canonical() == store.canonical(),
            "{}: UncheckedStore::from_json differs",
            f.name
        );
        let pb = f.entities.encode().unwrap();
        let from_pb =
            UncheckedStore::from_protobuf(&pb).unwrap_or_else(|e| panic!("{}: {e}", f.name));
        assert!(
            from_pb == store || from_pb.canonical() == store.canonical(),
            "{}: UncheckedStore::from_protobuf differs",
            f.name
        );
        for op in set.program().ops().iter().chain(dset.program().ops()) {
            let name = format!("{op:?}");
            let name = name.split(['(', ' ']).next().unwrap().to_string();
            *opcodes.entry(name).or_default() += 1;
        }
        // (satisfied, false, error) per policy.
        let mut per_policy = vec![(0usize, 0usize, 0usize); set.policies().len()];
        let authorizer = cedar_policy::Authorizer::new();
        let mut vm = Vm::new();
        let mut session = UncheckedSession::new(&set, &store);
        let mut osession = UncheckedSession::new(&oset, &store);
        let mut oresp = cedarx::Response::default();
        let (mut allow, mut errs) = (0usize, 0usize);
        for req in &f.requests {
            let expected = authorizer.is_authorized(req, &f.policies, &f.entities);
            let r = cedar::request(req).unwrap();
            let preq = PackedRequest::new(&r).unwrap();
            let got = set
                .is_authorized(&mut vm, &store, &preq)
                .unwrap_or_else(|e| panic!("{}: {req}: {e}", f.name));
            let ctx = || format!("{}: {req}", f.name);
            // A store that differs only in the order of set elements gives the same decision.
            for other in [&from_json, &from_pb] {
                if *other != store {
                    let g = set
                        .is_authorized(&mut vm, other, &preq)
                        .unwrap_or_else(|e| panic!("{}: {req}: {e}", f.name));
                    assert_eq!(
                        g.decision,
                        got.decision,
                        "decision on the JSON/protobuf store, {}",
                        ctx()
                    );
                }
            }

            let exp_dec = match expected.decision() {
                cedar_policy::Decision::Allow => Decision::Allow,
                cedar_policy::Decision::Deny => Decision::Deny,
            };
            assert_eq!(got.decision, exp_dec, "decision, {}", ctx());
            let exp_det: BTreeSet<String> = expected
                .diagnostics()
                .reason()
                .map(|p| p.to_string())
                .collect();
            let got_det: BTreeSet<String> = got
                .determining
                .iter()
                .map(|&i| set.policy(i).id.clone())
                .collect();
            assert_eq!(got_det, exp_det, "determining policies, {}", ctx());
            let exp_err: BTreeSet<String> = expected
                .diagnostics()
                .errors()
                .map(|e| match e {
                    cedar_policy::AuthorizationError::PolicyEvaluationError(e) => {
                        e.policy_id().to_string()
                    }
                })
                .collect();
            let got_err: BTreeSet<String> = got
                .erroring
                .iter()
                .map(|&(i, _)| set.policy(i).id.clone())
                .collect();
            assert_eq!(got_err, exp_err, "erroring policies, {}", ctx());

            // The other entry points agree.
            assert_eq!(
                dset.decide(&mut vm, &store, &preq).unwrap(),
                got.decision,
                "decide, {}",
                ctx()
            );
            assert_eq!(
                session.is_authorized(&r).unwrap(),
                got,
                "session, {}",
                ctx()
            );
            assert_eq!(
                oset.is_authorized(&mut vm, &store, &preq).unwrap(),
                got,
                "from_bytes_with, {}",
                ctx()
            );
            assert_eq!(
                oset.is_authorized_into(&mut vm, &store, &preq, &mut oresp),
                Ok(()),
                "is_authorized_into, from_bytes_with, {}",
                ctx()
            );
            assert_eq!(oresp, got, "is_authorized_into, from_bytes_with, {}", ctx());
            assert_eq!(
                odset.decide(&mut vm, &store, &preq).unwrap(),
                got.decision,
                "decide, from_bytes_with, {}",
                ctx()
            );
            assert_eq!(
                osession.is_authorized(&r).unwrap(),
                got,
                "session, from_bytes_with, {}",
                ctx()
            );

            for p in 0..set.policies().len() as u32 {
                let e = set.evaluate(&mut vm, &store, &preq, p).unwrap();
                assert_eq!(
                    oset.evaluate(&mut vm, &store, &preq, p).unwrap(),
                    e,
                    "evaluate {p}, from_bytes_with, {}",
                    ctx()
                );
                match e {
                    cedarx::PolicyResult::Bool(true) => per_policy[p as usize].0 += 1,
                    cedarx::PolicyResult::Bool(false) => per_policy[p as usize].1 += 1,
                    cedarx::PolicyResult::Error(_) => per_policy[p as usize].2 += 1,
                }
            }
            allow += (got.decision == Decision::Allow) as usize;
            errs += got.erroring.len();
        }
        total += f.requests.len();
        let never_true: Vec<String> = per_policy
            .iter()
            .enumerate()
            .filter(|(_, c)| c.0 == 0)
            .map(|(i, _)| set.policy(i as u32).id.clone())
            .collect();
        summary.push(format!(
            "{}: policies never satisfied: {never_true:?}",
            f.name
        ));
        if !set.templates().is_empty() {
            summary.push(format!(
                "{}: template case: {} templates, {} links, {} static policies",
                f.name,
                set.templates().len(),
                set.links().len(),
                set.policies().len() - set.links().len()
            ));
        }
        summary.push(format!(
            "{}: {} policies, full program of {} instructions, decision program of {}, {} requests ({} allow, {} policy errors)",
            f.name,
            set.policies().len(),
            set.program().ops().len(),
            dset.program().ops().len(),
            f.requests.len(),
            allow,
            errs
        ));
    }
    for s in &summary {
        eprintln!("{s}");
    }
    eprintln!("total requests: {total}");
    eprintln!("instructions in the compiled programs: {opcodes:?}");
}
