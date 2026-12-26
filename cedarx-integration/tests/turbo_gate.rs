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

//! The gate of the memos (`UncheckedPolicySet::memoized`, feature `turbo-memo`): which sets the
//! estimate of expected hits sends through the memos, and that the choice does not change any
//! response. The memos and the plain lookups are proved equal to the same specification
//! (`kernel/src/turbo/memo.rs`), so the gate affects speed only; this test runs every request of
//! every fixture both ways (`set_memo_hits` forces the choice) and compares the responses.

use cedarx_integration::fixture;

use cedarx::{LoadedRequest, UncheckedPolicySet, Vm, cedar, kind};

const MAX_REQUESTS: usize = 2_000;

/// `authz::MEMO_MIN_HITS`.
const MIN_HITS: f32 = 1.0;

fn fixtures() -> Vec<fixture::Fixture> {
    let mut out: Vec<fixture::Fixture> = ["scope_eq", "hierarchy_in", "abac_when", "acl_scan"]
        .iter()
        .map(|n| fixture::load_named(n, MAX_REQUESTS))
        .collect();
    out.extend(
        fixture::fixture_dirs()
            .iter()
            .map(|d| fixture::load(d, MAX_REQUESTS)),
    );
    out
}

fn named(fs: &[fixture::Fixture], name: &str) -> UncheckedPolicySet {
    let f = fs
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no fixture {name}"));
    let (full, _) = f.artifacts().unwrap();
    UncheckedPolicySet::from_bytes(&full).unwrap()
}

/// Sets that look up the principal's or the resource's entity in several policies are sent
/// through the memos, sets that look it up at most once per run, or not at all, and sets with
/// templates, are not.
#[test]
fn gate_follows_the_expected_hits() {
    let fs = fixtures();
    for name in [
        "hotel_chains",
        "ops",
        "guard_has_role",
        "guard_or_reads",
        "k8s_authz",
    ] {
        let h = named(&fs, name).memo_hits();
        assert!(h >= MIN_HITS, "{name}: expected hits {h}");
    }
    for name in [
        "scope_eq",
        "hierarchy_in",
        "abac_when",
        "acl_scan",
        "tax_preparer",
    ] {
        let h = named(&fs, name).memo_hits();
        assert!(h < MIN_HITS, "{name}: expected hits {h}");
    }
    // tax_preparer has links: its estimate is 0 whatever its program reads
    assert_eq!(named(&fs, "tax_preparer").memo_hits(), 0.0);
}

/// The responses with the memos forced on and forced off are equal, for both kinds of program
/// and both load paths, on every request of every fixture.
#[test]
fn memo_choice_does_not_change_responses() {
    let (mut n, mut ran) = (0usize, 0usize);
    for f in fixtures() {
        let Ok((full, dec)) = f.artifacts() else {
            continue;
        };
        let store = cedar::store(&f.entities).unwrap();
        let mut sets: Vec<(&str, UncheckedPolicySet, UncheckedPolicySet)> = Vec::new();
        for (label, set) in [
            ("from_bytes", UncheckedPolicySet::from_bytes(&full).unwrap()),
            (
                "optims",
                UncheckedPolicySet::from_bytes_with(&full, &cedarx::LoadOptions { optimize: true })
                    .unwrap(),
            ),
        ] {
            let (mut on, mut off) = (set.clone(), set);
            on.set_memo_hits(f32::INFINITY);
            off.set_memo_hits(0.0);
            sets.push((label, on, off));
        }
        let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dec).unwrap();
        let (mut d_on, mut d_off) = (dset.clone(), dset);
        d_on.set_memo_hits(f32::INFINITY);
        d_off.set_memo_hits(0.0);
        let (mut vm_on, mut vm_off) = (Vm::new(), Vm::new());
        for req in &f.requests {
            let preq = LoadedRequest::new(&cedar::request(req).unwrap()).unwrap();
            for (label, on, off) in &sets {
                let a = format!("{:?}", on.is_authorized(&mut vm_on, &store, &preq));
                let b = format!("{:?}", off.is_authorized(&mut vm_off, &store, &preq));
                assert_eq!(a, b, "{} {label}", f.name);
            }
            let a = format!("{:?}", d_on.decide(&mut vm_on, &store, &preq));
            let b = format!("{:?}", d_off.decide(&mut vm_off, &store, &preq));
            assert_eq!(a, b, "{} decide", f.name);
            n += 1;
        }
        ran += 1;
    }
    assert!(ran > 0 && n > 0);
    println!("{n} requests in {ran} fixtures");
}

/// On stores of 48 to 256 entities the set decides from its first runs whether to keep the memos
/// (`memo_gate::MemoProbe`). The responses of a set that makes the choice by itself, over enough
/// requests to cross the decision, equal those of a set with the memos forced off.
#[test]
fn probe_does_not_change_responses() {
    let mut ran = 0usize;
    for f in fixtures() {
        let Ok((full, dec)) = f.artifacts() else {
            continue;
        };
        let store = cedar::store(&f.entities).unwrap();
        let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&full).unwrap();
        let mut off = set.clone();
        off.set_memo_hits(0.0);
        let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dec).unwrap();
        let mut doff = dset.clone();
        doff.set_memo_hits(0.0);
        let (mut vm, mut vm_off) = (Vm::new(), Vm::new());
        for req in f.requests.iter().cycle().take(300) {
            let preq = LoadedRequest::new(&cedar::request(req).unwrap()).unwrap();
            let a = format!("{:?}", set.is_authorized(&mut vm, &store, &preq));
            let b = format!("{:?}", off.is_authorized(&mut vm_off, &store, &preq));
            assert_eq!(a, b, "{}", f.name);
            let a = format!("{:?}", dset.decide(&mut vm, &store, &preq));
            let b = format!("{:?}", doff.decide(&mut vm_off, &store, &preq));
            assert_eq!(a, b, "{} decide", f.name);
        }
        ran += 1;
    }
    assert!(ran > 0);
}
