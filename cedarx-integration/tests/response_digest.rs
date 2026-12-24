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

//! A digest of the responses (`is_authorized` and `decide`, from `from_bytes` and
//! `from_bytes_with`) of every request of every fixture. Run with and without
//! `--features turbo` and compare: `CEDARX_DIGEST_OUT=path cargo test --release [--features
//! turbo] --test response_digest`; the two files must be equal
//! (`scripts/turbo_digest_check.sh` does both). The differential test also compares the
//! responses with cedar-policy's authorizer, so both builds match it; this test makes the
//! comparison between the builds direct.

use cedarx_integration::fixture;

use cedarx::{LoadedRequest, UncheckedPolicySet, Vm, cedar, kind};

const MAX_REQUESTS: usize = 20_000;

#[test]
fn response_digest() {
    let mut fixtures: Vec<fixture::Fixture> = fixture::fixture_dirs()
        .iter()
        .map(|d| fixture::load(d, MAX_REQUESTS))
        .collect();
    let tasks = fixture::load_benchmarking(2_000);
    for f in tasks.into_iter().flatten() {
        if !f.requests.is_empty() {
            fixtures.push(f);
        }
    }
    let mut out = String::new();
    let (mut n, mut ran) = (0usize, 0usize);
    for f in fixtures {
        let Ok((bytes, dbytes)) = f.artifacts() else {
            continue;
        };
        let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&bytes).unwrap();
        let oset: UncheckedPolicySet =
            UncheckedPolicySet::from_bytes_with(&bytes, &cedarx::LoadOptions { optimize: true })
                .unwrap();
        let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dbytes).unwrap();
        let store = cedar::store(&f.entities).unwrap();
        let mut vm = Vm::new();
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |s: String| {
            for b in s.bytes() {
                h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3);
            }
        };
        for req in &f.requests {
            let r = cedar::request(req).unwrap();
            let preq = LoadedRequest::new(&r).unwrap();
            mix(format!("{:?}", set.is_authorized(&mut vm, &store, &preq)));
            mix(format!("{:?}", oset.is_authorized(&mut vm, &store, &preq)));
            mix(format!("{:?}", dset.decide(&mut vm, &store, &preq)));
            n += 1;
        }
        out.push_str(&format!("{} {} {:016x}\n", f.name, f.requests.len(), h));
        ran += 1;
    }
    assert!(ran > 0 && n > 0);
    println!("{out}responses: {n} in {ran} fixtures");
    if let Ok(p) = std::env::var("CEDARX_DIGEST_OUT") {
        std::fs::write(p, out).unwrap();
    }
}
