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

//! Time cedarz on the six fixtures of the Lean benchmark (the `../benches`
//! directories with a `request.json`), with a few fixed partial inputs:
//!
//! - `concrete`: the input as given;
//! - `ctx-hole`: the context unknown;
//! - `ctx-open`: the context an open record with every other field known;
//! - `action`: the action unknown;
//! - `store-open`: the store open, and every table of every entity open.
//!
//! For each, the decision and the full program: wall time, leaves, steps,
//! merges and the number of terms.

use std::path::Path;
use std::time::Instant;

use cedarx::{cedar, kind};
use cedarx_integration::compile_bytes;
use cedarx_kernel::TAG_REC;
use cedarx_kernel::exec::addr_of;
use cedarz::{FastIndex, PInput, PolicySet, Run};

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn line(name: &str, what: &str, prog: &str, run: &Run<FastIndex>, ns: u128) {
    println!(
        "{name:16} {what:10} {prog:8} {:>10.3} ms  leaves {:>4}  steps {:>7}  merges {:>6}  terms {:>7}",
        ns as f64 / 1e6,
        run.leaves.as_ref().map_or(-1, |l| l.len() as i64),
        run.stats.steps,
        run.stats.merges,
        run.terms.nodes.len()
    );
}

fn main() {
    // `CEDARZ_BENCHES` names another directory of fixtures (for the scaling runs).
    let root = std::env::var("CEDARZ_BENCHES")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|_| Path::new(env!("CARGO_MANIFEST_DIR")).join("../benches"));
    let mut dirs: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.join("request.json").exists())
        .collect();
    dirs.sort();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let (schema, _) =
            cedar_policy::Schema::from_cedarschema_str(&read(&dir.join("schema.cedarschema")))
                .unwrap();
        let policies: cedar_policy::PolicySet = read(&dir.join("policy.cedar")).parse().unwrap();
        let entities =
            cedar_policy::Entities::from_json_str(&read(&dir.join("entities.json")), Some(&schema))
                .unwrap();
        let q: serde_json::Value = serde_json::from_str(&read(&dir.join("request.json"))).unwrap();
        let a: cedar_policy::EntityUid = q["action"].as_str().unwrap().parse().unwrap();
        let ctx = cedar_policy::Context::from_json_value(q["context"].clone(), Some((&schema, &a)))
            .unwrap();
        let req = cedar_policy::Request::new(
            q["principal"].as_str().unwrap().parse().unwrap(),
            a,
            q["resource"].as_str().unwrap().parse().unwrap(),
            ctx,
            Some(&schema),
        )
        .unwrap();
        let bytes = compile_bytes::<kind::FullProgram>(&schema, &policies).unwrap();
        let set: PolicySet = PolicySet::from_bytes(&bytes).unwrap();
        let dbytes = compile_bytes::<kind::DecisionProgram>(&schema, &policies).unwrap();
        let dset = PolicySet::<kind::DecisionProgram>::from_bytes(&dbytes).unwrap();
        let ents: Vec<cedarx::Entity> =
            entities.iter().map(|e| cedar::entity(e).unwrap()).collect();
        let r = cedar::request(&req).unwrap();
        let (base, _) = PInput::<FastIndex>::concrete(&ents, &r).unwrap();

        let mut cases: Vec<(&str, PInput<FastIndex>)> = vec![("concrete", base.clone())];
        let mut p = base.clone();
        let h = p.hole();
        p.request_mut().context = h;
        cases.push(("ctx-hole", p));
        let mut p = base.clone();
        let c = p.cell(p.request().context).unwrap();
        assert_eq!(c.tag, TAG_REC);
        let fs: Vec<_> = p.segs().rec_fields(addr_of(c));
        let fs = fs
            .into_iter()
            .enumerate()
            .filter(|(i, _)| i % 2 == 0)
            .map(|(_, (k, v))| (k, p.lit(v)))
            .collect();
        let o = p.orec(fs);
        p.request_mut().context = o;
        cases.push(("ctx-open", p));
        let mut p = base.clone();
        let h = p.hole();
        p.request_mut().action = h;
        cases.push(("action", p));
        let mut p = base.clone();
        p.store_mut().is_open = true;
        for e in p.store_mut().ents.iter_mut() {
            e.attrs_open = true;
            e.tags_open = true;
            e.anc_open = true;
        }
        cases.push(("store-open", p));

        for (what, input) in &cases {
            let t = Instant::now();
            let run = dset.decide(input);
            line(&name, what, "decision", &run, t.elapsed().as_nanos());
            let t = Instant::now();
            let run = set.full(input);
            line(&name, what, "full", &run, t.elapsed().as_nanos());
        }
    }
}
