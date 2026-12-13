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

//! cedarz against Cedar's type-aware partial evaluation (TPE), on the same
//! partial inputs (`docs/symbolic-vm-design.md` §15.3).
//!
//! For each fixture (`fixture::fixture_dirs`, those of the differential test, and
//! `large_hierarchy`), requests generated as in `cedarx-integration/src/fixture.rs`, and
//! each of these TPE inputs made from a request and the fixture's store:
//!
//! - `resource?`: the resource's eid unknown;
//! - `principal?`: the principal's eid unknown;
//! - `context?`: the context unknown;
//! - `attrs?`: the attributes and tags of the principal and the resource
//!   unknown (their ancestors known);
//! - `nostore`: no entity listed, so every entity is unknown.
//!
//! TPE runs `PolicySet::tpe`; cedarz runs the decision and the full
//! program on the input `cedarz::tpe::from_tpe` converts. Then each finishes
//! on the concrete request: TPE with `reauthorize`, cedarz by checking the
//! concrete input and evaluating its leaves (`FromTpe::instance`,
//! `Instance::decision`). Both decisions are checked against
//! `Authorizer::is_authorized`.
//!
//! The cedarz store carries the tables of the compiled schema (`cedarc
//! --schema`), so that it knows what TPE takes from the schema about an
//! entity whose UID is unknown; `CEDARZ_SCHEMA=0` leaves them out.
//!
//! Times are per request, the minimum of `CEDARZ_REPS` runs (default 3);
//! the table gives the median and the mean over the requests.
//! `CEDARZ_REQUESTS` (default 100) is the number of requests per fixture,
//! `CEDARZ_FIXTURES` a comma-separated list of fixture names.

use cedarx_integration::{compile_bytes, compile_schema_bytes, fixture};

use std::time::Instant;

use cedar_policy::{
    Authorizer, Decision, Entities, PartialEntities, PartialEntityUid, PartialRequest, Request,
    Schema,
};
use cedarx::{cedar, kind};
use cedarz::tpe::{FromTpe, from_tpe};
use cedarz::{FastIndex, run_decision};
use serde_json::{Value as Json, json};

type F = FastIndex;

fn env(name: &str, d: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(d)
}

/// The result of `f` and its least time in ns over `reps` runs.
fn timed<T>(reps: usize, mut f: impl FnMut() -> T) -> (T, f64) {
    let mut best = f64::INFINITY;
    let mut out = None;
    for _ in 0..reps.max(1) {
        let t = Instant::now();
        let x = f();
        best = best.min(t.elapsed().as_nanos() as f64);
        out = Some(x);
    }
    (out.unwrap(), best)
}

const SCENARIOS: [&str; 5] = ["resource?", "principal?", "context?", "attrs?", "nostore"];

/// The fixture's entities in TPE's JSON format, without the action entities
/// (TPE adds those of the schema and rejects others). Unlike Cedar's entity
/// format, a missing `attrs`, `tags` or `parents` is unknown to TPE, so all
/// three are written out.
fn tpe_json(es: &Entities) -> Vec<Json> {
    let Json::Array(a) = es.to_json_value().unwrap() else {
        panic!("entities: not a list")
    };
    a.into_iter()
        .filter(|e| {
            let t = e["uid"]["type"].as_str().unwrap_or("");
            t != "Action" && !t.ends_with("::Action")
        })
        .map(|mut e| {
            let o = e.as_object_mut().unwrap();
            o.entry("attrs").or_insert(json!({}));
            o.entry("tags").or_insert(json!({}));
            o.entry("parents").or_insert(json!([]));
            e
        })
        .collect()
}

fn uid_json(u: &cedar_policy::EntityUid) -> Json {
    json!({"type": u.type_name().to_string(), "id": u.id().unescaped()})
}

/// The TPE input of a scenario for request `r`.
fn tpe_input(
    what: &str,
    r: &Request,
    ents: &[Json],
    schema: &Schema,
) -> (PartialRequest, PartialEntities) {
    let (p, a, res) = (
        r.principal().unwrap(),
        r.action().unwrap(),
        r.resource().unwrap(),
    );
    let pu = |u: &cedar_policy::EntityUid, hide: bool| {
        if hide {
            PartialEntityUid::new(u.type_name().clone(), None)
        } else {
            PartialEntityUid::from_concrete(u.clone())
        }
    };
    let ctx = (what != "context?").then(|| r.context().unwrap().clone());
    let preq = PartialRequest::new(
        pu(p, what == "principal?"),
        a.clone(),
        pu(res, what == "resource?"),
        ctx,
        schema,
    )
    .unwrap();
    let es: Vec<Json> = match what {
        "nostore" => Vec::new(),
        "attrs?" => {
            let hide = [uid_json(p), uid_json(res)];
            ents.iter()
                .map(|e| {
                    let mut e = e.clone();
                    if hide.contains(&e["uid"]) {
                        let o = e.as_object_mut().unwrap();
                        o.remove("attrs");
                        o.remove("tags");
                    }
                    e
                })
                .collect()
        }
        _ => ents.to_vec(),
    };
    let pes = PartialEntities::from_json_value(Json::Array(es), schema).unwrap();
    (preq, pes)
}

#[derive(Default)]
struct Col(Vec<f64>);

impl Col {
    fn push(&mut self, x: f64) {
        self.0.push(x);
    }
    fn median(&self) -> f64 {
        let mut v = self.0.clone();
        v.sort_by(f64::total_cmp);
        if v.is_empty() { 0.0 } else { v[v.len() / 2] }
    }
    fn mean(&self) -> f64 {
        self.0.iter().sum::<f64>() / self.0.len().max(1) as f64
    }
    fn max(&self) -> f64 {
        self.0.iter().copied().fold(0.0, f64::max)
    }
}

/// Microseconds, median and mean.
fn us(c: &Col) -> String {
    format!("{:>9.1} {:>9.1}", c.median() / 1e3, c.mean() / 1e3)
}

#[derive(Default)]
struct Row {
    n: usize,
    tpe_in: Col,
    tpe: Col,
    tpe_decided: usize,
    residuals: Col,
    reauth: Col,
    conv: Col,
    dec: Col,
    leaves: Col,
    z_decided: usize,
    tpe_only: usize,
    z_only: usize,
    full: Col,
    finish: Col,
    wrong: Vec<String>,
}

fn main() {
    let reps = env("CEDARZ_REPS", 3);
    let nreq = env("CEDARZ_REQUESTS", 100);
    let only: Option<Vec<String>> = std::env::var("CEDARZ_FIXTURES")
        .ok()
        .map(|s| s.split(',').map(str::to_string).collect());
    let mut dirs = fixture::fixture_dirs();
    dirs.push(fixture::repo_root().join("benches/large_hierarchy"));
    println!(
        "times in µs per request, median and mean; TPE `dec` and cedarz `dec` count the requests decided without the concrete input"
    );
    for dir in dirs {
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        if only.as_ref().is_some_and(|o| !o.contains(&name)) {
            continue;
        }
        // Generate more requests than measured, and take every k-th, so
        // that the sample spreads over the actions.
        let mut f = fixture::load(&dir, nreq * 20);
        if f.requests.len() > nreq {
            let k = f.requests.len() / nreq;
            f.requests = f.requests.into_iter().step_by(k).take(nreq).collect();
        }
        sweep(&name, &f, reps);
    }
}

fn sweep(name: &str, f: &fixture::Fixture, reps: usize) {
    let t = Instant::now();
    let bytes = compile_bytes::<kind::FullProgram>(&f.schema, &f.policies)
        .unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let compile_ms = t.elapsed().as_secs_f64() * 1e3;
    let dbytes = compile_bytes::<kind::DecisionProgram>(&f.schema, &f.policies)
        .unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let zset = cedarz::PolicySet::<kind::FullProgram>::from_bytes(&bytes).unwrap();
    let zdset = cedarz::PolicySet::<kind::DecisionProgram>::from_bytes(&dbytes).unwrap();
    // The compiled schema's tables, for what holds of each entity type
    // (`CEDARZ_SCHEMA=0`: none). The fixtures' stores pass its checks.
    let tables = (env("CEDARZ_SCHEMA", 1) != 0).then(|| {
        let cesc = compile_schema_bytes(&f.schema).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        cedarx_kernel::decode_schema(cesc).unwrap()
    });
    let ents: Vec<cedarx::Entity> = f
        .entities
        .iter()
        .map(|e| cedar::entity(e).unwrap())
        .collect();
    let json_ents = tpe_json(&f.entities);
    let auth = Authorizer::new();
    println!(
        "\n{name}: {} entities, {} policies, {} requests; cedarc in process {compile_ms:.0} ms (once)",
        ents.len(),
        f.policies.policies().count(),
        f.requests.len()
    );
    println!(
        "{:11} {:>19} {:>19} {:>4} {:>5} {:>19} | {:>19} {:>19} {:>4} {:>9} {:>19} {:>19} {:>7} wrong",
        "input",
        "TPE input",
        "TPE tpe",
        "dec",
        "resid",
        "TPE reauth",
        "convert",
        "cedarz decide",
        "dec",
        "leaves",
        "cedarz full",
        "cedarz finish",
        "only T/Z",
    );
    for what in SCENARIOS {
        let mut row = Row::default();
        for req in &f.requests {
            let want = auth.is_authorized(req, &f.policies, &f.entities).decision();
            let ((preq, pes), t_in) = timed(reps, || tpe_input(what, req, &json_ents, &f.schema));
            let (resp, t_tpe) = timed(reps, || f.policies.tpe(&preq, &pes, &f.schema));
            let resp = match resp {
                Ok(r) => r,
                Err(e) => {
                    row.wrong.push(format!("{req}: tpe: {e}"));
                    continue;
                }
            };
            let (re, t_re) = timed(reps, || {
                resp.reauthorize(req, &f.entities).map_err(Box::new)
            });
            let tpe_dec = re.map(|r| r.decision());
            let (conv, t_conv) = timed(reps, || from_tpe::<F>(&f.schema, &preq, &pes, &[]));
            let mut conv: FromTpe<F> = match conv {
                Ok(c) => c,
                Err(e) => {
                    row.wrong.push(format!("{req}: convert: {e}"));
                    continue;
                }
            };
            conv.input.store_mut().schema = tables.clone();
            let (rd, t_dec) = timed(reps, || zdset.decide(&conv.input));
            let (_, t_full) = timed(reps, || zset.full(&conv.input));
            let r = cedar::request(req).unwrap();
            let li = &zdset.program().lits;
            let (zd, t_fin) = timed(reps, || {
                conv.instance(&r, &ents)
                    .map(|inst| inst.decision(&rd, li))
                    .map_err(|e| e.to_string())
            });
            let want_allow = want == Decision::Allow;
            match &tpe_dec {
                Ok(d) if *d == want => {}
                d => row.wrong.push(format!("{req}: TPE {d:?}, Cedar {want:?}")),
            }
            match &zd {
                Ok(Some(a)) if *a == want_allow => {}
                d => row
                    .wrong
                    .push(format!("{req}: cedarz {d:?}, Cedar {want:?}")),
            }
            let z_dec = run_decision(&rd);
            let z_decided = z_dec.is_some();
            if let Some(d) = resp.decision()
                && d != want
            {
                row.wrong
                    .push(format!("{req}: TPE decides {d:?}, Cedar {want:?}"));
            }
            if z_decided && z_dec != Some(want_allow) {
                row.wrong
                    .push(format!("{req}: cedarz decides {z_dec:?}, Cedar {want:?}"));
            }
            row.n += 1;
            row.tpe_in.push(t_in);
            row.tpe.push(t_tpe);
            row.tpe_decided += resp.decision().is_some() as usize;
            row.residuals.push(resp.residual_policies().count() as f64);
            row.reauth.push(t_re);
            row.conv.push(t_conv);
            row.dec.push(t_dec);
            row.leaves
                .push(rd.leaves.as_ref().map_or(0, Vec::len) as f64);
            row.z_decided += z_decided as usize;
            row.full.push(t_full);
            match (resp.decision().is_some(), z_decided) {
                (true, false) => row.tpe_only += 1,
                (false, true) => row.z_only += 1,
                _ => {}
            }
            row.finish.push(t_fin);
        }
        println!(
            "{:11} {} {} {:>4} {:>5.1} {} | {} {} {:>4} {:>4.1}/{:<4} {} {} {:>3}/{:<3} {}",
            what,
            us(&row.tpe_in),
            us(&row.tpe),
            row.tpe_decided,
            row.residuals.mean(),
            us(&row.reauth),
            us(&row.conv),
            us(&row.dec),
            row.z_decided,
            row.leaves.mean(),
            row.leaves.max(),
            us(&row.full),
            us(&row.finish),
            row.tpe_only,
            row.z_only,
            row.wrong.len()
        );
        for w in row.wrong.iter().take(5) {
            println!("    WRONG {w}");
        }
    }
}
