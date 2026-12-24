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

//! What the tests that check cedarz against cedarx share: compiling a
//! fixture with `cedarc`, cedarx's result slots on a concrete request, and
//! the check of a run's leaves on the concrete input
//! (docs/symbolic-vm-design.md §10).

#![allow(dead_code)]

use cedarx::{Decision, LoadedRequest, PolicyResult, Vm, cedar, kind};
use cedarx_integration::{compile_bytes, compile_schema_bytes};
use cedarx_kernel::exec::err_status;
use cedarx_kernel::{Cell, TAG_INT};
use cedarz::eval::holding;
use cedarz::{Concrete, Index, PInput, PolicySet, Run, SOut};

/// A fixture compiled for cedarx and cedarz, to both kinds of program.
pub struct Compiled {
    pub xset: cedarx::UncheckedPolicySet,
    pub xdset: cedarx::UncheckedPolicySet<kind::DecisionProgram>,
    pub zset: PolicySet,
    pub zdset: PolicySet<kind::DecisionProgram>,
    /// The compiled schema (`cedarc --schema`).
    pub cesc: Vec<u8>,
    pub store: cedarx::UncheckedStore,
    pub ents: Vec<cedarx::Entity>,
    /// The store passes the checks of the compiled schema.
    pub schema_ok: bool,
}

pub fn compile(
    schema: &cedar_policy::Schema,
    policies: &cedar_policy::PolicySet,
    es: &cedar_policy::Entities,
) -> Result<Compiled, String> {
    let bytes =
        compile_bytes::<kind::FullProgram>(schema, policies).map_err(|e| format!("{e:?}"))?;
    let dbytes =
        compile_bytes::<kind::DecisionProgram>(schema, policies).map_err(|e| format!("{e:?}"))?;
    let cesc = compile_schema_bytes(schema).map_err(|e| format!("{e:?}"))?;
    let store = cedar::store(es).map_err(|e| format!("{e:?}"))?;
    let schema_ok = cedarx::CompiledSchema::from_bytes(&cesc)
        .map_err(|e| format!("{e:?}"))?
        .check_store(&store)
        .is_ok();
    Ok(Compiled {
        xset: cedarx::UncheckedPolicySet::from_bytes(&bytes).map_err(|e| format!("{e:?}"))?,
        xdset: cedarx::UncheckedPolicySet::from_bytes(&dbytes).map_err(|e| format!("{e:?}"))?,
        zset: PolicySet::from_bytes(&bytes).map_err(|e| format!("{e:?}"))?,
        zdset: PolicySet::from_bytes(&dbytes).map_err(|e| format!("{e:?}"))?,
        cesc,
        store,
        ents: es.iter().map(|e| cedar::entity(e).unwrap()).collect(),
        schema_ok,
    })
}

fn status(r: PolicyResult) -> u8 {
    match r {
        PolicyResult::Bool(b) => b as u8,
        PolicyResult::Error(e) => err_status(e),
    }
}

impl Compiled {
    /// cedarx's result slots on `r`: of the decision program (1 for allow),
    /// and of the full program (the status of each policy).
    pub fn slots(&self, vm: &mut Vm, r: &cedarx::Request) -> (Vec<u8>, Vec<u8>) {
        let pk = LoadedRequest::new(r).unwrap();
        let allow = self.xdset.decide(vm, &self.store, &pk).unwrap() == Decision::Allow;
        let full = (0..self.xset.policies().len() as u32)
            .map(|i| status(self.xset.evaluate(vm, &self.store, &pk, i).unwrap()))
            .collect();
        (vec![allow as u8], full)
    }
}

/// The leaves of `run` that hold on the concrete input (1-based), or what is
/// wrong: a leaf that holds with other slots than `want`, or none.
pub fn check_leaves<I: Index>(
    run: &Run<I>,
    li: &Vec<u8>,
    input: &PInput<I>,
    conc: &Concrete,
    sigma: &[Cell],
    want: &[u8],
) -> Result<Vec<usize>, String> {
    let held = holding(run, input.segment(), li, conc, sigma)
        .ok_or(format!("no leaves (oom {}, full {})", run.oom, run.full))?;
    let want: Vec<Option<u8>> = want.iter().map(|&b| Some(b)).collect();
    let mut out = Vec::new();
    for (i, res) in held {
        let Some(res) = res else {
            return Err(format!("leaf [{}] holds and ends without haltpg", i + 1));
        };
        let got: Vec<Option<u8>> = res
            .iter()
            .map(|c| (c.tag == TAG_INT).then_some(c.pay as u8))
            .collect();
        if got != want {
            return Err(format!(
                "leaf [{}] holds with slots {got:?}, cedarx gives {want:?}",
                i + 1
            ));
        }
        out.push(i + 1);
    }
    if out.is_empty() {
        return Err("no leaf holds".to_string());
    }
    Ok(out)
}

/// The leaves of a run, as ids: the guard, and the outcome.
fn leaf_ids<I>(run: &Run<I>) -> Option<Vec<(u32, String)>> {
    run.leaves.as_ref().map(|ls| {
        ls.iter()
            .map(|l| {
                let o = match &l.out {
                    SOut::Done(r) => format!("done {r:?}"),
                    SOut::Err(e) => format!("err {e:?}"),
                    SOut::Ok(v) => format!("ok {v}"),
                };
                (l.guard, o)
            })
            .collect()
    })
}

/// Two runs on the same input with different indexes give the same leaves,
/// and the same number of terms.
pub fn same_runs<I, J>(f: &Run<I>, m: &Run<J>) -> Result<(), String> {
    if leaf_ids(f) != leaf_ids(m) {
        return Err(format!(
            "the leaves differ: {:?} / {:?}",
            leaf_ids(f),
            leaf_ids(m)
        ));
    }
    if f.terms.nodes.len() != m.terms.nodes.len() {
        return Err(format!(
            "the terms differ: {} / {}",
            f.terms.nodes.len(),
            m.terms.nodes.len()
        ));
    }
    Ok(())
}
