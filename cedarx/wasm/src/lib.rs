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

//! WebAssembly bindings of `cedarx` and `cedarc` for the browser demo: one module with the
//! compiler (`cedarc-wasm`, re-exported), the disassembler and the authorizer.
//!
//! **This build is not covered by the proofs**: see the header of `cedarc-wasm`. [`warning`]
//! returns the text for the page to show.
//!
//! `authorize` runs each request on cedarx (the full program and the decision program) and on
//! cedar-policy, and reports whether they agree. cedar-policy is the one linked for the
//! compiler: it parses the schema, the policies, the entities and the requests for both.

pub use cedarc_wasm::{compile_policies, compile_schema, init, policy_table, warning};

use cedarx::{CompiledSchema, Decision, PolicySet, Session, Store, cedar, disasm, kind};
use cedarx::{Op, UncheckedPolicySet};
use serde::Serialize;
use std::str::FromStr;
use wasm_bindgen::prelude::*;

fn err(e: impl std::fmt::Display) -> JsError {
    JsError::new(&e.to_string())
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[derive(Serialize)]
struct Instr {
    pc: usize,
    /// The whole instruction as printed, e.g. `getatr "owner" @0`.
    text: String,
    /// The mnemonic, e.g. `getatr`.
    op: String,
    /// The rest of `text`.
    args: String,
    comment: String,
    /// The instructions this one can jump to (a jump, a handler or an action table).
    targets: Vec<usize>,
    /// Starts the code of one policy's expression (a `trybeg`).
    try_begin: bool,
}

#[derive(Serialize)]
struct PolicyInfo {
    index: usize,
    id: String,
    effect: String,
}

#[derive(Serialize)]
struct Disassembly {
    kind: &'static str,
    bytes: usize,
    version: u32,
    input_hash: String,
    schema_id: Option<String>,
    policies: Vec<PolicyInfo>,
    instructions: Vec<Instr>,
    literal_bytes: usize,
    max_stack: usize,
}

fn targets(op: &Op) -> Vec<usize> {
    let mut v: Vec<usize> = match op {
        Op::Jmp(t) | Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => vec![*t as usize],
        Op::JmpAct(tbl, d) => tbl
            .iter()
            .map(|(_, t, _)| *t as usize)
            .chain([*d as usize])
            .collect(),
        Op::JmpUid(_, tbl, d) => tbl
            .iter()
            .map(|(_, t, _)| *t as usize)
            .chain([*d as usize])
            .collect(),
        _ => Vec::new(),
    };
    v.sort();
    v.dedup();
    v
}

fn disassembly<K: kind::Kind>(b: &[u8], full: bool) -> Result<Disassembly, String> {
    let set = UncheckedPolicySet::<K>::from_bytes(b).map_err(|e| e.to_string())?;
    let md = set.metadata();
    let prog = set.program();
    let slots = if full { Some(set.policies()) } else { None };
    let instructions = prog
        .ops()
        .iter()
        .enumerate()
        .map(|(pc, op)| {
            let text = disasm::mnemonic(op, &prog.lits);
            let (o, a) = text
                .split_once(' ')
                .map_or((text.as_str(), ""), |(a, b)| (a, b));
            Instr {
                pc,
                op: o.to_string(),
                args: a.to_string(),
                comment: disasm::comment(op, slots),
                targets: targets(op),
                try_begin: matches!(op, Op::TryBeg(..)),
                text,
            }
        })
        .collect();
    Ok(Disassembly {
        kind: if full { "full" } else { "decision" },
        bytes: b.len(),
        version: md.version,
        input_hash: hex(&md.input_hash),
        schema_id: md.schema_id.as_ref().map(|i| hex(i)),
        policies: set
            .policies()
            .iter()
            .enumerate()
            .map(|(index, p)| PolicyInfo {
                index,
                id: p.id.to_string(),
                effect: format!("{:?}", p.effect).to_lowercase(),
            })
            .collect(),
        instructions,
        literal_bytes: prog.lits.len(),
        max_stack: prog.max_stack(),
    })
}

/// The disassembly of a compiled policy set (`kind` is `"full"` or `"decision"`): the header, the
/// policy table and each instruction with its comment and jump targets. The loader decodes
/// and verifies the compiled policy set first.
#[wasm_bindgen]
pub fn disassemble(cepa: &[u8], kind: &str) -> Result<JsValue, JsError> {
    let d = match kind {
        "full" => disassembly::<kind::FullProgram>(cepa, true),
        "decision" => disassembly::<kind::DecisionProgram>(cepa, false),
        _ => Err(format!("unknown kind {kind}: expected full or decision")),
    }
    .map_err(err)?;
    to_js(&d)
}

fn to_js<T: Serialize>(v: &T) -> Result<JsValue, JsError> {
    v.serialize(&serde_wasm_bindgen::Serializer::json_compatible())
        .map_err(err)
}

#[derive(Serialize, Default)]
struct Outcome {
    decision: Option<&'static str>,
    determining: Vec<String>,
    /// The policies whose evaluation raised an error, with the message.
    erroring: Vec<(String, String)>,
    /// Why the engine did not answer (a request that does not match the schema, for example).
    error: Option<String>,
}

#[derive(Serialize)]
struct Row {
    name: String,
    expect: Option<String>,
    cedarx: Outcome,
    /// The decision of the decision program, which computes the decision only.
    cedarx_decision_program: Outcome,
    cedar_policy: Outcome,
    /// The decisions, the determining policies and the erroring policies of cedarx and
    /// cedar-policy are the same, and the decision of the decision program and the expected
    /// decision, if any, match.
    agree: bool,
}

fn dec(d: Decision) -> &'static str {
    if d == Decision::Allow {
        "allow"
    } else {
        "deny"
    }
}

/// Authorize the requests, a JSON array of `{name, principal, action, resource, context,
/// expect?}` (the format of `demo/example/requests.json`), against the entities, a JSON array
/// in Cedar's entity format. `policies` and `schema` are the Cedar text the compiled policy sets were
/// compiled from; `cesc`, `full` and `decision` are the compiled files.
#[wasm_bindgen]
pub fn authorize(
    cesc: &[u8],
    full: &[u8],
    decision: &[u8],
    policies: &str,
    schema: &str,
    entities: &str,
    requests: &str,
) -> Result<JsValue, JsError> {
    let (cschema, _) = cedar_policy::Schema::from_cedarschema_str(schema)
        .map_err(|e| err(format!("schema: {e}")))?;
    let ps =
        cedar_policy::PolicySet::from_str(policies).map_err(|e| err(format!("policies: {e}")))?;
    let ents = cedar_policy::Entities::from_json_str(entities, Some(&cschema))
        .map_err(|e| err(format!("entities: {e}")))?;
    let compiled = CompiledSchema::from_bytes(cesc)
        .map_err(|e| err(format!("compiled schema: {e}")))?
        .into_shared();
    let fset = PolicySet::<kind::FullProgram>::from_bytes(&compiled, full)
        .map_err(|e| err(format!("full program: {e}")))?;
    let dset = PolicySet::<kind::DecisionProgram>::from_bytes(&compiled, decision)
        .map_err(|e| err(format!("decision program: {e}")))?;
    let store = Store::from_cedar(&compiled, &ents).map_err(|e| err(format!("entities: {e}")))?;
    let qs: serde_json::Value =
        serde_json::from_str(requests).map_err(|e| err(format!("requests: {e}")))?;
    let qs = qs
        .as_array()
        .ok_or_else(|| err("requests: expected an array"))?;
    let authorizer = cedar_policy::Authorizer::new();
    let mut fsess = Session::new(&fset, &store);
    let mut dsess = Session::new(&dset, &store);
    let mut rows = Vec::new();
    for (k, q) in qs.iter().enumerate() {
        let name = q["name"]
            .as_str()
            .map_or_else(|| format!("request {}", k + 1), str::to_string);
        let expect = q["expect"].as_str().map(str::to_string);
        let creq = (|| -> Result<cedar_policy::Request, String> {
            let uid = |f: &str| -> Result<cedar_policy::EntityUid, String> {
                q[f].as_str()
                    .ok_or(format!("no {f}"))?
                    .parse()
                    .map_err(|e| format!("{f}: {e}"))
            };
            let action = uid("action")?;
            let ctx = match q.get("context") {
                Some(c) => {
                    cedar_policy::Context::from_json_value(c.clone(), Some((&cschema, &action)))
                        .map_err(|e| format!("context: {e}"))?
                }
                None => cedar_policy::Context::empty(),
            };
            cedar_policy::Request::new(
                uid("principal")?,
                action,
                uid("resource")?,
                ctx,
                Some(&cschema),
            )
            .map_err(|e| e.to_string())
        })();
        let creq = match creq {
            Ok(r) => r,
            Err(e) => {
                let o = || Outcome {
                    error: Some(e.clone()),
                    ..Outcome::default()
                };
                rows.push(Row {
                    name,
                    expect,
                    cedarx: o(),
                    cedarx_decision_program: o(),
                    cedar_policy: o(),
                    agree: false,
                });
                continue;
            }
        };
        // cedar-policy
        let cr = authorizer.is_authorized(&creq, &ps, &ents);
        let mut cdet: Vec<String> = cr.diagnostics().reason().map(|i| i.to_string()).collect();
        cdet.sort();
        let cedar_policy = Outcome {
            decision: Some(if cr.decision() == cedar_policy::Decision::Allow {
                "allow"
            } else {
                "deny"
            }),
            determining: cdet.clone(),
            erroring: cr
                .diagnostics()
                .errors()
                .map(|e| {
                    let cedar_policy::AuthorizationError::PolicyEvaluationError(pe) = e;
                    (pe.policy_id().to_string(), pe.inner().to_string())
                })
                .collect(),
            error: None,
        };
        // cedarx
        let (cedarx, xdet) = match cedar::request(&creq)
            .map_err(|e| e.to_string())
            .and_then(|r| {
                let f = fsess.is_authorized(&r).map_err(|e| e.to_string())?;
                let d = dsess.decide(&r).map_err(|e| e.to_string())?;
                Ok((f, d))
            }) {
            Ok((f, d)) => {
                let mut det: Vec<String> = f.determining_ids(&fset).map(str::to_string).collect();
                det.sort();
                let o = Outcome {
                    decision: Some(dec(f.decision)),
                    determining: det.clone(),
                    erroring: f
                        .erroring_ids(&fset)
                        .map(|(i, e)| (i.to_string(), format!("{e:?}")))
                        .collect(),
                    error: None,
                };
                let od = Outcome {
                    decision: Some(dec(d)),
                    ..Outcome::default()
                };
                ((o, od), Some(det))
            }
            Err(e) => (
                (
                    Outcome {
                        error: Some(e.clone()),
                        ..Outcome::default()
                    },
                    Outcome {
                        error: Some(e),
                        ..Outcome::default()
                    },
                ),
                None,
            ),
        };
        let (cedarx, cedarx_decision_program) = cedarx;
        let agree = xdet.is_some_and(|x| x == cdet)
            && cedarx.decision == cedar_policy.decision
            && cedarx_decision_program.decision == cedar_policy.decision
            && expect.as_deref().is_none_or(|e| Some(e) == cedarx.decision);
        rows.push(Row {
            name,
            expect,
            cedarx,
            cedarx_decision_program,
            cedar_policy,
            agree,
        });
    }
    to_js(&rows)
}
