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

//! The reads the VM answers from the compiled schema's tables
//! (docs/symbolic-vm-design.md §2.1): `in` a type that is not an allowed
//! ancestor type, `has` a required or an undeclared attribute, `hasTag` on a
//! type without tags, and the reads of a required attribute.
//!
//! The schema has two principal types, so `cedarc` cannot decide these
//! reads from the types alone and the VM sees them. For each concrete
//! principal (each entity, and one that does not exist, of each type), the
//! VM runs with the principal as a UID of known type and unknown eid, and
//! with the principal unlisted in an open store. Each run is checked against
//! cedarx as `tests/differential.rs` does. The policy `!(principal has
//! manager)` decides on `has` of an optional attribute alone, so a wrong
//! answer for an optional attribute changes its slot.

mod common;

use cedarx::{Vm, cedar};
use cedarx_kernel::exec::addr_of;
use cedarz::{FastIndex, PInput, run_decision, uid_key_bytes};

use common::{check_leaves, compile};

type F = FastIndex;

const SCHEMA: &str = r#"
entity Group;
entity User in [Group] { name: String, manager?: User } tags String;
entity Bot;
entity Doc;
action read appliesTo { principal: [User, Bot], resource: [Doc] };
"#;

const POLICIES: &str = r#"
permit (principal in Group::"g", action == Action::"read", resource);
forbid (principal, action == Action::"read", resource) when { !(principal has manager) };
permit (principal, action == Action::"read", resource)
  when { principal has name && principal.name == "a" };
permit (principal, action == Action::"read", resource) when { principal.hasTag("x") };
"#;

const ENTITIES: &str = r#"[
  {"uid": {"type": "Group", "id": "g"}, "attrs": {}, "parents": []},
  {"uid": {"type": "User", "id": "a"}, "attrs": {"name": "a", "manager": {"__entity": {"type": "User", "id": "b"}}},
   "parents": [{"type": "Group", "id": "g"}], "tags": {"x": "1"}},
  {"uid": {"type": "User", "id": "b"}, "attrs": {"name": "b"}, "parents": []},
  {"uid": {"type": "Bot", "id": "r"}, "attrs": {}, "parents": []},
  {"uid": {"type": "Doc", "id": "d"}, "attrs": {}, "parents": []}
]"#;

#[test]
fn schema_facts() {
    let (schema, _) = cedar_policy::Schema::from_cedarschema_str(SCHEMA).unwrap();
    let policies: cedar_policy::PolicySet = POLICIES.parse().unwrap();
    let es = cedar_policy::Entities::from_json_str(ENTITIES, Some(&schema)).unwrap();
    let c = compile(&schema, &policies, &es).unwrap();
    assert!(
        c.schema_ok,
        "the store passes the checks of the compiled schema"
    );
    let mut vm = Vm::new();
    let mut failures = Vec::new();
    let mut gained = Vec::new();
    for (ty, id) in [
        ("User", "a"),
        ("User", "b"),
        ("User", "ghost"),
        ("Bot", "r"),
        ("Bot", "ghost"),
    ] {
        let req = cedar_policy::Request::new(
            format!(r#"{ty}::"{id}""#).parse().unwrap(),
            r#"Action::"read""#.parse().unwrap(),
            r#"Doc::"d""#.parse().unwrap(),
            cedar_policy::Context::empty(),
            Some(&schema),
        )
        .unwrap();
        let r = cedar::request(&req).unwrap();
        let (want_dec, want_full) = c.slots(&mut vm, &r);
        let mut dec_by = [false; 2];
        for (variant, with_schema) in [("uidh", false), ("uidh", true), ("unlisted", true)] {
            let (mut input, conc) = PInput::<F>::concrete(&c.ents, &r).unwrap();
            let sigma = if variant == "uidh" {
                let c = input.cell(input.request().principal).unwrap();
                let pty = input.segs().uid_ty(addr_of(c));
                let mut q = input.request();
                q.principal = input.uidh_encoded(pty);
                *input.request_mut() = q;
                vec![c]
            } else {
                let key = uid_key_bytes(&r.principal);
                let kept = input
                    .store()
                    .ents
                    .iter()
                    .filter(|e| e.key != key)
                    .cloned()
                    .collect();
                input.set_entities(kept);
                input.store_mut().is_open = true;
                Vec::new()
            };
            if with_schema {
                input.set_schema(&c.zdset, &c.cesc).unwrap();
            }
            let rd = c.zdset.decide(&input);
            let rf = c.zset.full(&input);
            for (what, run, li, want) in [
                ("decision", &rd, &c.zdset.program().lits, &want_dec[..]),
                ("full", &rf, &c.zset.program().lits, &want_full[..]),
            ] {
                if let Err(m) = check_leaves(run, li, &input, &conc, &sigma, want) {
                    failures.push(format!(
                        "{ty}::{id} {variant} schema={with_schema} {what}: {m}"
                    ));
                }
            }
            if variant == "uidh" {
                dec_by[with_schema as usize] = run_decision(&rd).is_some();
            }
        }
        if dec_by[1] && !dec_by[0] {
            gained.push(format!("{ty}::{id}"));
        }
    }
    for f in &failures {
        eprintln!("FAIL {f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
    // With a Bot principal of unknown eid, the schema decides `in Group`,
    // `has manager`, `has name` and `hasTag`: the decision does not depend
    // on the eid. Without the schema, it does.
    assert!(
        gained.iter().any(|g| g.starts_with("Bot::")),
        "the schema decided no run that was undecided without it: {gained:?}"
    );
}

/// The `.cesc` of another schema is rejected: the schema id in its header is not the one in the
/// header of the compiled policy set.
#[test]
fn schema_of_another_artifact_is_rejected() {
    let (schema, _) = cedar_policy::Schema::from_cedarschema_str(SCHEMA).unwrap();
    let (other, _) =
        cedar_policy::Schema::from_cedarschema_str(&format!("{SCHEMA}\nentity Extra;")).unwrap();
    let policies: cedar_policy::PolicySet = POLICIES.parse().unwrap();
    let es = cedar_policy::Entities::from_json_str(ENTITIES, Some(&schema)).unwrap();
    let c = compile(&schema, &policies, &es).unwrap();
    let o = compile(&other, &policies, &cedar_policy::Entities::empty()).unwrap();
    let mut input = PInput::<F>::new();
    assert!(input.set_schema(&c.zdset, &c.cesc).is_ok());
    assert_eq!(
        input.set_schema(&c.zdset, &o.cesc),
        Err(cedarz::SchemaSetError::SchemaMismatch)
    );
    assert!(matches!(
        input.set_schema(&c.zdset, &c.cesc[..12]),
        Err(cedarz::SchemaSetError::Decode(_))
    ));
}
