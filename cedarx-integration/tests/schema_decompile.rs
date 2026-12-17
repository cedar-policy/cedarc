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

//! `decompile_schema` (`spec/CedarcSpec/Exec/SchemaDecompile.lean`) on the cases of
//! `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the cedar-benchmarking tasks of
//! `$CEDAR_BENCHMARKING_CORPUS`, read in place), and on tables that are not those of a schema.
//!
//! - `decompile_inverts_compile`: for each case, the schema of `compile_schema`'s `.cesc`
//!   (`schema_of_cesc`) compiles to the same bytes, has the schema id `schema_id` computes,
//!   and the typing dump of the policies on it is that on the original schema
//!   (`decompileSchema_compileSchema`, `typePoliciesC_eq`).
//! - `malformed_tables`: an index out of range, a child that is not below its parent, a node
//!   of the wrong kind, a type nested deeper than `MAX_DEPTH`, and a `.cesc` whose id is not
//!   the hash of its tables are errors.

use cedarx_integration::fixture;

use cedarc::{dump, from_pb, schema_id, schema_of_cesc};
use cedarc_kernel::err::DecompileErr;
use cedarc_kernel::schema_check::{encode_schema, encode_tables};
use cedarc_kernel::schema_decompile::decompile_schema;
use cedarc_kernel::schema_tables::{ActionEntry, CompiledSchema, Eids, EntityEntry, Node};
use cedarc_kernel::types::Name;
use cedarc_kernel::typing::type_policies;
use cedarx::cedar::validation_request;
use sha2::{Digest, Sha256};
use std::rc::Rc;

#[test]
fn decompile_inverts_compile() {
    let (mut n, mut bad) = (0, Vec::new());
    for c in fixture::tested_cases(0) {
        let f = match c {
            Ok(f) => f,
            Err((name, e)) => {
                bad.push(format!("{name}: does not load: {e}"));
                continue;
            }
        };
        n += 1;
        let pb = validation_request(&f.schema, &f.policies).expect("ValidationRequest");
        let input = from_pb(&pb).expect("from_pb");
        let cesc = match cedarc::compile_schema(&input.schema) {
            Ok(b) => b,
            Err(e) => {
                bad.push(format!("{}: compile_schema: {e}", f.name));
                continue;
            }
        };
        let (schema, id) = match schema_of_cesc(&cesc) {
            Ok(r) => r,
            Err(e) => {
                bad.push(format!("{}: schema_of_cesc: {e}", f.name));
                continue;
            }
        };
        let mut errs = Vec::new();
        if id != schema_id(&input.schema) {
            errs.push("the schema id differs");
        }
        match cedarc::compile_schema(&schema) {
            Ok(b) if b == cesc => {}
            _ => errs.push("the decompiled schema compiles to other bytes"),
        }
        let want = dump::typing(&type_policies(&input.tinput.statics, &input.schema));
        let got = dump::typing(&type_policies(&input.tinput.statics, &schema));
        if want != got {
            errs.push("the typing differs");
        }
        eprintln!(
            "{}: {}",
            f.name,
            if errs.is_empty() {
                "ok".to_string()
            } else {
                errs.join(", ")
            }
        );
        if !errs.is_empty() {
            bad.push(format!("{}: {}", f.name, errs.join(", ")));
        }
    }
    eprintln!("{n} cases, {} failures", bad.len());
    assert_eq!(
        n,
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

fn name(s: &str) -> Name {
    Name {
        id: Rc::new(s.as_bytes().to_vec()),
        path: Rc::new(Vec::new()),
    }
}

/// Tables with the nodes `nodes`, one entity type `E` whose attribute record is node `attrs`.
fn tables(nodes: Vec<Node>, attrs: usize) -> CompiledSchema {
    CompiledSchema {
        nodes,
        ets: vec![EntityEntry {
            ety: name("E"),
            eids: Eids::Any,
            attrs,
            ancestors: Vec::new(),
            tags: None,
        }],
        acts: Vec::<ActionEntry>::new(),
    }
}

fn malformed(cs: &CompiledSchema) -> bool {
    matches!(decompile_schema(cs), Err(DecompileErr::Malformed))
}

#[test]
fn malformed_tables() {
    let field = |k: &str, i: usize| (k.as_bytes().to_vec(), true, i);
    // Well formed: node 1 is a record with a field of node 0.
    assert!(
        decompile_schema(&tables(
            vec![Node::Long, Node::Record(vec![field("a", 0)])],
            1
        ))
        .is_ok()
    );
    // The attribute node is out of range.
    assert!(malformed(&tables(vec![Node::Record(Vec::new())], 1)));
    // The attribute node is not a record.
    assert!(malformed(&tables(vec![Node::Long], 0)));
    // A field's node is not below the record (itself, or after it).
    assert!(malformed(&tables(
        vec![Node::Record(vec![field("a", 0)])],
        0
    )));
    assert!(malformed(&tables(
        vec![Node::Record(vec![field("a", 1)]), Node::Long],
        0
    )));
    // A set node whose element is not below it, and one out of range.
    assert!(malformed(&tables(
        vec![Node::Record(vec![field("a", 1)]), Node::Set(1)],
        0
    )));
    assert!(malformed(&tables(
        vec![Node::Long, Node::Record(vec![field("a", 2)])],
        1
    )));
    // An ancestor that is not an entity node.
    let mut cs = tables(vec![Node::Long, Node::Record(Vec::new())], 1);
    cs.ets[0].ancestors.push(0);
    assert!(malformed(&cs));
    // A `.cesc` whose id is not the hash of its tables, and one that does not decode.
    let schema = from_pb(
        &validation_request(
            &cedar_policy::Schema::from_cedarschema_str("entity User; entity Doc; action view appliesTo { principal: User, resource: Doc };")
                .unwrap()
                .0,
            &cedar_policy::PolicySet::new(),
        )
        .unwrap(),
    )
    .unwrap()
    .schema;
    let mut cesc = cedarc::compile_schema(&schema).unwrap();
    assert!(schema_of_cesc(&cesc).is_ok());
    cesc[8] ^= 1; // the first byte of the schema id
    assert!(matches!(schema_of_cesc(&cesc), Err(e) if e.to_string().contains("not the SHA-256")));
    assert!(schema_of_cesc(&cesc[..12]).is_err());
    // A chain of set nodes deeper than `MAX_DEPTH` with the right id is an error, not a stack overflow.
    let mut cs = tables(vec![Node::Long], 0);
    for i in 0..1100 {
        cs.nodes.push(Node::Set(i));
    }
    cs.nodes.push(Node::Record(vec![field("a", 1100)]));
    cs.ets[0].attrs = 1101;
    let id = Sha256::digest(encode_tables(Vec::new(), &cs).ok().unwrap()).to_vec();
    let deep = encode_schema(&id, &cs).ok().unwrap();
    assert!(matches!(schema_of_cesc(&deep), Err(e) if e.to_string().contains("nested too deeply")));
}
