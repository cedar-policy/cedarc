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

//! The compiled-schema decoder on the compiled schemas the Lean `cedarc --schema`
//! writes for the cases of `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the
//! cedar-benchmarking tasks of `$CEDAR_BENCHMARKING_CORPUS`, read in place): the kernel's
//! `decode_schema` accepts each, the schema id is the one `cedarc-dump --schema-id` prints and
//! the one `cedarc::schema_id` computes, the entity types and actions are those of the schema
//! in its order, every action uid is valid (`uid_valid_in`), and a trailing byte is rejected. Needs `cedarc` and `cedarc-dump`
//! built (`cd spec && lake build cedarc cedarc-dump`), or their paths in `$CEDARC_LEAN` and
//! `$CEDARC_DUMP`.

use cedarx_integration::fixture;
mod support;

use std::process::Command;

use cedarc::{from_pb, schema_id};
use cedarc_kernel::eq::{name_eq, uid_eq};
use cedarc_kernel::err::ReadErr;
use cedarc_kernel::schema_decode::{decode_schema, uid_valid_in};
use cedarx::cedar::validation_request;
use fixture::PbInputs;
use support::ir_read::read_schema_id;

fn lean(exe: &std::path::Path, args: &[impl AsRef<std::ffi::OsStr>]) -> Vec<u8> {
    let out = Command::new(exe).args(args).output().expect("Lean exe");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

#[test]
fn lean_schemas_decode() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dump = fixture::require_lean_exe("CEDARC_DUMP", "cedarc-dump");
    let dir = std::env::temp_dir().join(format!("cedarc-schema-decode-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut bad) = (0, Vec::new());
    for (i, c) in fixture::tested_cases(0).into_iter().enumerate() {
        let f = match c {
            Ok(f) => f,
            Err((name, e)) => {
                bad.push(format!("{name}: does not load: {e}"));
                continue;
            }
        };
        n += 1;
        let pb = validation_request(&f.schema, &f.policies).expect("ValidationRequest");
        let path = dir.join(format!("{i}.pb"));
        std::fs::write(&path, &pb).unwrap();
        let p = path.to_str().unwrap();
        let pbs = PbInputs::write(&dir, &i.to_string(), &f.schema, &f.policies).unwrap();
        let out = dir.join(format!("{i}.cesc"));
        lean(&cedarc, &pbs.args("schema", &out));
        let mut b = std::fs::read(&out).unwrap();
        let sid = read_schema_id(&String::from_utf8(lean(&dump, &["--schema-id", p])).unwrap());
        let schema = from_pb(&pb).expect("from_pb").schema;
        let mut errs = Vec::new();
        if schema_id(&schema) != sid {
            errs.push("cedarc::schema_id differs".into());
        }
        match decode_schema(&b) {
            Err(_) => errs.push("decode_schema fails".to_string()),
            Ok((id, cs)) => {
                if id != sid {
                    errs.push("schema id differs".into());
                }
                if cs.ets.len() != schema.ets.len()
                    || cs
                        .ets
                        .iter()
                        .zip(&schema.ets)
                        .any(|(a, b)| !name_eq(&a.ety, &b.ty))
                {
                    errs.push("entity types differ".into());
                }
                if cs.acts.len() != schema.acts.len()
                    || cs
                        .acts
                        .iter()
                        .zip(&schema.acts)
                        .any(|(a, b)| !uid_eq(&a.uid, &b.uid))
                {
                    errs.push("actions differ".into());
                }
                if !schema.acts.iter().all(|a| uid_valid_in(&cs, &a.uid)) {
                    errs.push("an action uid is not valid".into());
                }
            }
        }
        let len = b.len();
        b.push(0);
        if !matches!(decode_schema(&b), Err(ReadErr::Trailing(1, p)) if p == len) {
            errs.push("a trailing byte is accepted".into());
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
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!("{n} cases, {} failures", bad.len());
    assert_eq!(
        n,
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
