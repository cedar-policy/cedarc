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

//! The differential test of the compiled schema cut: on the schema of each of the
//! cases of `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the cedar-benchmarking tasks of
//! `$CEDAR_BENCHMARKING_CORPUS`, read in place), the compiled schema the Lean `cedarc --schema` writes
//! equals the bytes of `cedarc::compile_schema`, with the input read from the
//! `ValidationRequest` (`from_pb`) and from cedar-policy's AST (`from_ast`). When both fail, the
//! Lean message (after `cedarc: `) equals the Rust one. Needs `cedarc` built (`cd spec && lake
//! build cedarc`), or its path in `$CEDARC_LEAN`.

use cedarx_integration::fixture;

use std::process::Command;

use cedarc::{compile_schema, from_ast, from_pb};
use cedarx::cedar::validation_request;
use fixture::PbInputs;

/// The compiled schema of `cedarc --schema <pb> <out>`, with `pb` a protobuf `Schema`, or the
/// message it prints after `cedarc: `.
fn lean_schema(
    exe: &std::path::Path,
    pb: &std::path::Path,
    out: &std::path::Path,
) -> Result<Vec<u8>, String> {
    let o = Command::new(exe)
        .args(["--schema", pb.to_str().unwrap(), out.to_str().unwrap()])
        .output()
        .expect("Lean exe");
    if o.status.success() {
        Ok(std::fs::read(out).unwrap())
    } else {
        let e = String::from_utf8_lossy(&o.stderr);
        Err(e
            .trim_end()
            .strip_prefix("cedarc: ")
            .unwrap_or(&e)
            .to_string())
    }
}

/// `None` if `a` and `b` agree (equal bytes, or the same message), else the difference.
fn compare(a: &Result<Vec<u8>, String>, b: &Result<Vec<u8>, String>) -> Option<String> {
    match (a, b) {
        (Ok(x), Ok(y)) if x == y => None,
        (Ok(x), Ok(y)) => {
            let d = x
                .iter()
                .zip(y.iter())
                .position(|(p, q)| p != q)
                .unwrap_or(x.len().min(y.len()));
            Some(format!(
                "bytes differ at {d} (lean {} bytes, rust {})",
                x.len(),
                y.len()
            ))
        }
        (Err(x), Err(y)) if x == y => None,
        (Err(x), Err(y)) => Some(format!("messages differ: lean `{x}`, rust `{y}`")),
        (Ok(_), Err(e)) => Some(format!("rust fails: {e}")),
        (Err(e), Ok(_)) => Some(format!("lean fails: {e}")),
    }
}

#[test]
fn compiled_schema_agrees_with_lean() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dir = std::env::temp_dir().join(format!("cedarc-schema-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut same, mut fail, mut bad) = (0, 0, 0, Vec::new());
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
        let pbs = PbInputs::write(&dir, &i.to_string(), &f.schema, &f.policies).unwrap();
        let reference = lean_schema(&cedarc, &pbs.schema, &dir.join(format!("{i}.cesc")));
        let inputs = [
            ("pb", from_pb(&pb)),
            ("ast", from_ast(&f.policies, &f.schema)),
        ];
        for (src, inp) in &inputs {
            let rust = match inp {
                Err(e) => Err(format!("input error: {e}")),
                Ok(inp) => compile_schema(&inp.schema).map_err(|e| e.to_string()),
            };
            let res = compare(&reference, &rust);
            eprintln!(
                "{} {src}: {}",
                f.name,
                match (&res, reference.is_ok()) {
                    (None, true) => "identical",
                    (None, false) => "both fail",
                    _ => "DIFFER",
                }
            );
            match res {
                None if reference.is_ok() => same += 1,
                None => fail += 1,
                Some(r) => bad.push(format!("{} {src}: {r}", f.name)),
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{n} cases, {same} comparisons identical, {fail} both fail, {} differ",
        bad.len()
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert_eq!(
        n,
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
}
