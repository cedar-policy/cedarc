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

//! The differential test of the code construction cut: on each of the cases of
//! `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the cedar-benchmarking tasks of
//! `$CEDAR_BENCHMARKING_CORPUS`, read in place), both kinds, and the input read from the
//! `ValidationRequest` (`from_pb`) and from cedar-policy's AST (`from_ast`):
//! - without templates, the compiled policy set the Lean `cedarc --full|--decision` writes equals the
//!   bytes of `cedarc::compile_policy_set_encoded`, with the schema id of `cedarc::schema_id`;
//! - with templates, the encoding of the Rust `compile_policy_set` of the static policies
//!   equals the encoding of the code `cedarc-dump --ir` prints for them (read by
//!   `support/ir_read.rs`, encoded by `cedarc::encode_from_code`), the same metadata in both.
//!   The templates themselves are compared in `template_diff.rs`.
//!
//! Needs `cedarc`, `cedarc-dump` and `cedarx-template-check` built (`cd spec && lake build
//! cedarc cedarc-dump cedarx-template-check`), or their paths in `$CEDARC_LEAN`, `$CEDARC_DUMP` and
//! `$CEDARX_TEMPLATE_CHECK`.

use cedarx_integration::fixture;
mod support;

use std::process::Command;

use cedarc::{Input, compile_policy_set_encoded, encode_from_code, from_ast, from_pb, metadata};
use cedarc_kernel::authorizer::compile_policy_set;
use cedarc_kernel::bytecode::{Kind, Metadata};
use cedarc_kernel::full_path::Mode;
use cedarc_kernel::wire::encode_policy_set;
use cedarx::cedar::validation_request;
use fixture::PbInputs;
use support::ir_read::read_ir;

/// The output of `exe args`, or its standard error if it fails.
fn lean(exe: &std::path::Path, args: &[impl AsRef<std::ffi::OsStr>]) -> Result<Vec<u8>, String> {
    let out = Command::new(exe).args(args).output().expect("Lean exe");
    if out.status.success() {
        Ok(out.stdout)
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

/// `None` if `a` and `b` agree (equal bytes, or both fail), else the difference.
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
        (Err(_), Err(_)) => None,
        (Ok(_), Err(e)) => Some(format!("rust fails: {e}")),
        (Err(e), Ok(_)) => Some(format!("lean fails: {}", e.trim())),
    }
}

/// `Kind::Full` if `full`, else `Kind::Decision` (`Kind` is not `Copy`).
fn kind_of(full: bool) -> Kind {
    if full { Kind::Full } else { Kind::Decision }
}

/// The encoding of the Rust `compile_policy_set` of the static policies of `inp`.
fn statics_bytes(inp: &Input, kind: Kind, md: &Metadata) -> Result<Vec<u8>, String> {
    let cps = compile_policy_set(&inp.tinput.statics, &inp.schema, kind, &Mode::Dispatch)
        .map_err(|e| cedarc::error::set(&e, &inp.tinput.statics, &inp.schema))?;
    encode_policy_set(md, &cps).map_err(|e| cedarc::error::wire(&e))
}

fn run() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dump = fixture::require_lean_exe("CEDARC_DUMP", "cedarc-dump");
    let dir = std::env::temp_dir().join(format!("cedarc-static-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut tpl, mut same, mut fail, mut bad) = (0, 0, 0, 0, Vec::new());
    for (i, c) in fixture::tested_cases(0).into_iter().enumerate() {
        let f = match c {
            Ok(f) => f,
            Err((name, e)) => {
                bad.push(format!("{name}: does not load: {e}"));
                continue;
            }
        };
        n += 1;
        let has_tpl = f.policies.templates().next().is_some();
        if has_tpl {
            tpl += 1;
        }
        let pb = validation_request(&f.schema, &f.policies).expect("ValidationRequest");
        let path = dir.join(format!("{i}.pb"));
        std::fs::write(&path, &pb).unwrap();
        let p = path.to_str().unwrap();
        let out = dir.join(format!("{i}.cepa"));
        let inp = PbInputs::write(&dir, &i.to_string(), &f.schema, &f.policies).unwrap();
        let schema = from_pb(&pb).expect("from_pb").schema;
        let md = metadata(&inp.policies_bytes, &schema, Vec::new());
        let inputs = [
            ("pb", from_pb(&pb)),
            ("ast", from_ast(&f.policies, &f.schema)),
        ];
        for (k, full) in [("full", true), ("decision", false)] {
            let t = std::time::Instant::now();
            let reference = if has_tpl {
                let text = String::from_utf8(lean(&dump, &["--ir", k, p]).unwrap()).unwrap();
                match read_ir(&text) {
                    None => Err("typePolicies fails".to_string()),
                    Some(ir) => encode_from_code(
                        &inp.policies_bytes,
                        &schema,
                        kind_of(full),
                        ir.nres,
                        &ir.code,
                        ir.policies,
                    )
                    .map_err(|e| e.to_string()),
                }
            } else {
                lean(&cedarc, &inp.args(k, &out)).map(|_| std::fs::read(&out).unwrap())
            };
            let lean_ms = t.elapsed().as_millis();
            for (src, inp) in &inputs {
                let t = std::time::Instant::now();
                let rust = match inp {
                    Err(e) => Err(format!("input error: {e}")),
                    Ok(inp) if has_tpl => statics_bytes(inp, kind_of(full), &md),
                    Ok(inp) => compile_policy_set_encoded(inp, kind_of(full), &md)
                        .map_err(|e| e.to_string()),
                };
                let ms = t.elapsed().as_millis();
                let res = compare(&reference, &rust);
                let both_ok = reference.is_ok() && rust.is_ok();
                eprintln!(
                    "{} {k} {src}{}: {} (lean {lean_ms} ms, rust {ms} ms)",
                    f.name,
                    if has_tpl { " (statics)" } else { "" },
                    match (&res, both_ok) {
                        (None, true) => "identical",
                        (None, false) => "both fail",
                        _ => "DIFFER",
                    }
                );
                match res {
                    None if both_ok => same += 1,
                    None => fail += 1,
                    Some(r) => bad.push(format!("{} {k} {src}: {r}", f.name)),
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{n} cases ({tpl} with templates, statics only), {same} comparisons identical, {fail} both fail, {} differ",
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

/// On a thread with a large stack: the reader and the kernel recurse on the depth of the code.
#[test]
fn static_pipeline_agrees_with_lean() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
