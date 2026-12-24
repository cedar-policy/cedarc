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

//! The differential test of the assembler and encoder cut: on each of the cases of
//! `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the cedar-benchmarking tasks of
//! `$CEDAR_BENCHMARKING_CORPUS`, read in place) without templates, and both kinds, the compiled policy set the
//! Lean `cedarc` writes for the full or the decision program equals the bytes of `cedarc::encode_from_code` on
//! the code of `cedarc-dump --ir` (read by `support/ir_read.rs`). Cases with templates are
//! compared in `template_diff.rs`. Needs `cedarc`, `cedarc-dump` and `cedarx-template-check` built (`cd spec
//! && lake build cedarc cedarc-dump cedarx-template-check`), or their paths in `$CEDARC_LEAN`,
//! `$CEDARC_DUMP` and `$CEDARX_TEMPLATE_CHECK`.

use cedarx_integration::fixture;
mod support;

use std::process::Command;

use cedarc::{encode_from_code, from_pb};
use cedarc_kernel::bytecode::Kind;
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

fn run() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dump = fixture::require_lean_exe("CEDARC_DUMP", "cedarc-dump");
    let dir = std::env::temp_dir().join(format!("cedarc-backend-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut tpl, mut same, mut bad) = (0, 0, 0, Vec::new());
    for (i, c) in fixture::tested_cases(0).into_iter().enumerate() {
        let f = match c {
            Ok(f) => f,
            Err((name, e)) => {
                bad.push(format!("{name}: does not load: {e}"));
                continue;
            }
        };
        n += 1;
        if f.policies.templates().next().is_some() {
            tpl += 1;
            eprintln!("{}: templates, skipped", f.name);
            continue;
        }
        let pb = validation_request(&f.schema, &f.policies).expect("ValidationRequest");
        let path = dir.join(format!("{i}.pb"));
        std::fs::write(&path, &pb).unwrap();
        let p = path.to_str().unwrap();
        let out = dir.join(format!("{i}.cepa"));
        let inp = PbInputs::write(&dir, &i.to_string(), &f.schema, &f.policies).unwrap();
        let schema = from_pb(&pb).expect("from_pb").schema;
        for (k, kind) in [("full", Kind::Full), ("decision", Kind::Decision)] {
            let lean_bytes =
                lean(&cedarc, &inp.args(k, &out)).map(|_| std::fs::read(&out).unwrap());
            let text = String::from_utf8(lean(&dump, &["--ir", k, p]).unwrap()).unwrap();
            let rust_bytes = match read_ir(&text) {
                None => Err("typePolicies fails".to_string()),
                Some(ir) => encode_from_code(
                    &inp.policies_bytes,
                    &schema,
                    kind,
                    ir.nres,
                    &ir.code,
                    ir.policies,
                )
                .map_err(|e| e.to_string()),
            };
            let res = match (&lean_bytes, &rust_bytes) {
                (Ok(a), Ok(b)) if a == b => None,
                (Ok(a), Ok(b)) => {
                    let d = a
                        .iter()
                        .zip(b.iter())
                        .position(|(x, y)| x != y)
                        .unwrap_or(a.len().min(b.len()));
                    Some(format!(
                        "bytes differ at {d} (lean {} bytes, rust {})",
                        a.len(),
                        b.len()
                    ))
                }
                (Err(_), Err(_)) => None,
                (Ok(_), Err(e)) => Some(format!("rust fails: {e}")),
                (Err(e), Ok(_)) => Some(format!("lean fails: {}", e.trim())),
            };
            let both_ok = lean_bytes.is_ok() && rust_bytes.is_ok();
            eprintln!(
                "{} {k}: {}",
                f.name,
                match (&res, both_ok) {
                    (None, true) => "identical",
                    (None, false) => "both fail",
                    _ => "DIFFER",
                }
            );
            match res {
                None if both_ok => same += 1,
                None => {}
                Some(r) => bad.push(format!("{} {k}: {r}", f.name)),
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{n} cases, {tpl} with templates skipped, {same} artifacts identical, {} differ",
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
fn backend_agrees_with_lean() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
