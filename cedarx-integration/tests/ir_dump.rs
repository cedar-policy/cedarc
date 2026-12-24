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

//! The reader of the IR dump (`support/ir_read.rs`) and `cedarc::encode_from_code`, on each
//! of the cases of `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the
//! cedar-benchmarking tasks of `$CEDAR_BENCHMARKING_CORPUS`, read in place) and both kinds: the
//! `--ir` output of `cedarc-dump` (`spec/Cli/CedarcDump.lean`), read into kernel `Code` and
//! printed by `cedarc::dump::ir`, is the same text, and `encode_from_code` on it returns an
//! compiled policy set. The comparison of the compiled policy set with the Lean `cedarc`'s is
//! `backend_diff.rs`. Needs `cedarc-dump` and `cedarx-template-check` built
//! (`cd spec && lake build cedarc-dump cedarx-template-check`), or their paths in
//! `$CEDARC_DUMP` and `$CEDARX_TEMPLATE_CHECK`.

use cedarx_integration::fixture;
mod support;

use std::process::Command;

use cedarc::{dump, encode_from_code, from_pb};
use cedarc_kernel::bytecode::Kind;
use cedarx::cedar::validation_request;
use support::ir_read::read_ir;

fn lean(exe: &std::path::Path, args: &[&str]) -> String {
    let out = Command::new(exe).args(args).output().expect("cedarc-dump");
    assert!(
        out.status.success(),
        "cedarc-dump {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn run() {
    let exe = fixture::require_lean_exe("CEDARC_DUMP", "cedarc-dump");
    let dir = std::env::temp_dir().join(format!("cedarc-ir-dump-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut typed, mut bad) = (0, 0, Vec::new());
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
        let schema = from_pb(&pb).expect("from_pb").schema;
        for (k, kind) in [("full", Kind::Full), ("decision", Kind::Decision)] {
            let text = lean(&exe, &["--ir", k, p]);
            let Some(ir) = read_ir(&text) else {
                eprintln!("{} {k}: typePolicies fails", f.name);
                continue;
            };
            typed += 1;
            let printed = dump::ir(ir.nres, &ir.policies, &ir.code);
            let mut res = Vec::new();
            if printed != text {
                let d = printed
                    .bytes()
                    .zip(text.bytes())
                    .position(|(a, b)| a != b)
                    .unwrap_or(0);
                res.push(format!("printed text differs at byte {d}"));
            }
            if let Err(e) = encode_from_code(&pb, &schema, kind, ir.nres, &ir.code, ir.policies) {
                res.push(format!("encode_from_code: {e}"));
            }
            eprintln!(
                "{} {k}: {}",
                f.name,
                if res.is_empty() { "ok" } else { "FAIL" }
            );
            if !res.is_empty() {
                bad.push(format!("{} {k}: {}", f.name, res.join("; ")));
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!("{n} cases, {typed} programs read, {} fail", bad.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert_eq!(
        n,
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
}

/// On a thread with a large stack: the reader, the printer and the kernel recurse on the
/// depth of the code.
#[test]
fn ir_dump_reads_back() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
