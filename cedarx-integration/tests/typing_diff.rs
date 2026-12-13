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

//! The differential test of the typing cut: on each of the cases of `docs/DESIGN.md` §6
//! (`fixture::tested_cases`, with the cedar-benchmarking tasks of `$CEDAR_BENCHMARKING_CORPUS`, read
//! in place), the dump of `typePolicies` printed by `cedarc-dump --typing`
//! (`spec/Cli/CedarcDump.lean`) equals the dump of the Rust `type_policies` on the input read
//! from the `ValidationRequest` (`from_pb`) and from cedar-policy's AST (`from_ast`), and the
//! two give equal kernel inputs (`TInput`, templates and links included). Needs
//! `cedarc-dump` and `cedarx-template-check` built (`cd spec && lake build cedarc-dump
//! cedarx-template-check`), or their paths in `$CEDARC_DUMP` and `$CEDARX_TEMPLATE_CHECK`.

use cedarx_integration::fixture;
// Shared with `cedarc/tests/input.rs`.
#[path = "../../cedarc/tests/support/tinput_eq.rs"]
mod tinput_eq;

use std::process::Command;

use cedarc::{dump, from_ast, from_pb};
use cedarc_kernel::typing::type_policies;
use cedarx::cedar::validation_request;

/// The dump of `type_policies` on `inp`, or `input error: …` if the input does not convert.
fn rust_dump(inp: Result<cedarc::Input, cedarc::CompileError>) -> String {
    match inp {
        Ok(i) => dump::typing(&type_policies(&i.tinput.statics, &i.schema)),
        Err(e) => format!("input error: {e}\n"),
    }
}

#[test]
fn typing_agrees_with_lean() {
    let exe = fixture::require_lean_exe("CEDARC_DUMP", "cedarc-dump");
    let dir = std::env::temp_dir().join(format!("cedarc-typing-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut accepted, mut lines, mut bad) = (0, 0, 0, Vec::new());
    let mut tpl_inputs = 0;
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
        let out = Command::new(&exe)
            .arg("--typing")
            .arg(&path)
            .output()
            .expect("cedarc-dump");
        let lean = if out.status.success() {
            String::from_utf8(out.stdout).unwrap()
        } else {
            format!("lean error: {}\n", String::from_utf8_lossy(&out.stderr))
        };
        let (in_pb, in_ast) = (from_pb(&pb), from_ast(&f.policies, &f.schema));
        // The two entry points give equal kernel inputs, templates and links included.
        if let (Ok(x), Ok(y)) = (&in_pb, &in_ast) {
            if !tinput_eq::tinput_eq(&x.tinput, &y.tinput) {
                bad.push(format!(
                    "{}: the inputs from pb and from ast differ",
                    f.name
                ));
            }
            tpl_inputs += usize::from(!x.tinput.templates.is_empty());
        }
        let via_pb = rust_dump(in_pb);
        let via_ast = rust_dump(in_ast);
        let ok = lean.starts_with("ok\n");
        let agree = lean == via_pb && lean == via_ast;
        eprintln!(
            "{}: {} {}",
            f.name,
            if agree { "agree" } else { "DISAGREE" },
            if ok { "accepted" } else { "rejected" }
        );
        if !agree {
            bad.push(format!(
                "{}: lean {:?}, pb {:?}, ast {:?}",
                f.name,
                &lean[..lean.len().min(200)],
                &via_pb[..via_pb.len().min(200)],
                &via_ast[..via_ast.len().min(200)]
            ));
        }
        if ok {
            accepted += 1;
            lines += lean.lines().count() - 1;
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{n} cases ({tpl_inputs} with templates), {accepted} accepted ({lines} policies), {} disagree or fail",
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
