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

//! The differential test of the templates, links and relink cut, on the cases of `docs/DESIGN.md`
//! §6 with templates (`fixture::tested_cases`, with the cedar-benchmarking tasks of
//! `$CEDAR_BENCHMARKING_CORPUS` and the use cases of `$CEDAR_EXAMPLES`, read in place:
//! `tax_preparer`, `hotel_chains/templated`, `sales_orgs/templated`). The cases without templates
//! are compared on whole compiled policy sets by `static_diff.rs`; this test loads all of them and
//! checks that 3 have templates.
//!
//! - `compile`: for the set of the case and for its base (the set without the second half of
//!   its links, as `cedarx/tests/relink.rs` builds it), both kinds and both inputs (`from_pb`,
//!   `from_ast`): the compiled policy set of the Lean `cedarc` (`--full`, `--decision`) against
//!   `cedarc::compile_policy_set_encoded`, with the schema id of `cedarc::schema_id`.
//! - `relink`, with the compiled policy set of the Lean compiler for the base and the compiled
//!   schema of the Lean `cedarc --schema`: the Lean `cedarc relink` against `cedarc::relink` on the
//!   inputs of `cedarx/tests/relink.rs`: its random sequences (6 relinks per kind, each on the Lean
//!   output of the step before), each candidate link of `fixture::link_candidates` added alone
//!   (full kind, as there), and its error cases (both kinds). Equal bytes, or equal messages.
//!
//! Needs `cedarc` and `cedarx-template-check` built (`cd spec && lake build cedarc
//! cedarx-template-check`), or their paths in `$CEDARC_LEAN` and `$CEDARX_TEMPLATE_CHECK`.

use cedarx_integration::{compile_schema_bytes, fixture};
#[path = "support/relink_cases.rs"]
mod relink_cases;

use std::path::Path;
use std::str::FromStr;

use cedar_policy::{PolicySet, Schema};
use cedarc::{RelinkError, compile_policy_set_encoded, from_ast, from_pb, metadata, relink};
use cedarc_kernel::bytecode::Kind;
use cedarx::cedar::validation_request;
use fixture::PbInputs;
use relink_cases::{base_of, candidates, compare, errors, exe_relink, fresh, run_exe, sequence};

const KINDS: [&str; 2] = ["full", "decision"];

/// `Kind::Full` for `"full"`, else `Kind::Decision`.
fn kind_of(k: &str) -> Kind {
    if k == "full" {
        Kind::Full
    } else {
        Kind::Decision
    }
}

/// The compiled policy sets of `ps` written by the Lean and the Rust `cedarc`, both kinds, both
/// inputs; those of the Lean `cedarc`.
fn compile_both(
    cedarc: &Path,
    dir: &Path,
    schema: &Schema,
    ps: &PolicySet,
    bad: &mut Vec<String>,
    same: &mut usize,
) -> [Vec<u8>; 2] {
    let pb = validation_request(schema, ps).expect("ValidationRequest");
    let stem = fresh(dir, "in");
    let pbs = PbInputs::write(dir, stem.file_name().unwrap().to_str().unwrap(), schema, ps)
        .expect("protobuf inputs");
    let md = metadata(
        &pbs.policies_bytes,
        &from_pb(&pb).expect("from_pb").schema,
        Vec::new(),
    );
    let inputs = [("pb", from_pb(&pb)), ("ast", from_ast(ps, schema))];
    let mut arts = [Vec::new(), Vec::new()];
    for (j, k) in KINDS.iter().enumerate() {
        let out = fresh(dir, "cepa");
        let args = pbs.args(k, &out);
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let reference = run_exe(cedarc, &args).map(|_| std::fs::read(&out).unwrap());
        for (src, inp) in &inputs {
            let rust = match inp {
                Err(e) => Err(format!("input error: {e}")),
                Ok(inp) => {
                    compile_policy_set_encoded(inp, kind_of(k), &md).map_err(|e| e.to_string())
                }
            };
            match compare(&reference, &rust) {
                None if reference.is_ok() => *same += 1,
                None => bad.push(format!("{k} {src}: both fail")),
                Some(r) => bad.push(format!("{k} {src}: {r}")),
            }
        }
        arts[j] = reference.expect("Lean cedarc");
    }
    pbs.remove();
    arts
}

/// `cedarc::relink`, its errors in the text the Lean `cedarc relink` prints.
fn rust_relink(art: &[u8], cesc: &[u8], lpb: &[u8], rm: &[&str]) -> Result<Vec<u8>, String> {
    relink(art, cesc, lpb, rm).map_err(|e| match e {
        RelinkError::Parse(e) => format!("cedarc: cannot parse <links.pb>: {e}"),
        RelinkError::Static(id) => format!("cedarc: <links.pb>: {id} is a static policy"),
        RelinkError::Relink(e) => format!("cedarc: {e}"),
    })
}

fn run() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dir = std::env::temp_dir().join(format!("cedarc-template-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (other_schema, _) =
        Schema::from_cedarschema_str("entity U; action a appliesTo { principal: U, resource: U };")
            .unwrap();
    let other_cesc = compile_schema_bytes(&other_schema).unwrap();
    let plain = PolicySet::from_str("permit(principal, action, resource);").unwrap();
    let lean = |a: &[u8], s: &[u8], l: &[u8], rm: &[&str]| exe_relink(&cedarc, &dir, a, s, l, rm);
    let (mut n, mut nt, mut same, mut steps, mut acc, mut rej, mut nerr) = (0, 0, 0, 0, 0, 0, 0);
    let mut bad = Vec::new();
    for c in fixture::tested_cases(0) {
        let f = match c {
            Ok(f) => f,
            Err((name, e)) => {
                bad.push(format!("{name}: does not load: {e}"));
                continue;
            }
        };
        n += 1;
        if f.policies.templates().next().is_none() {
            continue;
        }
        nt += 1;
        let t = std::time::Instant::now();
        let mut errs = Vec::new();
        let (same0, bad0) = (same, bad.len());
        compile_both(&cedarc, &dir, &f.schema, &f.policies, &mut errs, &mut same);
        let base = base_of(&f);
        let base_arts = compile_both(&cedarc, &dir, &f.schema, &base, &mut errs, &mut same);
        let static_arts = compile_both(&cedarc, &dir, &f.schema, &plain, &mut errs, &mut same);
        bad.extend(errs.into_iter().map(|e| format!("{} compile: {e}", f.name)));
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        for (j, k) in KINDS.iter().enumerate() {
            steps += sequence(
                &lean,
                &rust_relink,
                &f,
                &cesc,
                base_arts[j].clone(),
                k,
                &mut bad,
            );
            nerr += errors(
                &lean,
                &rust_relink,
                &f,
                &cesc,
                &other_cesc,
                &base_arts[j],
                &static_arts[j],
                k,
                &mut bad,
            );
        }
        let (a, r) = candidates(&lean, &rust_relink, &f, &cesc, &base_arts[0], &mut bad);
        acc += a;
        rej += r;
        eprintln!(
            "{}: {} compiles identical, {a} accepted and {r} rejected candidates, {} differences ({} s)",
            f.name,
            same - same0,
            bad.len() - bad0,
            t.elapsed().as_secs()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{n} cases, {nt} with templates: {same} compiles identical, {steps} sequence relinks, \
         {} candidates ({acc} accepted, {rej} rejected), {nerr} error cases; {} differ",
        acc + rej,
        bad.len()
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert_eq!(
        n,
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
    assert_eq!(nt, 3, "expected 3 cases with templates");
    assert!(acc > 0 && rej > 0);
}

/// On a thread with a large stack: the kernel recurses on the depth of the code.
#[test]
fn templates_and_relink_agree_with_lean() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
