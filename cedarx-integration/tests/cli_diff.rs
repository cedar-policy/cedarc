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

//! The differential test of the command-line tool: the Rust `cedarc` binary against
//! the Lean `cedarc` (`$CEDARC_LEAN`, else `spec/.lake/build/bin/cedarc`), on the cases of
//! `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the cedar-benchmarking tasks of
//! `$CEDAR_BENCHMARKING_CORPUS`, read in place).
//!
//! - Each case's schema and policies, as a protobuf `Schema` and `PolicySet`
//!   (`fixture::PbInputs`), compiled to the full program, the decision program and the
//!   compiled schema: same exit code, and the same output bytes or the same message.
//! - The AST entry (`cedarc::from_ast` of the case's cedar-policy values, then
//!   `cedarc::compile_policy_set_encoded`) is compared with the Lean `cedarc`'s bytes by
//!   `static_diff.rs` and `template_diff.rs`, on all cases and both kinds; it is not
//!   repeated here.
//! - The cases with templates: the relink inputs of `template_diff.rs` (`support/relink_cases.rs`),
//!   with both binaries' `relink`, on the compiled policy sets and compiled schema the Lean
//!   `cedarc` writes for the case's base.
//! - `--payload`, `--out-schema` and `--trusted-cesc` on one case, a schema with no request
//!   environment, `--help`, and usage, read and parse errors.
//!
//! The compilations run on `$CEDARC_DIFF_JOBS` threads (default 4); a Rust compilation whose
//! Lean one takes more than 5 s runs alone.
//! Needs `cedarc` and `cedarx-template-check` built in `spec/` (`lake build cedarc
//! cedarx-template-check`), or their paths in `$CEDARC_LEAN` and `$CEDARX_TEMPLATE_CHECK`, and the
//! Rust `cedarc` binary (`cargo build --release` in `cedarc/`, or `$CEDARC`).

use cedarx_integration::fixture;
#[path = "support/relink_cases.rs"]
mod relink_cases;

use std::path::Path;
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, RwLock};

use cedar_policy::{PolicySet, Schema};
use cedarx_integration::fixture::PbInputs;
use relink_cases::{base_of, candidates, compare, errors, exe_relink, fresh, run_exe, sequence};

const MODES: [&str; 3] = ["full", "decision", "schema"];

/// The output that `exe` writes when it compiles `inp` in `mode` (`PbInputs::args`), with the
/// arguments `extra` first, or its message.
fn compile_exe(
    exe: &Path,
    dir: &Path,
    mode: &str,
    extra: &[&str],
    inp: &PbInputs,
) -> Result<Vec<u8>, String> {
    let out = fresh(dir, "out");
    let rest = inp.args(mode, &out);
    let mut args = extra.to_vec();
    args.extend(rest.iter().map(String::as_str));
    let r = run_exe(exe, &args).map(|_| std::fs::read(&out).unwrap());
    let _ = std::fs::remove_file(&out);
    r
}

/// The message of both binaries for a schema with no request environment.
const NO_ENVIRONMENT: &str = "cedarc: schema has no request environment: no action applies to a \
     principal type and a resource type";

/// Compilations slower than this in Lean are run alone in Rust.
const HEAVY_MS: u128 = 5000;

/// `f` on each of `jobs`, on `$CEDARC_DIFF_JOBS` threads (default 4), in job order except that
/// the jobs `heavy(i)` come last and each runs with no other job running.
fn pool<J: Sync, R: Send>(
    jobs: &[J],
    heavy: impl Fn(usize) -> bool + Sync,
    f: impl Fn(&J) -> R + Sync,
) -> Vec<R> {
    let mut order: Vec<usize> = (0..jobs.len()).filter(|&i| !heavy(i)).collect();
    order.extend((0..jobs.len()).filter(|&i| heavy(i)));
    let results: Vec<Mutex<Option<R>>> = jobs.iter().map(|_| Mutex::new(None)).collect();
    let next = AtomicUsize::new(0);
    let alone = RwLock::new(());
    let n: usize = std::env::var("CEDARC_DIFF_JOBS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(4);
    std::thread::scope(|s| {
        for _ in 0..n {
            s.spawn(|| {
                while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let r = if heavy(i) {
                        let _g = alone.write().unwrap();
                        f(&jobs[i])
                    } else {
                        let _g = alone.read().unwrap();
                        f(&jobs[i])
                    };
                    *results[i].lock().unwrap() = Some(r);
                }
            });
        }
    });
    results
        .into_iter()
        .map(|r| r.into_inner().unwrap().unwrap())
        .collect()
}

fn run() {
    let lean = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let rust = fixture::cedarc();
    let dir = std::env::temp_dir().join(format!("cedarc-cli-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut bad = Vec::new();
    let mut cases = Vec::new();
    for (i, c) in fixture::tested_cases(0).into_iter().enumerate() {
        match c {
            Ok(f) => {
                let inp = PbInputs::write(&dir, &format!("case{i}"), &f.schema, &f.policies)
                    .expect("protobuf inputs");
                cases.push((f, inp));
            }
            Err((name, e)) => bad.push(format!("{name}: does not load: {e}")),
        }
    }

    // The Lean outputs, then the Rust ones; a Rust compilation whose Lean one took more than
    // `HEAVY_MS` runs alone, after the others, to bound the memory of the
    // compilations that run at once.
    let t = std::time::Instant::now();
    let jobs: Vec<(usize, &str)> = (0..cases.len())
        .flat_map(|c| MODES.map(|m| (c, m)))
        .collect();
    let lean_out = pool(
        &jobs,
        |_| false,
        |&(c, m)| {
            let t = std::time::Instant::now();
            let r = compile_exe(&lean, &dir, m, &[], &cases[c].1);
            (r, t.elapsed().as_millis())
        },
    );
    let heavy = |i: usize| lean_out[i].1 > HEAVY_MS;
    let rust_out = pool(&jobs, heavy, |&(c, m)| {
        let t = std::time::Instant::now();
        let r = compile_exe(&rust, &dir, m, &[], &cases[c].1);
        eprintln!(
            "{} --{m}: {} ms (lean {} ms)",
            cases[c].0.name,
            t.elapsed().as_millis(),
            lean_out[c * 3 + MODES.iter().position(|x| *x == m).unwrap()].1
        );
        r
    });
    let compile_s = t.elapsed().as_secs();
    let (mut same, mut both_fail) = (0, 0);
    for (i, &(c, m)) in jobs.iter().enumerate() {
        match compare(&lean_out[i].0, &rust_out[i]) {
            None if lean_out[i].0.is_ok() => same += 1,
            None => both_fail += 1,
            Some(d) => bad.push(format!("{} --{m}: {d}", cases[c].0.name)),
        }
    }

    // The cases with templates: relinks with both binaries.
    let lean_relink =
        |a: &[u8], s: &[u8], l: &[u8], rm: &[&str]| exe_relink(&lean, &dir, a, s, l, rm);
    let rust_relink =
        |a: &[u8], s: &[u8], l: &[u8], rm: &[&str]| exe_relink(&rust, &dir, a, s, l, rm);
    let (other_schema, _) =
        Schema::from_cedarschema_str("entity U; action a appliesTo { principal: U, resource: U };")
            .unwrap();
    let plain = PolicySet::from_str("permit(principal, action, resource);").unwrap();
    // The Lean output of `mode` on `schema` and `ps`, compared with the Rust binary's.
    let both = |schema: &Schema, ps: &PolicySet, mode: &str, name: &str, bad: &mut Vec<String>| {
        let stem = fresh(&dir, "in");
        let stem = stem.file_name().unwrap().to_str().unwrap();
        let inp = PbInputs::write(&dir, stem, schema, ps).unwrap();
        let l = compile_exe(&lean, &dir, mode, &[], &inp);
        if let Some(d) = compare(&l, &compile_exe(&rust, &dir, mode, &[], &inp)) {
            bad.push(format!("{name} --{mode}: {d}"));
        }
        inp.remove();
        l.expect("Lean cedarc")
    };
    let other_cesc = both(&other_schema, &plain, "schema", "other schema", &mut bad);
    let (mut nt, mut steps, mut acc, mut rej, mut nerr) = (0, 0, 0, 0, 0);
    for (f, _) in &cases {
        if f.policies.templates().next().is_none() {
            continue;
        }
        nt += 1;
        let t = std::time::Instant::now();
        let bad0 = bad.len();
        let base = base_of(f);
        let cesc = both(&f.schema, &base, "schema", &f.name, &mut bad);
        for k in ["full", "decision"] {
            let art = both(&f.schema, &base, k, &format!("{} base", f.name), &mut bad);
            let static_art = both(&f.schema, &plain, k, &format!("{} plain", f.name), &mut bad);
            steps += sequence(
                &lean_relink,
                &rust_relink,
                f,
                &cesc,
                art.clone(),
                k,
                &mut bad,
            );
            nerr += errors(
                &lean_relink,
                &rust_relink,
                f,
                &cesc,
                &other_cesc,
                &art,
                &static_art,
                k,
                &mut bad,
            );
            if k == "full" {
                let (a, r) = candidates(&lean_relink, &rust_relink, f, &cesc, &art, &mut bad);
                acc += a;
                rej += r;
            }
        }
        eprintln!(
            "{}: relinks, {} differences ({} s)",
            f.name,
            bad.len() - bad0,
            t.elapsed().as_secs()
        );
    }

    // `--payload`, `--out-schema` and `--trusted-cesc`, then `--help` and the usage, read and
    // parse errors.
    let (_, p0) = &cases[0];
    let mut nextra = 0;
    for (mode, payload) in [("full", "hello"), ("decision", "a b")] {
        let extra = ["--payload", payload];
        nextra += 1;
        let l = compile_exe(&lean, &dir, mode, &extra, p0);
        if l.is_err() {
            bad.push(format!("--{mode} --payload: the Lean cedarc fails"));
        }
        if let Some(d) = compare(&l, &compile_exe(&rust, &dir, mode, &extra, p0)) {
            bad.push(format!("--{mode} --payload {payload:?}: {d}"));
        }
    }
    let (s0, pp0) = (p0.schema.to_str().unwrap(), p0.policies.to_str().unwrap());
    // `--out-schema`: the compiled policy set and the compiled schema of one invocation, against
    // those of the Lean `cedarc` and against the compiled schema of the schema alone.
    let alone = compile_exe(&lean, &dir, "schema", &[], p0);
    let with_schema = |exe: &Path| {
        let (out, cesc) = (fresh(&dir, "cepa"), fresh(&dir, "cesc"));
        let (o, c) = (out.to_str().unwrap(), cesc.to_str().unwrap());
        let r = run_exe(
            exe,
            &["--policies", pp0, "--out-schema", c, "--schema", s0, o],
        );
        let r = r.map(|_| (std::fs::read(&out).unwrap(), std::fs::read(&cesc).unwrap()));
        let _ = (std::fs::remove_file(&out), std::fs::remove_file(&cesc));
        r
    };
    nextra += 1;
    match (with_schema(&lean), with_schema(&rust)) {
        (Ok((la, lc)), Ok((ra, rc))) => {
            let lean_full = compile_exe(&lean, &dir, "full", &[], p0);
            if la != ra || lc != rc {
                bad.push("--out-schema: the outputs differ".to_string());
            }
            if lean_full.as_ref() != Ok(&la) || alone.as_ref() != Ok(&lc) {
                bad.push(
                    "--out-schema: not the outputs of the two separate invocations".to_string(),
                );
            }
        }
        (l, r) => bad.push(format!(
            "--out-schema: lean {:?}, rust {:?}",
            l.err(),
            r.err()
        )),
    }
    // `--trusted-cesc`: the compiled schema of the Lean `cedarc` in place of the schema; the
    // compiled policy sets are those of `--schema`.
    let cesc0 = fresh(&dir, "cesc");
    std::fs::write(&cesc0, alone.as_ref().expect("Lean cedarc --schema")).unwrap();
    let c0 = cesc0.to_str().unwrap();
    for mode in ["full", "decision"] {
        nextra += 1;
        let out = fresh(&dir, "cepa");
        let o = out.to_str().unwrap();
        let flag = format!("--{mode}");
        let args = ["--trusted-cesc", c0, "--policies", pp0, flag.as_str(), o];
        let run = |exe: &Path| {
            let r = run_exe(exe, &args).map(|_| std::fs::read(&out).unwrap());
            let _ = std::fs::remove_file(&out);
            r
        };
        let (l, r) = (run(&lean), run(&rust));
        if let Some(d) = compare(&l, &r) {
            bad.push(format!("--trusted-cesc --{mode}: {d}"));
        }
        if l != compile_exe(&lean, &dir, mode, &[], p0) {
            bad.push(format!(
                "--trusted-cesc --{mode}: not the artifact of --schema"
            ));
        }
    }
    // A schema with no request environment (its only action applies to no principal type and
    // no resource type) is rejected in each mode, by both binaries, with the same message.
    let (vacuous, _) = Schema::from_cedarschema_str("entity U; action a;").unwrap();
    let vin = PbInputs::write(&dir, "vacuous", &vacuous, &plain).unwrap();
    for mode in MODES {
        nextra += 1;
        let l = compile_exe(&lean, &dir, mode, &[], &vin);
        if l != Err(NO_ENVIRONMENT.to_string()) {
            bad.push(format!("--{mode} on a vacuous schema: lean {l:?}"));
        }
        if let Some(d) = compare(&l, &compile_exe(&rust, &dir, mode, &[], &vin)) {
            bad.push(format!("--{mode} on a vacuous schema: {d}"));
        }
    }
    vin.remove();
    // A template with two slots over a schema with 65536 slot candidates (an enumeration of
    // 65534 members, the type `U` and the action `a`): rejected in both kinds, by both binaries,
    // with the same message.
    let members: Vec<String> = (0..65534).map(|i| format!("\"{i}\"")).collect();
    let big = format!(
        "entity U; entity E enum [{}]; action a appliesTo {{ principal: U, resource: E }};",
        members.join(", ")
    );
    let (big, _) = Schema::from_cedarschema_str(&big).unwrap();
    let two =
        PolicySet::from_str("permit(principal == ?principal, action, resource == ?resource);")
            .unwrap();
    let bin = PbInputs::write(&dir, "big", &big, &two).unwrap();
    for mode in ["full", "decision"] {
        nextra += 1;
        let l = compile_exe(&lean, &dir, mode, &[], &bin);
        if !matches!(&l, Err(e) if e.contains("has two slots and the schema has 65536 slot candidates, above the limit of 65535"))
        {
            bad.push(format!("--{mode} on 65536 slot candidates: lean {l:?}"));
        }
        if let Some(d) = compare(&l, &compile_exe(&rust, &dir, mode, &[], &bin)) {
            bad.push(format!("--{mode} on 65536 slot candidates: {d}"));
        }
    }
    bin.remove();
    // A schema with one action over 1025 principal types and 1025 resource types: 1050625
    // request environments, above the limit of 1048576. Rejected in both kinds, by both
    // binaries, with the same message.
    let ps: Vec<String> = (0..1025).map(|i| format!("P{i}")).collect();
    let rs: Vec<String> = (0..1025).map(|i| format!("R{i}")).collect();
    let wide = format!(
        "entity {}; action a appliesTo {{ principal: [{}], resource: [{}] }};",
        ps.iter()
            .chain(rs.iter())
            .cloned()
            .collect::<Vec<_>>()
            .join(", "),
        ps.join(", "),
        rs.join(", ")
    );
    let (wide, _) = Schema::from_cedarschema_str(&wide).unwrap();
    let win = PbInputs::write(&dir, "wide", &wide, &plain).unwrap();
    for mode in ["full", "decision"] {
        nextra += 1;
        let l = compile_exe(&lean, &dir, mode, &[], &win);
        if !matches!(&l, Err(e) if e.contains("the number of request environments of the schema is above the limit of 1048576"))
        {
            bad.push(format!(
                "--{mode} on 1050625 request environments: lean {l:?}"
            ));
        }
        if let Some(d) = compare(&l, &compile_exe(&rust, &dir, mode, &[], &win)) {
            bad.push(format!("--{mode} on 1050625 request environments: {d}"));
        }
    }
    win.remove();
    let garbage = fresh(&dir, "pb");
    std::fs::write(&garbage, [0xffu8, 0xff, 0xff]).unwrap();
    let (g, out) = (garbage.to_str().unwrap(), fresh(&dir, "out"));
    let out = out.to_str().unwrap();
    let missing = dir.join("missing.pb");
    let missing = missing.to_str().unwrap();
    // `--help`, arguments whose messages agree, then arguments where only the exit code is
    // compared (the Lean tool reports a missing file with an uncaught IO exception).
    nextra += 1;
    if let Some(d) = compare(&run_exe(&lean, &["--help"]), &run_exe(&rust, &["--help"])) {
        bad.push(format!("--help: {d}"));
    }
    let both = ["--schema", s0, "--policies", pp0];
    let with = |extra: &[&'static str]| -> Vec<&str> {
        let mut a = both.to_vec();
        a.extend_from_slice(extra);
        a
    };
    let usage: Vec<Vec<&str>> = vec![
        vec![],
        vec!["--full"],
        vec!["--bogus", pp0, out],
        vec!["--schema", s0],
        vec!["--schema", s0, "--payload", "x", out],
        vec!["--schema", s0, "--out-schema", out, out],
        vec!["--full", "--payload", pp0, out],
        vec!["--trusted-cesc", c0, out],
        vec!["--policies", pp0, out],
        vec!["--relink", pp0],
        vec!["relink", pp0],
        vec!["relink", "--bogus", pp0, pp0, pp0],
        vec!["--schema", g, out],
        vec!["--schema", g, "--policies", pp0, out],
        vec!["--schema", s0, "--policies", g, out],
        vec!["--trusted-cesc", g, "--policies", pp0, out],
        vec!["--trusted-cesc", c0, "--schema", s0, "--policies", pp0, out],
        vec![
            "--trusted-cesc",
            c0,
            "--schema-format",
            "pb",
            "--policies",
            pp0,
            out,
        ],
        vec![
            "--trusted-cesc",
            c0,
            "--out-schema",
            out,
            "--policies",
            pp0,
            out,
        ],
        vec!["--schema", "schema.txt", out],
        vec!["--schema", s0, "--schema-format", "xml", out],
        vec!["--schema", s0, "--schema", s0, out],
        with(&[]),
        with(&["--full", "--decision", "x.cepa"]),
        with(&["--decision", "--decision", "x.cepa"]),
        with(&["--links", "links.json", "x.cepa"]),
        with(&["--policies-format", "yaml", "x.cepa"]),
        with(&["a.cepa", "b.cepa"]),
    ];
    let exit_only: Vec<Vec<&str>> = vec![
        vec!["--schema", missing, "--policies", pp0, out],
        vec!["--schema", missing, out],
        vec!["relink", missing, missing, missing, out],
    ];
    for args in &usage {
        nextra += 1;
        let l = run_exe(&lean, args);
        if l.is_ok() {
            bad.push(format!("{args:?}: the Lean cedarc succeeds"));
        }
        if let Some(d) = compare(&l, &run_exe(&rust, args)) {
            bad.push(format!("{args:?}: {d}"));
        }
    }
    for args in &exit_only {
        nextra += 1;
        let (l, r) = (run_exe(&lean, args), run_exe(&rust, args));
        match (&l, &r) {
            (Err(x), Err(y)) if !x.starts_with("[exit") && !y.starts_with("[exit") => {}
            _ => bad.push(format!(
                "{args:?}: exit codes differ: lean {l:?}, rust {r:?}"
            )),
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{} cases ({compile_s} s for the compilations): {same} outputs identical, {both_fail} both fail; \
         {nt} with templates: {steps} sequence relinks, {} candidates ({acc} accepted, {rej} rejected), \
         {nerr} error cases; {nextra} payload and error invocations; {} differ",
        cases.len(),
        acc + rej,
        bad.len()
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert_eq!(
        cases.len(),
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
    assert_eq!(nt, 3, "expected 3 cases with templates");
    assert!(acc > 0 && rej > 0);
}

#[test]
fn binary_agrees_with_lean() {
    run();
}
