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
//! - Each case's `ValidationRequest` with `--full`, `--decision` and `--schema`: same exit
//!   code, and the same output bytes or the same message.
//! - The AST entry (`cedarc::from_ast` of the case's cedar-policy values, then
//!   `cedarc::compile_artifact`) is compared with the Lean `cedarc`'s bytes by
//!   `static_diff.rs` and `template_diff.rs`, on all cases and both kinds; it is not
//!   repeated here.
//! - The cases with templates: the relink inputs of `template_diff.rs`
//!   (`support/relink_cases.rs`), with both binaries' `--relink`, on the artifacts and compiled
//!   schema the Lean `cedarc` writes for the case's base.
//! - `--payload` on one case, and usage, read and parse errors.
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
use cedarx::cedar::validation_request;
use relink_cases::{base_of, candidates, compare, errors, exe_relink, fresh, run_exe, sequence};

const MODES: [&str; 3] = ["full", "decision", "schema"];

/// The output `exe --mode [extra] pb` writes, or its message.
fn compile_exe(
    exe: &Path,
    dir: &Path,
    mode: &str,
    extra: &[&str],
    pb: &Path,
) -> Result<Vec<u8>, String> {
    let out = fresh(dir, "out");
    let flag = format!("--{mode}");
    let mut args = vec![flag.as_str()];
    args.extend(extra);
    args.extend([pb.to_str().unwrap(), out.to_str().unwrap()]);
    let r = run_exe(exe, &args).map(|_| std::fs::read(&out).unwrap());
    let _ = std::fs::remove_file(&out);
    r
}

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
    for c in fixture::tested_cases(0) {
        match c {
            Ok(f) => {
                let pb = validation_request(&f.schema, &f.policies).expect("ValidationRequest");
                let path = fresh(&dir, "pb");
                std::fs::write(&path, &pb).unwrap();
                cases.push((f, pb, path));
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
            let r = compile_exe(&lean, &dir, m, &[], &cases[c].2);
            (r, t.elapsed().as_millis())
        },
    );
    let heavy = |i: usize| lean_out[i].1 > HEAVY_MS;
    let rust_out = pool(&jobs, heavy, |&(c, m)| {
        let t = std::time::Instant::now();
        let r = compile_exe(&rust, &dir, m, &[], &cases[c].2);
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
        let path = fresh(&dir, "pb");
        std::fs::write(&path, validation_request(schema, ps).unwrap()).unwrap();
        let l = compile_exe(&lean, &dir, mode, &[], &path);
        if let Some(d) = compare(&l, &compile_exe(&rust, &dir, mode, &[], &path)) {
            bad.push(format!("{name} --{mode}: {d}"));
        }
        l.expect("Lean cedarc")
    };
    let other_cesc = both(&other_schema, &plain, "schema", "other schema", &mut bad);
    let (mut nt, mut steps, mut acc, mut rej, mut nerr) = (0, 0, 0, 0, 0);
    for (f, _, _) in &cases {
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

    // `--payload`, and the usage, read and parse errors.
    let (_, _, p0) = &cases[0];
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
    let garbage = fresh(&dir, "pb");
    std::fs::write(&garbage, [0xffu8, 0xff, 0xff]).unwrap();
    let (p0, g, out) = (
        p0.to_str().unwrap(),
        garbage.to_str().unwrap(),
        fresh(&dir, "out"),
    );
    let out = out.to_str().unwrap();
    let missing = dir.join("missing.pb");
    let missing = missing.to_str().unwrap();
    // Arguments whose messages agree, then arguments where only the exit code is compared
    // (the Lean tool reports a missing file with an uncaught IO exception).
    let usage: Vec<Vec<&str>> = vec![
        vec![],
        vec!["--full"],
        vec!["--bogus", p0, out],
        vec!["--schema", p0],
        vec!["--schema", "--payload", "x", p0, out],
        vec!["--full", "--payload", p0, out],
        vec!["--relink", p0],
        vec!["--full", g, out],
        vec!["--schema", g, out],
    ];
    let exit_only: Vec<Vec<&str>> = vec![
        vec!["--full", missing, out],
        vec!["--relink", missing, missing, missing, out],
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
