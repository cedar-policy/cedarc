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

//! Benchmark: changing the links of a compiled policy set by `cedarc relink`, against a
//! full compile of the same set and against cedar-policy's `PolicySet::link`.
//!
//!     cargo run --release --example relink
//!
//! Cases: the bench cases with templates (`tax_preparer`, `hotel_chains/templated`, `sales_orgs/templated`), as `tests/relink.rs`
//! selects them, full kind. The base is the case's set with the links of
//! `fixture::with_links`, compiled by `cedarc --full`. Each row is one change of
//! the base: N = 1, 10 and 100 added links (links of the base under the fresh
//! ids `<template id>#b<k>`, cycling through them when there are fewer than N),
//! and the removal of the first 10 links when the base has at least 10. Per
//! row:
//!
//! - `relink_ms`: `cedarc relink` as a process (`cli::relink_bytes`), mean
//!   of `RUNS` runs;
//! - `compile_ms`: `cedarc --full` of the changed set (`cli::compile_bytes`),
//!   mean of `RUNS` runs;
//! - `load_us`: `UncheckedPolicySet::<Full>::from_bytes` of the relinked compiled policy set;
//! - `load_nosec2_us`: the same with section 2 (`linkTypes`) removed from the
//!   bytes, so the difference is the load cost of section 2;
//! - `cedar_us`: N calls of `PolicySet::link` (or `unlink`) on a clone of the
//!   base set, the clone not timed, mean of at least `RUNS` runs;
//! - `inproc_relink_ns`, `inproc_compile_ns`: `cedarc::relink` and
//!   `cedarc::compile_policy_set_encoded` of the Rust `cedarc` in one process, from its
//!   example `relink_bench` (`cedarc/examples/relink_bench.rs`, built by
//!   `cargo build --release --example relink_bench` in `cedarc/`, or
//!   `$CEDARC_RELINK_BENCH`) on the same files.
//!
//! The relinked compiled policy set is checked to equal the compiled one, input hash
//! (bytes 8 to 40) aside. `RELINK_JSON=<file>` writes one JSON object per row
//! (`scripts/bench_relink.py` runs this and renders the table).

use cedarx_integration::{cli, compile_bytes, compile_schema_bytes, fixture};

use std::collections::HashMap;
use std::io::Write;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{EntityUid, PolicyId, PolicySet, SlotId};
use cedarx::{cedar, kind::FullProgram as Full};

const CASES: [&str; 3] = [
    "tax_preparer",
    "hotel_chains/templated",
    "sales_orgs/templated",
];

/// Runs of each process measurement.
const RUNS: usize = 5;

/// Milliseconds per in-process measurement of `relink_bench`.
const INPROC_MS: &str = "500";

/// `$CEDARC_RELINK_BENCH` if set, else the example `relink_bench` of the Rust `cedarc`.
fn relink_bench() -> std::path::PathBuf {
    let p = match std::env::var_os("CEDARC_RELINK_BENCH") {
        Some(p) => std::path::PathBuf::from(p),
        None => Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../cedarc/target/release/examples/relink_bench"),
    };
    assert!(
        p.exists(),
        "{} not found: run `cargo build --release --example relink_bench` in cedarc/",
        p.display()
    );
    p
}

struct Link {
    id: PolicyId,
    tid: PolicyId,
    vals: HashMap<SlotId, EntityUid>,
}

fn links_of(ps: &PolicySet) -> Vec<Link> {
    ps.policies()
        .filter(|p| !p.is_static())
        .map(|p| Link {
            id: p.id().clone(),
            tid: p.template_id().unwrap().clone(),
            vals: p.template_links().unwrap(),
        })
        .collect()
}

/// The templates of `base` with the links `adds`: the links file of a relink.
fn links_set(base: &PolicySet, adds: &[Link]) -> PolicySet {
    let mut ps = PolicySet::new();
    for t in base.templates() {
        ps.add_template(t.clone()).unwrap();
    }
    for l in adds {
        ps.link(l.tid.clone(), l.id.clone(), l.vals.clone())
            .unwrap();
    }
    ps
}

/// The compiled policy set without its section `id`.
fn without_section(art: &[u8], id: u32) -> Vec<u8> {
    let u32_at = |p: usize| u32::from_le_bytes(art[p..p + 4].try_into().unwrap());
    let mut p = 4 + 4 + 32 + 32;
    p += 4 + u32_at(p) as usize;
    let count_at = p;
    let n = u32_at(p);
    p += 4;
    let mut out = art[..p].to_vec();
    let mut found = false;
    for _ in 0..n {
        let len = u32_at(p + 4) as usize;
        if u32_at(p) == id {
            found = true;
        } else {
            out.extend_from_slice(&art[p..p + 8 + len]);
        }
        p += 8 + len;
    }
    assert!(found, "no section {id}");
    out.extend_from_slice(&art[p..]);
    out[count_at..count_at + 4].copy_from_slice(&(n - 1).to_le_bytes());
    out
}

/// Mean milliseconds of `RUNS` calls of `f`; the last result.
fn mean_ms<T>(mut f: impl FnMut() -> T) -> (f64, T) {
    let t = Instant::now();
    let mut last = f();
    for _ in 1..RUNS {
        last = f();
    }
    (t.elapsed().as_secs_f64() * 1e3 / RUNS as f64, last)
}

fn main() {
    let bench = relink_bench();
    let cedarc = fixture::cedarc();
    assert!(
        cedarc.exists(),
        "{} not found: run `cargo build --release` in cedarc/",
        cedarc.display()
    );
    let mut json = std::env::var_os("RELINK_JSON").map(|p| std::fs::File::create(p).unwrap());
    let dir = std::env::temp_dir().join(format!("cedarx-relink-bench-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    println!(
        "{:<40} {:>5} {:>10} {:>10} {:>10} {:>9} {:>9} {:>9} {:>10} {:>10} {:>8}",
        "case",
        "links",
        "change",
        "relink ms",
        "cedarc ms",
        "load µs",
        "no s2 µs",
        "cedar µs",
        "inproc rl ms",
        "inproc cc ms",
        "bytes"
    );
    for r in fixture::bench_cases(1) {
        let f = match r {
            Ok(f) if CASES.contains(&f.name.as_str()) => f,
            Err((n, e)) if CASES.contains(&n.as_str()) => panic!("{n}: {e}"),
            _ => continue,
        };
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        let base = f.policies.clone();
        let art = compile_bytes::<Full>(&f.schema, &base).unwrap();
        let pool = links_of(&base);
        let mut changes: Vec<(&str, usize)> = vec![("add", 1), ("add", 10), ("add", 100)];
        if pool.len() >= 10 {
            changes.push(("remove", 10));
        }
        for (op, n) in changes {
            let (adds, rm): (Vec<Link>, Vec<PolicyId>) = if op == "add" {
                let adds = (0..n)
                    .map(|k| {
                        let l = &pool[k % pool.len()];
                        Link {
                            id: PolicyId::new(format!("{}#b{k}", l.tid)),
                            tid: l.tid.clone(),
                            vals: l.vals.clone(),
                        }
                    })
                    .collect();
                (adds, Vec::new())
            } else {
                (Vec::new(), pool[..n].iter().map(|l| l.id.clone()).collect())
            };
            let lset = links_set(&base, &adds);
            let rms: Vec<String> = rm.iter().map(|i| i.to_string()).collect();
            let rms: Vec<&str> = rms.iter().map(|s| s.as_str()).collect();
            let mut fin = base.clone();
            for id in &rm {
                fin.unlink(id.clone()).unwrap();
            }
            for l in &adds {
                fin.link(l.tid.clone(), l.id.clone(), l.vals.clone())
                    .unwrap();
            }

            let (relink_ms, out) =
                mean_ms(|| cli::relink_bytes(&cedarc, &art, &cesc, &lset, &rms).unwrap());
            let (compile_ms, mut fresh) =
                mean_ms(|| cli::compile_bytes::<Full>(&cedarc, &f.schema, &fin).unwrap());
            fresh[8..40].copy_from_slice(&out[8..40]);
            assert!(
                fresh == out,
                "{} {op} {n}: the relink differs from a compile",
                f.name
            );

            let budget = Duration::from_millis(300);
            let load_ns = fixture::time(budget, 1, |_| {
                std::hint::black_box(cedarx::UncheckedPolicySet::<Full>::from_bytes(&out).unwrap());
            });
            let stripped = without_section(&out, cedarx_kernel::SECTION_LINK_TYPES);
            let nosec2_ns = fixture::time(budget, 1, |_| {
                std::hint::black_box(
                    cedarx::UncheckedPolicySet::<Full>::from_bytes(&stripped).unwrap(),
                );
            });

            let (mut cedar_total, mut cedar_runs) = (Duration::ZERO, 0);
            let started = Instant::now();
            while cedar_runs < RUNS || started.elapsed() < budget {
                let mut ps = base.clone();
                let t = Instant::now();
                for id in &rm {
                    ps.unlink(id.clone()).unwrap();
                }
                for l in &adds {
                    ps.link(l.tid.clone(), l.id.clone(), l.vals.clone())
                        .unwrap();
                }
                cedar_total += t.elapsed();
                std::hint::black_box(&ps);
                cedar_runs += 1;
            }
            let cedar_us = cedar_total.as_secs_f64() * 1e6 / cedar_runs as f64;

            let p = |s: &str| dir.join(s);
            std::fs::write(
                p("in.pb"),
                cedar::validation_request(&f.schema, &fin).unwrap(),
            )
            .unwrap();
            std::fs::write(p("a.cepa"), &art).unwrap();
            std::fs::write(p("s.cesc"), &cesc).unwrap();
            std::fs::write(p("l.pb"), lset.encode().unwrap()).unwrap();
            let (inproc_relink_ns, inproc_compile_ns) = inproc_times(&bench, &dir, &rms);

            println!(
                "{:<40} {:>5} {:>10} {:>10.1} {:>10.1} {:>9.1} {:>9.1} {:>9.1} {:>10.2} {:>10.2} {:>8}",
                f.name,
                pool.len(),
                format!("{op} {n}"),
                relink_ms,
                compile_ms,
                load_ns / 1e3,
                nosec2_ns / 1e3,
                cedar_us,
                inproc_relink_ns as f64 / 1e6,
                inproc_compile_ns as f64 / 1e6,
                out.len()
            );
            if let Some(j) = json.as_mut() {
                let row = serde_json::json!({
                    "case": f.name,
                    "links": pool.len(),
                    "op": op,
                    "n": n,
                    "relink_ms": relink_ms,
                    "compile_ms": compile_ms,
                    "load_us": load_ns / 1e3,
                    "load_nosec2_us": nosec2_ns / 1e3,
                    "cedar_us": cedar_us,
                    "inproc_relink_ns": inproc_relink_ns,
                    "inproc_compile_ns": inproc_compile_ns,
                    "bytes": out.len(),
                    "bytes_nosec2": stripped.len(),
                });
                writeln!(j, "{row}").unwrap();
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// `relink_bench` on the files of `dir`: the in-process relink and
/// compile, ns.
fn inproc_times(bench: &Path, dir: &Path, rm: &[&str]) -> (u64, u64) {
    let mut cmd = Command::new(bench);
    cmd.arg(INPROC_MS);
    for s in ["in.pb", "a.cepa", "s.cesc", "l.pb"] {
        cmd.arg(dir.join(s));
    }
    for r in rm {
        cmd.arg("--remove").arg(r);
    }
    let out = cmd.output().unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "relink_bench: {s}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let w: Vec<&str> = s.split_whitespace().collect();
    match w.as_slice() {
        ["relink", r, "compile", c, "equal", "true"] => (r.parse().unwrap(), c.parse().unwrap()),
        _ => panic!("relink_bench: {s}"),
    }
}
