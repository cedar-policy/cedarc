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

//! The forms of the command-line tool on Cedar's formats (`cedarc compile` and `cedarc schema`
//! with `--policies`, `--schema`, `--trusted-cesc`, `--links`, `--policies-format`,
//! `--schema-format`).
//!
//! - `formats_agree`: on the cases of `docs/DESIGN.md` §6 (`fixture::tested_cases`, with the
//!   cedar-benchmarking tasks of `$CEDAR_BENCHMARKING_CORPUS`, read in place), the Rust `cedarc`
//!   compiles each case from Cedar text (with `links.json` for the cases with links), from
//!   JSON and from protobuf, with `--full`, `--decision` and `--schema`. The artifacts are
//!   byte-identical to the `ValidationRequest` form's except for the 32 bytes of the input
//!   hash (the `cesc` form reads the policies as protobuf and the schema from the `.cesc`
//!   that `--schema` writes, `--trusted-cesc`), and each hash is the SHA-256 of its input as `cedarc::input_hash` defines it
//!   (recomputed here with `sha2`); the compiled schemas are byte-identical.
//! - `flags`: format overrides, flag order, `--payload`, `--relink` with `links.json`, and
//!   the errors.
//!
//! The compilations run on `$CEDARC_DIFF_JOBS` threads (default 4); the compilations of a case
//! whose `ValidationRequest` compilation takes more than 5 s run alone.
//!
//! Needs the Rust `cedarc` binary (`cargo build --release` in `cedarc/`, or `$CEDARC`).

use cedarx_integration::fixture;

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, RwLock};

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{EntityUid, PolicyId, PolicySet, Schema, SchemaFragment, SlotId};
use cedarx::cedar::validation_request;
use sha2::{Digest, Sha256};

/// The input hash: bytes 8 to 40 of an artifact (`HASH_AT`, `BYTECODE_DESIGN.md` §4.2).
const HASH: std::ops::Range<usize> = 8..40;

/// Compilations slower than this are run alone.
const HEAVY_MS: u128 = 5000;

/// A new file name in `dir`, with extension `ext`.
fn fresh(dir: &Path, ext: &str) -> PathBuf {
    static N: AtomicUsize = AtomicUsize::new(0);
    dir.join(format!("{}.{ext}", N.fetch_add(1, Ordering::Relaxed)))
}

/// The standard output of `exe args`, or its standard error, trimmed, if it fails; an exit
/// code other than 0 and 1 is put in front of the message.
fn run_exe(exe: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let out = std::process::Command::new(exe)
        .args(args)
        .output()
        .expect("exe");
    let err = String::from_utf8_lossy(&out.stderr).trim().to_string();
    match out.status.code() {
        Some(0) => Ok(out.stdout),
        Some(1) => Err(err),
        c => Err(format!("[exit {c:?}] {err}")),
    }
}

fn rust() -> PathBuf {
    fixture::cedarc()
}

fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("cedarc-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// The output `cedarc args.. <out>` writes, or its message.
fn out_of(dir: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let out = fresh(dir, "out");
    let mut a = args.to_vec();
    a.push(out.to_str().unwrap());
    let r = run_exe(&rust(), &a).map(|_| std::fs::read(&out).unwrap());
    let _ = std::fs::remove_file(&out);
    r
}

/// `f` on each of `jobs` on `$CEDARC_DIFF_JOBS` threads (default 4), the jobs `heavy(i)` last,
/// each with no other job running.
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

/// The SHA-256 of `u64 len(p) ‖ p ‖ u64 len(l) ‖ l`, lengths little-endian.
fn hash_with_links(p: &[u8], l: &[u8]) -> Vec<u8> {
    let mut b = (p.len() as u64).to_le_bytes().to_vec();
    b.extend_from_slice(p);
    b.extend_from_slice(&(l.len() as u64).to_le_bytes());
    b.extend_from_slice(l);
    Sha256::digest(&b).to_vec()
}

/// The input files of one case, in `dir`.
struct Files {
    name: String,
    dir: PathBuf,
    /// The bytes of `policies.cedar` and of `links.json`, if the case has links.
    cedar: Vec<u8>,
    links: Option<Vec<u8>>,
}

impl Files {
    fn path(&self, f: &str) -> String {
        self.dir.join(f).to_str().unwrap().to_string()
    }
}

/// The forms, by name: the arguments after the mode, and the expected input hash.
fn forms(c: &Files) -> Vec<(&'static str, Vec<String>, Vec<u8>)> {
    let read = |f: &str| std::fs::read(c.dir.join(f)).unwrap();
    let mut cedar = vec![
        "--policies".into(),
        c.path("policies.cedar"),
        "--schema".into(),
        c.path("schema.cedarschema"),
    ];
    let cedar_hash = match &c.links {
        Some(l) => {
            cedar.extend(["--links".into(), c.path("links.json")]);
            hash_with_links(&c.cedar, l)
        }
        None => Sha256::digest(&c.cedar).to_vec(),
    };
    vec![
        (
            "input.pb",
            vec![c.path("input.pb")],
            Sha256::digest(read("input.pb")).to_vec(),
        ),
        ("cedar", cedar, cedar_hash),
        (
            "json",
            vec![
                "--policies".into(),
                c.path("policies.json"),
                "--schema".into(),
                c.path("schema.json"),
            ],
            Sha256::digest(read("policies.json")).to_vec(),
        ),
        (
            "pb",
            vec![
                "--policies".into(),
                c.path("policies.pb"),
                "--schema".into(),
                c.path("schema.pb"),
            ],
            Sha256::digest(read("policies.pb")).to_vec(),
        ),
        (
            "cesc",
            vec![
                "--policies".into(),
                c.path("policies.pb"),
                "--trusted-cesc".into(),
                c.path("schema.cesc"),
            ],
            Sha256::digest(read("policies.pb")).to_vec(),
        ),
    ]
}

/// The `schema` forms: the arguments after `schema` (after `--schema` for the first).
fn schema_forms(c: &Files) -> Vec<(&'static str, Vec<String>)> {
    vec![
        ("input.pb", vec![c.path("input.pb")]),
        (
            "cedar",
            vec!["--schema".into(), c.path("schema.cedarschema")],
        ),
        ("json", vec!["--schema".into(), c.path("schema.json")]),
        ("pb", vec!["--schema".into(), c.path("schema.pb")]),
    ]
}

/// Write the input files of `f` in `dir`.
fn write_files(f: &fixture::Fixture, dir: PathBuf) -> Result<Files, String> {
    std::fs::create_dir_all(&dir).unwrap();
    let w = |name: &str, b: &[u8]| std::fs::write(dir.join(name), b).unwrap();
    w(
        "input.pb",
        &validation_request(&f.schema, &f.policies).map_err(|e| e.to_string())?,
    );
    w("policies.cedar", f.policies_text.as_bytes());
    let json = f.policies.clone().to_json().map_err(|e| e.to_string())?;
    w(
        "policies.json",
        serde_json::to_string(&json).unwrap().as_bytes(),
    );
    let links = match &json["templateLinks"] {
        serde_json::Value::Array(a) if !a.is_empty() => {
            let b = serde_json::to_vec_pretty(a).unwrap();
            w("links.json", &b);
            Some(b)
        }
        _ => None,
    };
    w(
        "policies.pb",
        &f.policies.encode().map_err(|e| e.to_string())?,
    );
    w("schema.cedarschema", f.schema_text.as_bytes());
    let (frag, _) =
        SchemaFragment::from_cedarschema_str(&f.schema_text).map_err(|e| e.to_string())?;
    let sj = frag.to_json_value().map_err(|e| e.to_string())?;
    w(
        "schema.json",
        serde_json::to_string(&sj).unwrap().as_bytes(),
    );
    w("schema.pb", &f.schema.encode().map_err(|e| e.to_string())?);
    let ks = cedarc::convert::schema(f.schema.as_ref())?;
    w("schema.cesc", &cedarc::compile_schema(&ks)?);
    Ok(Files {
        name: f.name.clone(),
        dir,
        cedar: f.policies_text.as_bytes().to_vec(),
        links,
    })
}

#[test]
fn formats_agree() {
    let dir = tmp("formats");
    let mut bad = Vec::new();
    let mut cases = Vec::new();
    for (i, c) in fixture::tested_cases(0).into_iter().enumerate() {
        match c
            .map_err(|(n, e)| format!("{n}: does not load: {e}"))
            .and_then(|f| write_files(&f, dir.join(i.to_string())))
        {
            Ok(c) => cases.push(c),
            Err(e) => bad.push(e),
        }
    }
    let nlinks = cases.iter().filter(|c| c.links.is_some()).count();

    // The `ValidationRequest` form first, timed; then the other forms, those of a heavy case
    // alone.
    let t = std::time::Instant::now();
    const MODES: [&str; 3] = ["full", "decision", "schema"];
    let args = |c: &Files, m: &str, form: usize| -> Vec<String> {
        let mut a = match (form, m) {
            (0, _) => vec![format!("--{m}")],
            (_, "schema") => vec!["schema".to_string()],
            _ => vec!["compile".to_string(), format!("--{m}")],
        };
        if m == "schema" {
            a.extend(schema_forms(c)[form].1.clone());
        } else {
            a.extend(forms(c)[form].1.clone());
        }
        a
    };
    let run = |a: &[String]| {
        let t = std::time::Instant::now();
        let a: Vec<&str> = a.iter().map(String::as_str).collect();
        (out_of(&dir, &a), t.elapsed().as_millis())
    };
    let base_jobs: Vec<(usize, &str)> = (0..cases.len())
        .flat_map(|c| MODES.map(|m| (c, m)))
        .collect();
    let base = pool(&base_jobs, |_| false, |&(c, m)| run(&args(&cases[c], m, 0)));
    let slow: Vec<bool> = (0..cases.len())
        .map(|c| (0..3).any(|k| base[c * 3 + k].1 > HEAVY_MS))
        .collect();
    let jobs: Vec<(usize, &str, usize)> = base_jobs
        .iter()
        .flat_map(|&(c, m)| (1..5).map(move |form| (c, m, form)))
        .filter(|&(_, m, form)| m != "schema" || form < 4)
        .collect();
    let other = pool(
        &jobs,
        |i| slow[jobs[i].0],
        |&(c, m, form)| run(&args(&cases[c], m, form)).0,
    );
    let compile_s = t.elapsed().as_secs();

    let (mut same, mut hashes) = (0, 0);
    for (i, &(c, m, form)) in jobs.iter().enumerate() {
        let case = &cases[c];
        let (fname, _, hash) = &forms(case)[form];
        let r = &base[c * 3 + MODES.iter().position(|x| *x == m).unwrap()].0;
        let o = &other[i];
        let what = format!("{} --{m} {fname}", case.name);
        match (r, o) {
            (Ok(r), Ok(o)) if m == "schema" => {
                if r == o {
                    same += 1;
                } else {
                    bad.push(format!("{what}: the compiled schemas differ"));
                }
            }
            (Ok(r), Ok(o)) => {
                let mask = |b: &[u8]| {
                    let mut b = b.to_vec();
                    b[HASH].fill(0);
                    b
                };
                if mask(r) == mask(o) {
                    same += 1;
                } else {
                    bad.push(format!("{what}: the artifacts differ outside the hash"));
                }
                if o[HASH] == hash[..] {
                    hashes += 1;
                } else {
                    bad.push(format!("{what}: the hash is not the SHA-256 of the input"));
                }
            }
            (Err(x), Err(y)) if x == y => same += 1,
            _ => bad.push(format!(
                "{what}: input.pb form {:?}, this form {:?}",
                r.as_ref().err(),
                o.as_ref().err()
            )),
        }
    }
    // The hash of the `ValidationRequest` form.
    for (i, &(c, m)) in base_jobs.iter().enumerate() {
        if let (Ok(b), true) = (&base[i].0, m != "schema") {
            if b[HASH] != forms(&cases[c])[0].2[..] {
                bad.push(format!(
                    "{} --{m} input.pb: the hash is not the SHA-256 of input.pb",
                    cases[c].name
                ));
            }
            hashes += 1;
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!(
        "{} cases ({nlinks} with links.json, {compile_s} s): {same} of {} outputs of the Cedar text, JSON and \
         protobuf forms equal to the input.pb form's (artifacts outside the hash); {hashes} hashes checked; {} differ",
        cases.len(),
        jobs.len(),
        bad.len()
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
    assert_eq!(
        cases.len(),
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
    assert_eq!(nlinks, 3, "expected 3 cases with links");
}

const SCHEMA: &str = r#"entity User; entity Doc;
action view appliesTo { principal: User, resource: Doc };"#;
const POLICIES: &str = r#"permit(principal == User::"a", action, resource);
permit(principal == ?principal, action == Action::"view", resource);"#;
const LINKS: &str = r#"[{"templateId": "policy1", "newId": "l0", "values": {"?principal": {"type": "User", "id": "b"}}}]"#;

#[test]
fn flags() {
    let dir = tmp("formats-flags");
    let p = |f: &str| dir.join(f).to_str().unwrap().to_string();
    let w = |f: &str, b: &[u8]| std::fs::write(dir.join(f), b).unwrap();
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let mut ps = PolicySet::from_str(POLICIES).unwrap();
    let base = ps.clone();
    ps.link(
        PolicyId::new("policy1"),
        PolicyId::new("l0"),
        HashMap::from([(
            SlotId::principal(),
            EntityUid::from_str(r#"User::"b""#).unwrap(),
        )]),
    )
    .unwrap();
    w("p.cedar", POLICIES.as_bytes());
    w("p.txt", POLICIES.as_bytes());
    w("links.json", LINKS.as_bytes());
    w(
        "p.json",
        serde_json::to_string(&ps.clone().to_json().unwrap())
            .unwrap()
            .as_bytes(),
    );
    w("s.cedarschema", SCHEMA.as_bytes());
    let (frag, _) = SchemaFragment::from_cedarschema_str(SCHEMA).unwrap();
    w(
        "s.json",
        serde_json::to_string(&frag.to_json_value().unwrap())
            .unwrap()
            .as_bytes(),
    );
    w("s.data", &std::fs::read(dir.join("s.json")).unwrap());
    w("input.pb", &validation_request(&schema, &ps).unwrap());
    w("base.pb", &validation_request(&schema, &base).unwrap());
    w("bad.cedar", b"permit(principal");
    w(
        "bad.json",
        b"[{\"templateId\": \"nope\", \"newId\": \"l1\", \"values\": {}}]",
    );
    let mask = |b: Vec<u8>| {
        let mut b = b;
        b[HASH].fill(0);
        b
    };
    let ok = |args: &[&str]| out_of(&dir, args).unwrap_or_else(|e| panic!("{args:?}: {e}"));
    let err = |args: &[&str]| out_of(&dir, args).expect_err(&format!("{args:?} succeeds"));
    let (pc, pt, pj, sc, sj, sd, lj) = (
        p("p.cedar"),
        p("p.txt"),
        p("p.json"),
        p("s.cedarschema"),
        p("s.json"),
        p("s.data"),
        p("links.json"),
    );

    let reference = ok(&["--full", "--payload", "hi", &p("input.pb")]);
    let cedar = ok(&[
        "compile",
        "--full",
        "--payload",
        "hi",
        "--policies",
        &pc,
        "--schema",
        &sc,
        "--links",
        &lj,
    ]);
    assert_eq!(mask(cedar.clone()), mask(reference.clone()));
    let pcb = POLICIES.as_bytes();
    assert_eq!(cedar[HASH], hash_with_links(pcb, LINKS.as_bytes())[..]);
    // Flag order, and the format overrides.
    let reordered = ok(&[
        "compile",
        "--links",
        &lj,
        "--schema",
        &sc,
        "--policies",
        &pc,
        "--payload",
        "hi",
        "--full",
    ]);
    assert_eq!(reordered, cedar);
    let over = ok(&[
        "compile",
        "--full",
        "--payload",
        "hi",
        "--policies-format",
        "cedar",
        "--policies",
        &pt,
        "--schema-format",
        "json",
        "--schema",
        &sd,
        "--links",
        &lj,
    ]);
    assert_eq!(over, cedar);
    let json = ok(&[
        "compile",
        "--full",
        "--payload",
        "hi",
        "--policies",
        &pj,
        "--schema",
        &sj,
    ]);
    assert_eq!(mask(json.clone()), mask(reference));
    assert_eq!(json[HASH], Sha256::digest(std::fs::read(&pj).unwrap())[..]);
    // Without links: the hash is the SHA-256 of the policies file.
    let nolinks = ok(&["compile", "--decision", "--policies", &pc, "--schema", &sc]);
    assert_eq!(
        mask(nolinks.clone()),
        mask(ok(&["--decision", &p("base.pb")]))
    );
    assert_eq!(nolinks[HASH], Sha256::digest(pcb)[..]);
    // `schema` takes the schema file as `--schema`.
    let cesc = ok(&["--schema", &p("input.pb")]);
    assert_eq!(ok(&["schema", "--schema", &sc]), cesc);
    assert_eq!(
        ok(&["schema", "--schema-format", "json", "--schema", &sd]),
        cesc
    );

    // `--trusted-cesc`: the schema from the `.cesc`, the same artifact as `--schema`.
    let cs = p("c.cesc");
    w("c.cesc", &cesc);
    let from_cesc = ok(&[
        "compile",
        "--full",
        "--payload",
        "hi",
        "--policies",
        &pc,
        "--trusted-cesc",
        &cs,
        "--links",
        &lj,
    ]);
    assert_eq!(from_cesc, cedar);
    let mut bad = cesc.clone();
    let last = bad.len() - 1;
    bad[last / 2] ^= 1;
    w("bad.cesc", &bad);

    // `--relink` reads `links.json` as it reads `links.pb`.
    let art = ok(&["--full", &p("base.pb")]);
    w("a.cepa", &art);
    w("s.cesc", &cesc);
    let mut lpb = PolicySet::new();
    lpb.add_template(base.template(&PolicyId::new("policy1")).unwrap().clone())
        .unwrap();
    lpb.link(
        PolicyId::new("policy1"),
        PolicyId::new("l0"),
        HashMap::from([(
            SlotId::principal(),
            EntityUid::from_str(r#"User::"b""#).unwrap(),
        )]),
    )
    .unwrap();
    w("links.pb", &lpb.encode().unwrap());
    let rel = |l: &str| out_of(&dir, &["--relink", &p("a.cepa"), &p("s.cesc"), l]);
    let rpb = rel(&p("links.pb")).unwrap();
    assert_eq!(rel(&lj).unwrap(), rpb);
    let bj = p("bad.json");
    assert!(rel(&bj).unwrap_err().contains("nope"), "{:?}", rel(&bj));

    // Errors. The Rust-only forms are not Lean forms: the old spelling is a usage error.
    let usage = |args: &[&str]| assert!(err(args).starts_with("usage:"), "{args:?}: {}", err(args));
    usage(&["--full", "--policies", &pc, "--schema", &sc]);
    usage(&["--schema", "--schema", &sc]);
    usage(&[
        "compile",
        "--full",
        "--policies",
        &pc,
        "--schema",
        &sc,
        "--policies",
        &pc,
    ]);
    usage(&[
        "compile",
        "--full",
        "--policies",
        &pc,
        "--schema",
        &sc,
        "--bogus",
        "x",
    ]);
    usage(&[
        "compile",
        "--full",
        "--decision",
        "--policies",
        &pc,
        "--schema",
        &sc,
    ]);
    usage(&["schema", "--schema", &sc, "--policies", &pc]);
    usage(&["schema", "--schema", &sc, "--links", &lj]);
    usage(&["schema", "--compiled-schema", &cs, "--policies", &pc]);
    let msg = |args: &[&str], want: &str| {
        let e = err(args);
        assert!(
            e.contains(want),
            "{args:?}: {e:?} does not contain {want:?}"
        );
    };
    msg(
        &["compile", "--full", "--policies", &pc],
        "missing --schema",
    );
    msg(
        &["compile", "--full", "--schema", &sc],
        "missing --policies",
    );
    msg(
        &["compile", "--policies", &pc, "--schema", &sc],
        "missing --full or --decision",
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pc,
            "--schema",
            &sc,
            "--trusted-cesc",
            &cs,
        ],
        "exclusive",
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pc,
            "--trusted-cesc",
            &cs,
            "--schema-format",
            "json",
        ],
        "does not apply",
    );
    msg(&["schema"], "missing --schema");
    msg(
        &["compile", "--full", "--policies", &pc, "--schema"],
        "missing the output file",
    );
    msg(
        &["compile", "--full", "--policies", &pt, "--schema", &sc],
        "cannot tell the format of",
    );
    msg(
        &["compile", "--full", "--policies", &pc, "--schema", &sd],
        "use --schema-format",
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pc,
            "--schema",
            &sc,
            "--policies-format",
            "yaml",
        ],
        "unknown format yaml",
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pj,
            "--schema",
            &sj,
            "--links",
            &lj,
        ],
        "--links is only read with Cedar text",
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &p("bad.cedar"),
            "--schema",
            &sc,
        ],
        &format!("cannot parse {}", p("bad.cedar")),
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pc,
            "--schema",
            &sc,
            "--links",
            &bj,
        ],
        &format!("cannot parse {bj}"),
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pc,
            "--schema-format",
            "pb",
            "--schema",
            &sc,
        ],
        &format!("cannot parse {sc}"),
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &p("missing.cedar"),
            "--schema",
            &sc,
        ],
        "cannot read",
    );
    msg(
        &[
            "compile",
            "--full",
            "--policies",
            &pc,
            "--trusted-cesc",
            &p("bad.cesc"),
        ],
        &format!("{}: compiled schema", p("bad.cesc")),
    );

    // `--help` and `--version` print to standard output and exit 0.
    for a in ["-h", "--help", "-V", "--version"] {
        let o = std::process::Command::new(rust()).arg(a).output().unwrap();
        assert!(
            o.status.success() && o.stderr.is_empty() && !o.stdout.is_empty(),
            "{a}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `cedarc::compile`, given the hash of the protobuf file, returns the bytes of the command line
/// on that file, in both kinds, and `compile_schema_from` those of `cedarc schema`.
#[test]
fn library_agrees_with_cli() {
    let dir = tmp("formats-lib");
    let p = |f: &str| dir.join(f).to_str().unwrap().to_string();
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let ps = PolicySet::from_str(POLICIES).unwrap();
    std::fs::write(dir.join("p.pb"), ps.encode().unwrap()).unwrap();
    std::fs::write(dir.join("s.cedarschema"), SCHEMA).unwrap();
    let bytes = std::fs::read(dir.join("p.pb")).unwrap();
    let hash: [u8; 32] = cedarc::input_hash(&bytes, None).try_into().unwrap();
    for (flag, kind) in [
        ("--full", cedarc::Kind::Full),
        ("--decision", cedarc::Kind::Decision),
    ] {
        let cli = out_of(
            &dir,
            &[
                "compile",
                flag,
                "--policies",
                &p("p.pb"),
                "--schema",
                &p("s.cedarschema"),
            ],
        )
        .unwrap();
        assert_eq!(
            cedarc::compile(&ps, &schema, kind, hash).unwrap(),
            cli,
            "{flag}"
        );
    }
    let cli = out_of(&dir, &["schema", "--schema", &p("s.cedarschema")]).unwrap();
    assert_eq!(cedarc::compile_schema_from(&schema).unwrap(), cli);
    let _ = std::fs::remove_dir_all(&dir);
}
