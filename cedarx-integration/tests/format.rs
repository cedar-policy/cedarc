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

//! The two decoders of the compiled policy set on mutated compiled policy sets.
//!
//! For each fixture (`cedarx_integration::fixture`), the full and the decision
//! compiled policy sets are compiled with `cedarc`, then mutated (one byte replaced, one
//! bit flipped, one byte incremented or decremented, a byte inserted, a
//! truncation). Each mutant is given to the Rust decoder
//! (`UncheckedPolicySet::from_bytes`, of either kind) and to the Lean decoder
//! (`cedarx-spec --decode`, `spec/Cli/Decode.lean`), which re-encodes what it
//! decoded with `Wire.encodePolicySet`.
//!
//! The Rust decoder also verifies the program, so it rejects more than the
//! Lean decoder. The test checks the other direction, which the rules of
//! `docs/BYTECODE_DESIGN.md` §4.3 need: every mutant the Rust decoder accepts
//! is decoded by the Lean decoder and re-encodes to the same bytes. A mutant
//! that decodes to something encoded by other bytes is a field with a second
//! encoding; one that only Rust accepts is a compiled policy set the two runtimes do not
//! agree on.
//!
//! A fixture with templates (`tax_preparer` of cedar-examples, with the links of
//! `fixture::with_links`) gives compiled policy sets with the links section, whose
//! mutants are checked the same way.
//!
//! `decoders_measure_the_same` checks, on the compiled policy sets of every bench case,
//! that the two decoders give each program the same size, in instructions and
//! in literal bytes, the measures of the limits of `docs/BYTECODE_DESIGN.md`
//! §4.5 (`cedarx-spec --limits`).
//!
//! `limits_at_the_boundary` checks that both decoders accept a compiled policy
//! set of `POLICY_SET_MAX` bytes, and reject one of `POLICY_SET_MAX + 1` bytes
//! and a program with no instruction.
//!
//! Requires `cedarx-spec`
//! (`lake build cedarx-spec` in `spec/`), or `$CEDARX_SPEC`. `FORMAT_MUTANTS` sets the
//! number of mutants per compiled policy set (default 200).

use cedarx_integration::fixture;

use std::path::{Path, PathBuf};
use std::process::Command;

use cedarx::{Program, UncheckedPolicySet, kind};
use cedarx_kernel::{CepaError, DecodeError, VerifyError};
use fixture::Rng;

/// One mutant of `b`.
fn mutate(r: &mut Rng, b: &[u8]) -> Vec<u8> {
    let mut m = b.to_vec();
    let i = r.below(m.len());
    match r.below(6) {
        0 => m[i] = r.below(256) as u8,
        1 => m[i] ^= 1 << r.below(8),
        2 => m[i] = m[i].wrapping_add(1),
        3 => m[i] = m[i].wrapping_sub(1),
        4 => m.insert(i, r.below(256) as u8),
        _ => m.truncate(i),
    }
    m
}

/// `cedarx-spec --decode` on `files`: one line per file.
fn lean_decode(spec: &Path, files: &[PathBuf]) -> Vec<String> {
    let mut out = Vec::new();
    for chunk in files.chunks(500) {
        let o = Command::new(spec)
            .arg("--decode")
            .args(chunk)
            .output()
            .expect("cedarx-spec");
        assert!(
            o.status.success(),
            "cedarx-spec: {}",
            String::from_utf8_lossy(&o.stderr)
        );
        let s = String::from_utf8(o.stdout).unwrap();
        let lines: Vec<String> = s.lines().map(str::to_string).collect();
        assert_eq!(lines.len(), chunk.len(), "cedarx-spec: {s}");
        out.extend(lines);
    }
    out
}

fn rust_accepts(b: &[u8]) -> bool {
    UncheckedPolicySet::<kind::FullProgram>::from_bytes(b).is_ok()
        || UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(b).is_ok()
}

#[test]
fn decoders_agree_on_mutants() {
    let spec = fixture::lean_exe("CEDARX_SPEC", "cedarx-spec");
    assert!(
        spec.exists(),
        "{} not found; build cedarx-spec",
        spec.display()
    );
    let per: usize = std::env::var("FORMAT_MUTANTS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(200);
    let dir = std::env::temp_dir().join(format!("cedarx-format-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut r = Rng(0x5eed_f0f0);
    let mut files = Vec::new();
    let mut origin = Vec::new();
    let mut with_links = 0;
    for d in fixture::fixture_dirs() {
        let f = fixture::load(&d, 0);
        let (full, dec) = f.artifacts().unwrap();
        if !UncheckedPolicySet::<kind::FullProgram>::from_bytes(&full)
            .unwrap()
            .templates()
            .is_empty()
        {
            with_links += 2;
        }
        for (k, b) in [("full", full), ("decision", dec)] {
            // The compiled policy set itself, then its mutants.
            let mut ms = vec![b.clone()];
            ms.extend((0..per).map(|_| mutate(&mut r, &b)));
            for (j, m) in ms.into_iter().enumerate() {
                let p = dir.join(format!("{}-{k}-{j}.cepa", f.name.replace('/', "_")));
                std::fs::write(&p, &m).unwrap();
                files.push(p);
                origin.push((format!("{} {k} #{j}", f.name), m));
            }
        }
    }
    let lean = lean_decode(&spec, &files);
    let (mut both, mut rust_only, mut lean_only, mut second) = (0, Vec::new(), 0, Vec::new());
    for ((name, m), l) in origin.iter().zip(&lean) {
        let rust = rust_accepts(m);
        let is_original = name.ends_with(" #0");
        if is_original {
            assert!(
                rust && l == "ok",
                "{name}: the compiled artifact: rust {rust}, lean {l}"
            );
        }
        match (rust, l.as_str()) {
            (true, "ok") => both += 1,
            (true, "reencodes") => second.push(name.clone()),
            (true, _) => rust_only.push(format!("{name}: {l}")),
            (false, "ok") => lean_only += 1,
            (false, "reencodes") => second.push(format!("{name} (lean only)")),
            (false, _) => {}
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(with_links > 0, "no fixture artifact with the links section");
    eprintln!(
        "{with_links} of the compiled artifacts have the links section ({} mutants each)",
        per
    );
    eprintln!(
        "{} artifacts: {both} accepted by both decoders, {lean_only} by the Lean decoder only, \
         {} by the Rust decoder only, {} decoded to another encoding",
        files.len(),
        rust_only.len(),
        second.len()
    );
    assert!(
        rust_only.is_empty(),
        "accepted by the Rust decoder only:\n{}",
        rust_only.join("\n")
    );
    assert!(
        second.is_empty(),
        "a second encoding:\n{}",
        second.join("\n")
    );
}

#[test]
fn decoders_measure_the_same() {
    let spec = fixture::lean_exe("CEDARX_SPEC", "cedarx-spec");
    assert!(
        spec.exists(),
        "{} not found; build cedarx-spec",
        spec.display()
    );
    let dir = std::env::temp_dir().join(format!("cedarx-limits-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut files, mut rust, mut blocks) = (Vec::new(), Vec::new(), 0);
    for (i, c) in fixture::bench_cases(0).into_iter().enumerate() {
        let Ok(f) = c else { continue };
        let Ok((full, dec)) = f.artifacts() else {
            continue;
        };
        for (k, b) in [("full", full), ("decision", dec)] {
            let p = dir.join(format!("{i}-{k}.cepa"));
            std::fs::write(&p, &b).unwrap();
            let s = cedarx_kernel::decode_policy_set(&b).unwrap();
            let line = |name: &str, q: &Program| {
                format!(
                    "limits {} {name} {} {}",
                    p.display(),
                    q.ops.len(),
                    q.lits.len()
                )
            };
            rust.push(line("main", &s.prog));
            for (j, t) in s.links.templates.iter().enumerate() {
                rust.push(line(&format!("t{j}"), &t.prog));
            }
            if let Some(q) = &s.links.forbids {
                rust.push(line("forbids", q));
            }
            blocks += s.links.templates.len();
            files.push(p);
        }
    }
    let o = Command::new(&spec)
        .arg("--limits")
        .args(&files)
        .output()
        .expect("cedarx-spec");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        o.status.success(),
        "cedarx-spec: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    let lean = String::from_utf8(o.stdout).unwrap();
    assert!(blocks > 0, "no artifact with templates");
    eprintln!(
        "{} artifacts, {} programs ({blocks} template blocks)",
        files.len(),
        rust.len()
    );
    assert_eq!(lean.lines().collect::<Vec<_>>(), rust);
}

/// A compiled policy set of kind decision with no policy whose program has an arena of one
/// string of `n` bytes and the instructions `ops`.
fn one_program(n: usize, ops: &[u8], nops: u32) -> Vec<u8> {
    use cedarx_kernel::{TAG_STR, cepa};
    let mut b = b"CEPA".to_vec();
    b.extend_from_slice(&cepa::CEPA_VERSION.to_le_bytes());
    b.extend_from_slice(&[0; 2 * cepa::HASH_LEN]);
    b.extend_from_slice(&[0; 12]); // payload, sections, policies
    b.push(cedarx_kernel::KIND_DECISION);
    b.extend_from_slice(&1u32.to_le_bytes());
    b.extend_from_slice(&((n + 5) as u32).to_le_bytes());
    b.push(TAG_STR);
    b.extend_from_slice(&(n as u32).to_le_bytes());
    b.resize(b.len() + n, b'a');
    b.extend_from_slice(&nops.to_le_bytes());
    b.extend_from_slice(ops);
    b
}

#[test]
fn limits_at_the_boundary() {
    let spec = fixture::lean_exe("CEDARX_SPEC", "cedarx-spec");
    assert!(
        spec.exists(),
        "{} not found; run `lake build cedarx-spec`",
        spec.display()
    );
    // `pshint 0; mkrec_ [k]; haltpg`: the key "k" takes 6 bytes in the literal arena.
    let mut ops = vec![1];
    ops.extend_from_slice(&[0; 8]);
    ops.extend_from_slice(&[29, 1, 0, 0, 0, 1, 1, 0, 0, 0, b'k', 53]);
    // A compiled policy set of `POLICY_SET_MAX` bytes, and one of one byte more: the literal
    // arena takes the bytes that the rest of the file leaves.
    let max = cedarx_kernel::cepa::POLICY_SET_MAX;
    let n = max - one_program(0, &ops, 3).len();
    let dir = std::env::temp_dir().join(format!("cedarx-boundary-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, b) in [
        ("at", one_program(n, &ops, 3)),
        ("above", one_program(n + 1, &ops, 3)),
        ("empty", one_program(0, &[], 0)),
    ] {
        let p = dir.join(format!("{name}.cepa"));
        std::fs::write(&p, &b).unwrap();
        let rust = cedarx_kernel::decode_policy_set(&b);
        drop(b);
        match (name, &rust) {
            // the arena of `n` bytes plus the `str` header and the key "k"
            ("at", Ok(s)) => assert_eq!(s.prog.lits.len(), n + 11),
            ("above", Err(CepaError::TooLarge(m))) => assert_eq!(*m, max + 1),
            ("empty", Err(CepaError::Decode(DecodeError::Verify(_, VerifyError::Size)))) => {}
            _ => panic!("{name}: rust {:?}", rust.err()),
        }
        let o = Command::new(&spec)
            .arg("--limits")
            .arg(&p)
            .output()
            .expect("cedarx-spec");
        let _ = std::fs::remove_file(&p);
        let lean = String::from_utf8(o.stdout).unwrap();
        let want = match name {
            "at" => format!("limits {} main 3 {}", p.display(), n + 11),
            "above" => format!(
                "error {} a compiled policy set of {} bytes, above the limit of {max} bytes",
                p.display(),
                max + 1
            ),
            _ => format!("error {} program: no instruction", p.display()),
        };
        assert_eq!(lean.trim_end(), want, "{name}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
