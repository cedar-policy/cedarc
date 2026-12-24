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

//! The reader of the compiled policy set of `cedarc relink` on the compiled policy sets the Lean
//! `cedarc` writes (`--full`, `--decision`) for the cases of `docs/DESIGN.md` §6
//! (`fixture::tested_cases`, with the cedar-benchmarking tasks of `$CEDAR_BENCHMARKING_CORPUS`,
//! read in place). For a case with templates, `split_policy_set` accepts both compiled policy sets
//! and gives the metadata (SHA-256 of the policies file, the schema id `cedarc-dump --schema-id`
//! prints), the kind, the links' rows (the ids and templates of the input's links, in order) and,
//! on the full kind, no forbids program; `decode_link_types` of section 2 gives the slot ids of
//! `link_types_entries_with` and signatures that `encode_link_types` writes back to the same bytes;
//! another version or magic is rejected. For a case without templates the reader returns
//! `NoLinksSection`. Needs `cedarc` and `cedarc-dump` built
//! (`cd spec && lake build cedarc cedarc-dump`), or their paths in `$CEDARC_LEAN` and
//! `$CEDARC_DUMP`.

use cedarx_integration::fixture;
mod support;

use std::process::Command;

use cedarc::from_pb;
use cedarc_kernel::authorizer::{enc_sigs, link_types_entries_with, template_info_live};
use cedarc_kernel::bytecode::Kind;
use cedarc_kernel::err::ReadErr;
use cedarc_kernel::relink::{decode_link_types, split_policy_set};
use cedarc_kernel::wire::{SECTION_LINK_TYPES, encode_link_types};
use cedarx::cedar::validation_request;
use fixture::PbInputs;
use sha2::{Digest, Sha256};
use support::ir_read::read_schema_id;

fn lean(exe: &std::path::Path, args: &[impl AsRef<std::ffi::OsStr>]) -> Vec<u8> {
    let out = Command::new(exe).args(args).output().expect("Lean exe");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

#[test]
fn lean_artifacts_split() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dump = fixture::require_lean_exe("CEDARC_DUMP", "cedarc-dump");
    let dir = std::env::temp_dir().join(format!("cedarc-relink-read-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut n, mut nt, mut bad) = (0, 0, Vec::new());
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
        let pbs = PbInputs::write(&dir, &i.to_string(), &f.schema, &f.policies).unwrap();
        let input = from_pb(&pb).expect("from_pb");
        let inp = &input.tinput;
        let mut errs = Vec::new();
        if inp.templates.is_empty() {
            let out = dir.join(format!("{i}.full"));
            lean(&cedarc, &pbs.args("full", &out));
            let b = std::fs::read(&out).unwrap();
            if !matches!(split_policy_set(&b), Err(ReadErr::NoLinksSection)) {
                errs.push("no NoLinksSection without templates".to_string());
            }
        } else {
            nt += 1;
            let sid = read_schema_id(&String::from_utf8(lean(&dump, &["--schema-id", p])).unwrap());
            let infos: Vec<_> = (inp.templates.iter())
                .map(|(_, t)| template_info_live(t, &input.schema).0)
                .collect();
            let expected_types = link_types_entries_with(&inp.templates, &infos, &input.schema);
            for k in ["full", "decision"] {
                let out = dir.join(format!("{i}.{k}"));
                lean(&cedarc, &pbs.args(k, &out));
                let mut b = std::fs::read(&out).unwrap();
                match split_policy_set(&b) {
                    Err(_) => errs.push(format!("{k}: split_policy_set fails")),
                    Ok(s) => {
                        if s.md.hash != Sha256::digest(&pbs.policies_bytes).to_vec()
                            || s.md.schema_id != sid
                        {
                            errs.push(format!("{k}: hash or schema id differs"));
                        }
                        if !matches!(
                            (k, &s.kind),
                            ("full", Kind::Full) | ("decision", Kind::Decision)
                        ) {
                            errs.push(format!("{k}: kind differs"));
                        }
                        if k == "full" && !s.links.forbids.is_empty() {
                            errs.push(format!("{k}: forbids on the full kind"));
                        }
                        if s.policies.len() != inp.statics.len() + inp.links.len() {
                            errs.push(format!("{k}: {} header entries", s.policies.len()));
                        }
                        let rows = &s.links.rows;
                        let ts = &s.links.templates;
                        if ts.len() != inp.templates.len()
                            || rows.len() != inp.links.len()
                            || rows.iter().zip(&inp.links).any(|(r, l)| {
                                r.id != l.id
                                    || ts[r.tpl].id != l.template_id
                                    || r.uids.len() != l.slot_env.len()
                            })
                        {
                            errs.push(format!("{k}: templates or rows differ from the input"));
                        }
                        match s
                            .md
                            .sections
                            .iter()
                            .find(|(id, _)| *id == SECTION_LINK_TYPES)
                        {
                            None => errs.push(format!("{k}: no link types section")),
                            Some((_, sec)) => match decode_link_types(sec, ts) {
                                Err(_) => errs.push(format!("{k}: decode_link_types fails")),
                                Ok(es) => {
                                    let same = es.len() == expected_types.len()
                                        && es
                                            .iter()
                                            .zip(&expected_types)
                                            .all(|((sl, _), (esl, _))| sl == esl);
                                    let enc: Vec<_> = es
                                        .iter()
                                        .map(|(sl, sg)| (sl.clone(), enc_sigs(sg)))
                                        .collect();
                                    if !same
                                        || !matches!(encode_link_types(&enc), Ok(ref e) if e == sec)
                                    {
                                        errs.push(format!("{k}: link types differ"));
                                    }
                                }
                            },
                        }
                    }
                }
                b[4] = 2;
                if !matches!(split_policy_set(&b), Err(ReadErr::CepaVersion(2))) {
                    errs.push(format!("{k}: version 2 is accepted"));
                }
                b[0] = b'X';
                if !matches!(split_policy_set(&b), Err(ReadErr::NotCepa)) {
                    errs.push(format!("{k}: a bad magic is accepted"));
                }
            }
        }
        eprintln!(
            "{}: {}",
            f.name,
            if errs.is_empty() {
                "ok".to_string()
            } else {
                errs.join(", ")
            }
        );
        if !errs.is_empty() {
            bad.push(format!("{}: {}", f.name, errs.join(", ")));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    eprintln!("{n} cases, {nt} with templates, {} failures", bad.len());
    assert_eq!(
        n,
        fixture::EXPECTED_BENCH_CASES,
        "expected the {} cases of docs/DESIGN.md §6 (CEDAR_EXAMPLES and CEDAR_BENCHMARKING_CORPUS set?)",
        fixture::EXPECTED_BENCH_CASES
    );
    assert!(nt > 0, "no case with templates");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
