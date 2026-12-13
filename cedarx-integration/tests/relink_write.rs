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

//! `cedarc::relink` on the artifacts the Lean `cedarc --full|--decision` writes for
//! the cases of `docs/DESIGN.md` §6 with templates (`fixture::tested_cases`, with the
//! cedar-benchmarking tasks of `$CEDAR_BENCHMARKING_CORPUS`, read in place), and the compiled schema
//! of Lean `cedarc --schema`. For each kind: a relink with no link added or removed writes
//! the artifact again; removing every link and adding them back in order writes it again;
//! removing the first link and adding it back moves its row and header entry to the end;
//! and the error of each check of `compileRelink` has its Lean message. The comparison with
//! the Lean `cedarc --relink` is in `cli_diff.rs`. Needs `cedarc` built (`cd spec && lake build cedarc`),
//! or its path in `$CEDARC_LEAN`.

use cedarx_integration::{compile_schema_bytes, fixture};

use std::process::Command;

use cedar_policy::proto::models;
use cedar_policy::proto::traits::Protobuf;
use cedarc::{RelinkError, relink};
use cedarc_kernel::relink::split_artifact;
use cedarx::cedar::validation_request;
use prost::Message;

fn lean(exe: &std::path::Path, args: &[&str]) {
    let out = Command::new(exe).args(args).output().expect("Lean exe");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn links_pb(templates: &[models::TemplateBody], links: &[models::Policy]) -> Vec<u8> {
    models::PolicySet {
        templates: templates.to_vec(),
        links: links.to_vec(),
    }
    .encode_to_vec()
}

fn err(r: Result<Vec<u8>, RelinkError>) -> String {
    match r {
        Ok(_) => "accepted".to_string(),
        Err(RelinkError::Parse(e)) => format!("parse: {e}"),
        Err(RelinkError::Static(id)) => format!("{id} is a static policy"),
        Err(RelinkError::Relink(e)) => e,
    }
}

#[test]
fn relink_lean_artifacts() {
    let cedarc = fixture::require_lean_exe("CEDARC_LEAN", "cedarc");
    let dir = std::env::temp_dir().join(format!("cedarc-relink-write-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (other_schema, _) = cedar_policy::Schema::from_cedarschema_str(
        "entity U; action a appliesTo { principal: U, resource: U };",
    )
    .unwrap();
    let other_cesc = compile_schema_bytes(&other_schema).unwrap();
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
        let set = models::PolicySet::decode(&f.policies.encode().unwrap()[..]).unwrap();
        if !set.links.iter().any(|l| l.is_template_link) {
            continue;
        }
        nt += 1;
        let links: Vec<models::Policy> = set
            .links
            .iter()
            .filter(|l| l.is_template_link)
            .cloned()
            .collect();
        let ids: Vec<String> = links.iter().map(|l| l.link_id.clone().unwrap()).collect();
        let pb = validation_request(&f.schema, &f.policies).expect("ValidationRequest");
        let path = dir.join(format!("{i}.pb"));
        std::fs::write(&path, &pb).unwrap();
        let p = path.to_str().unwrap();
        let cesc_path = dir.join(format!("{i}.cesc"));
        lean(&cedarc, &["--schema", p, cesc_path.to_str().unwrap()]);
        let cesc = std::fs::read(&cesc_path).unwrap();
        let none = links_pb(&set.templates, &[]);
        let all = links_pb(&set.templates, &links);
        let mut errs = Vec::new();
        for k in ["full", "decision"] {
            let out = dir.join(format!("{i}.{k}"));
            lean(&cedarc, &[&format!("--{k}"), p, out.to_str().unwrap()]);
            let art = std::fs::read(&out).unwrap();
            match relink(&art, &cesc, &none, &[]) {
                Ok(b) if b == art => {}
                r => errs.push(format!(
                    "{k}: identity relink: {}",
                    err(r.map(|_| Vec::new()))
                )),
            }
            let rm: Vec<&str> = ids.iter().map(|s| s.as_str()).collect();
            match relink(&art, &cesc, &all, &rm) {
                Ok(b) if b == art => {}
                r => errs.push(format!(
                    "{k}: remove and add all: {}",
                    err(r.map(|_| Vec::new()))
                )),
            }
            match relink(
                &art,
                &cesc,
                &links_pb(&set.templates, &links[..1]),
                &rm[..1],
            ) {
                Ok(b) => {
                    let s = split_artifact(&b).ok().expect("split");
                    let mut want = ids[1..].to_vec();
                    want.push(ids[0].clone());
                    let got: Vec<String> = s
                        .links
                        .rows
                        .iter()
                        .map(|r| String::from_utf8(r.id.clone()).unwrap())
                        .collect();
                    let np = s.policies.len();
                    let head: Vec<String> = s.policies[np - got.len()..]
                        .iter()
                        .map(|p| String::from_utf8(p.0.clone()).unwrap())
                        .collect();
                    if got != want || head != want || b == art {
                        errs.push(format!("{k}: moving the first link: rows {got:?}"));
                    }
                }
                r => errs.push(format!("{k}: moving the first link: {}", err(r))),
            }
            let mut checks: Vec<(&str, String, String)> = Vec::new();
            let mut expect = |what: &'static str, r: Result<Vec<u8>, RelinkError>, msg: &str| {
                checks.push((what, err(r), msg.to_string()));
            };
            expect(
                "unknown removed id",
                relink(&art, &cesc, &none, &["no such link"]),
                "link no such link is not in the artifact",
            );
            expect(
                "a kept link added",
                relink(&art, &cesc, &all, &[]),
                &format!("link {} is a link", ids[0]),
            );
            expect(
                "added twice",
                relink(&art, &cesc, &[all.clone(), all.clone()].concat(), &rm),
                &format!("link {} is added twice", ids[0]),
            );
            if let Some(s) = set.links.iter().find(|l| !l.is_template_link) {
                expect(
                    "static in the links",
                    relink(&art, &cesc, &links_pb(&set.templates, &set.links), &[]),
                    &format!("{} is a static policy", s.template_id),
                );
                let mut l = links[0].clone();
                l.link_id = Some(s.template_id.clone());
                expect(
                    "id of a static policy",
                    relink(&art, &cesc, &links_pb(&[], &[l]), &[]),
                    &format!("link {} is a static policy", s.template_id),
                );
            }
            let mut l = links[0].clone();
            l.link_id = Some(l.template_id.clone() + "x");
            l.template_id = "no such template".to_string();
            expect(
                "unknown template",
                relink(&art, &cesc, &links_pb(&[], &[l]), &[]),
                "templateId no such template not found",
            );
            let mut l = links[0].clone();
            l.link_id = Some("fresh".to_string());
            l.principal_euid = None;
            l.resource_euid = None;
            let e = err(relink(&art, &cesc, &links_pb(&[], &[l]), &[]));
            let slot = if links[0].principal_euid.is_some() {
                "?principal"
            } else {
                "?resource"
            };
            expect(
                "missing slot",
                Err(RelinkError::Relink(e)),
                &format!("link fresh: missing binding for slot {slot}"),
            );
            let mut l = links[0].clone();
            l.link_id = Some("fresh".to_string());
            let bad_uid = models::EntityUid {
                ty: Some(models::Name {
                    id: "NoSuchType".to_string(),
                    path: Vec::new(),
                }),
                eid: "e".to_string(),
            };
            if l.principal_euid.is_some() {
                l.principal_euid = Some(bad_uid);
            } else {
                l.resource_euid = Some(bad_uid);
            }
            expect(
                "invalid uid",
                relink(&art, &cesc, &links_pb(&[], &[l]), &[]),
                "link fresh: { ty := { id := \"NoSuchType\", path := [] }, eid := \"e\" } is not a valid uid",
            );
            expect(
                "another schema",
                relink(&art, &other_cesc, &none, &[]),
                "the compiled schema is for another schema",
            );
            for (what, e, msg) in checks {
                if e != msg {
                    errs.push(format!("{k}: {what}: {e:?}, expected {msg:?}"));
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
