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

//! Link validity (`spec/CedarcSpec/Exec/Template.lean`), through the Lean
//! executable `cedarx-template-check` (`lake build cedarx-template-check` in
//! `spec/`, or `$CEDARX_TEMPLATE_CHECK`).
//!
//! `lean_link_check`: on every fixture and every cedar-benchmarking task (read in
//! place, `fixture::load_benchmarking`), templates made from the static policies, linked to
//! candidate uids: `linkValid` must agree with `validatePolicy` on the linked
//! policy, and `failEnvs` with the environments where the trueified template does
//! not typecheck.
//!
//! `cedar_policy_templates`: templates T1–T8 on a small schema, checked by Lean and
//! by cedar-policy 4.16 (`Validator::validate`, strict) as templates and per link.
//! cedar-policy is not the reference: the two are expected to differ in both
//! directions (`docs/DESIGN.md` §9.3). The test asserts that the Lean
//! check agrees with `validatePolicy` on every link, and the two known differences:
//! cedar-policy accepts the links of T4 and T5 to `Action::"nope"`, which Lean
//! rejects for their uid; cedar-policy rejects T1, whose link to `Admin::"a"` Lean
//! accepts. It also asserts that both reject the links of T4 and T5 to
//! `Color::"green"`, a non-member of an enumeration. It prints the comparison table.

use cedarx_integration::{compile_bytes, compile_schema_bytes, fixture};

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;
use std::process::Command;
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{
    EntityUid, PolicyId, PolicySet, Schema, SlotId, Template, ValidationMode, Validator,
};
use cedarx::cedar;

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("cedarx-templates-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// The `summary` line's numbers.
fn summary(out: &str) -> Vec<usize> {
    let line = out
        .lines()
        .find(|l| l.starts_with("summary "))
        .unwrap_or_else(|| panic!("no summary line in:\n{out}"));
    line.split_whitespace()
        .skip(1)
        .map(|n| n.parse().unwrap())
        .collect()
}

#[test]
fn lean_link_check() {
    let exe = fixture::require_lean_exe("CEDARX_TEMPLATE_CHECK", "cedarx-template-check");
    let mut fixtures = Vec::new();
    for r in fixture::cases(1) {
        match r {
            Ok(f) => fixtures.push(f),
            Err((n, e)) => println!("{n}: skipped, {e}"),
        }
    }
    let dir = temp_dir("bench");
    let mut files = Vec::new();
    for (i, f) in fixtures.iter().enumerate() {
        let p = dir.join(format!("{i:03}.pb"));
        std::fs::write(
            &p,
            cedar::validation_request(&f.schema, &f.policies).unwrap(),
        )
        .unwrap();
        println!("{} {}", p.file_name().unwrap().to_string_lossy(), f.name);
        files.push(p);
    }
    let out = Command::new(&exe).args(&files).output().unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    print!("{stdout}");
    eprint!("{}", String::from_utf8_lossy(&out.stderr));
    let s = summary(&stdout);
    assert_eq!(s[0], fixtures.len());
    assert_eq!(s[6], 0, "mismatches");
    assert!(out.status.success());
}

const SCHEMA: &str = r#"
entity Group;
entity User in [Group] { age: Long };
entity Admin { level: Long };
entity Folder;
entity Doc in [Folder] { owner: User };
entity Color enum ["red", "blue"];
action read appliesTo { principal: [User, Admin], resource: [Doc, Folder] };
action paint appliesTo { principal: [User], resource: [Color] };
"#;

const TEMPLATES: &[(&str, &str)] = &[
    (
        "T1",
        r#"permit(principal == ?principal, action == Action::"read", resource) when { principal.level > 1 };"#,
    ),
    (
        "T2",
        r#"permit(principal in ?principal, action, resource) when { principal.age > 3 };"#,
    ),
    (
        "T3",
        r#"permit(principal == ?principal, action, resource in ?resource) when { resource.owner == principal };"#,
    ),
    (
        "T4",
        r#"permit(principal is User in ?principal, action, resource) when { true };"#,
    ),
    (
        "T5",
        r#"permit(principal, action, resource == ?resource) when { false };"#,
    ),
    (
        "T6",
        r#"permit(principal == ?principal, action == Action::"read", resource) when { true || Bogus::"x" == resource };"#,
    ),
    (
        "T7",
        r#"permit(principal in ?principal, action, resource in ?resource) when { principal.age > 3 && resource.owner == principal };"#,
    ),
    (
        "T8",
        r#"permit(principal == ?principal, action == Action::"read", resource) when { principal.age > 3 && false };"#,
    ),
];

const CANDIDATES: &[&str] = &[
    r#"User::"u""#,
    r#"Admin::"a""#,
    r#"Group::"g""#,
    r#"Doc::"d""#,
    r#"Folder::"f""#,
    r#"Color::"red""#,
    r#"Color::"green""#,
    r#"Action::"read""#,
    r#"Action::"nope""#,
    r#"Bogus::"x""#,
];

/// One `link` line of the executable.
struct Link {
    template: String,
    slots: Vec<(String, String)>,
    flags: BTreeMap<String, bool>,
}

fn parse_link(l: &str) -> Link {
    let mut it = l.split_whitespace().skip(1);
    let template = it.next().unwrap().to_string();
    let mut slots = Vec::new();
    let mut flags = BTreeMap::new();
    for tok in it {
        let (k, v) = tok.split_once('=').unwrap();
        if k.starts_with('?') {
            slots.push((k.to_string(), v.to_string()));
        } else {
            flags.insert(k.to_string(), v == "true");
        }
    }
    Link {
        template,
        slots,
        flags,
    }
}

fn cedar_policy_ok(v: &Validator, ps: &PolicySet) -> bool {
    v.validate(ps, ValidationMode::Strict).validation_passed()
}

/// Per template: links, Lean validate, Lean validatePolicy (= accepted),
/// cedar-policy on the template, cedar-policy links, cedar-policy only, Lean only.
type Row = (usize, usize, usize, bool, usize, usize, usize);

#[test]
fn cedar_policy_templates() {
    let exe = fixture::require_lean_exe("CEDARX_TEMPLATE_CHECK", "cedarx-template-check");
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let validator = Validator::new(schema.clone());
    let mut all = PolicySet::new();
    let mut templates = HashMap::new();
    for (id, src) in TEMPLATES {
        let t = Template::parse(Some(PolicyId::new(*id)), *src).unwrap();
        all.add_template(t.clone()).unwrap();
        templates.insert(id.to_string(), t);
    }
    let dir = temp_dir("hand");
    let vr = dir.join("vr.pb");
    let ps = dir.join("ps.pb");
    std::fs::write(
        &vr,
        cedar::validation_request(&schema, &PolicySet::new()).unwrap(),
    )
    .unwrap();
    std::fs::write(&ps, all.encode().unwrap()).unwrap();
    let out = Command::new(&exe)
        .arg("--templates")
        .arg(&vr)
        .arg(&ps)
        .args(CANDIDATES)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    eprint!("{}", String::from_utf8_lossy(&out.stderr));
    for l in stdout.lines().filter(|l| !l.starts_with("link ")) {
        println!("{l}");
    }
    assert!(out.status.success(), "{stdout}");
    assert_eq!(summary(&stdout)[6], 0, "mismatches");

    let links: Vec<Link> = stdout
        .lines()
        .filter(|l| l.starts_with("link "))
        .map(parse_link)
        .collect();
    let mut rows: BTreeMap<String, Row> = BTreeMap::new();
    for (id, t) in &templates {
        let mut alone = PolicySet::new();
        alone.add_template(t.clone()).unwrap();
        rows.insert(
            id.clone(),
            (0, 0, 0, cedar_policy_ok(&validator, &alone), 0, 0, 0),
        );
    }
    let mut cp_link = HashMap::new();
    for l in &links {
        let lean = l.flags["accepted"];
        // E1: the executable's own check, repeated.
        assert_eq!(
            lean, l.flags["validatePolicy"],
            "{} {:?}",
            l.template, l.slots
        );
        let mut ps = PolicySet::new();
        ps.add_template(templates[&l.template].clone()).unwrap();
        let vals: HashMap<SlotId, EntityUid> = l
            .slots
            .iter()
            .map(|(k, v)| {
                let s = if k == "?principal" {
                    SlotId::principal()
                } else {
                    SlotId::resource()
                };
                (s, EntityUid::from_str(v).unwrap())
            })
            .collect();
        let cp = ps
            .link(PolicyId::new(&l.template), PolicyId::new("l"), vals)
            .is_ok()
            && cedar_policy_ok(&validator, &ps);
        let key: Vec<String> = l.slots.iter().map(|(k, v)| format!("{k}={v}")).collect();
        cp_link.insert(
            (l.template.clone(), key.join(" ")),
            (cp, lean, l.flags["uidsValid"]),
        );
        let r = rows.get_mut(&l.template).unwrap();
        r.0 += 1;
        r.1 += l.flags["validate"] as usize;
        r.2 += lean as usize;
        r.4 += cp as usize;
        r.5 += (cp && !lean) as usize;
        r.6 += (lean && !cp) as usize;
    }
    println!(
        "{:<9} {:>5} {:>13} {:>27} {:>21} {:>17} {:>16} {:>9}",
        "template",
        "links",
        "Lean validate",
        "Lean validatePolicy (=acc.)",
        "cedar-policy template",
        "cedar-policy links",
        "cedar-policy only",
        "Lean only"
    );
    for (id, r) in &rows {
        println!(
            "{:<9} {:>5} {:>13} {:>27} {:>21} {:>17} {:>16} {:>9}",
            id,
            r.0,
            r.1,
            r.2,
            if r.3 { "accepted" } else { "rejected" },
            r.4,
            r.5,
            r.6
        );
    }
    assert_eq!(links.len(), 6 * 10 + 2 * 100, "links printed");

    // E2: the two differences with cedar-policy 4.16, and the link to a
    // non-member of an enumeration, which both reject.
    for t in ["T4", "T5"] {
        let slot = if t == "T4" { "?principal" } else { "?resource" };
        let u = r#"Action::"nope""#;
        let (cp, lean, uids) = cp_link[&(t.to_string(), format!("{slot}={u}"))];
        assert!(cp, "cedar-policy accepts {t} linked to {u}");
        assert!(!lean && !uids, "Lean rejects {t} linked to {u} for its uid");
        let u = r#"Color::"green""#;
        let (cp, lean, uids) = cp_link[&(t.to_string(), format!("{slot}={u}"))];
        assert!(!cp, "cedar-policy rejects {t} linked to {u}");
        assert!(!lean && !uids, "Lean rejects {t} linked to {u} for its uid");
    }
    assert!(!rows["T1"].3, "cedar-policy rejects T1");
    let (_, lean, _) = cp_link[&("T1".to_string(), r#"?principal=Admin::"a""#.to_string())];
    assert!(lean, "Lean accepts T1 linked to Admin::\"a\"");
}

fn template(id: &str) -> Template {
    let src = TEMPLATES.iter().find(|(t, _)| *t == id).unwrap().1;
    Template::parse(Some(PolicyId::new(id)), src).unwrap()
}

/// The first line of a `cedarc` error.
fn cedarc_error<K: cedarx::kind::Kind>(schema: &Schema, ps: &PolicySet) -> String {
    let e = compile_bytes::<K>(schema, ps).expect_err("cedarc accepts the set");
    e.to_string()
}

/// `cedarc` rejects, on both kinds, a template with no valid link (T6, even
/// unlinked) and a link that is not valid (T4 linked to `Color::"green"`,
/// a non-member of the enumeration `Color`).
#[test]
fn cedarc_rejects() {
    use cedarx::kind::{DecisionProgram as Decision, FullProgram as Full};
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let mut ps = PolicySet::new();
    ps.add_template(template("T6")).unwrap();
    for e in [
        cedarc_error::<Full>(&schema, &ps),
        cedarc_error::<Decision>(&schema, &ps),
    ] {
        assert!(e.contains("template T6 has no valid link"), "{e}");
    }
    let mut ps = PolicySet::new();
    ps.add_template(template("T4")).unwrap();
    let vals = HashMap::from([(
        SlotId::principal(),
        EntityUid::from_str(r#"Color::"green""#).unwrap(),
    )]);
    ps.link(PolicyId::new("T4"), PolicyId::new("L"), vals)
        .unwrap();
    for e in [
        cedarc_error::<Full>(&schema, &ps),
        cedarc_error::<Decision>(&schema, &ps),
    ] {
        assert!(e.contains("link L is not valid"), "{e}");
    }
}

/// A set with templates and links on the small schema, both kinds: the set with
/// only the link `L0` is loaded by `cedarx::PolicySet::from_bytes` (or
/// `from_bytes_with`) with the compiled schema, the stores are checked,
/// then the set with all the links is loaded by `reload` (or
/// `reload_with`). With the stores checked before the reload, the
/// responses are cedar-policy's on every request of the schema over the
/// entities.
#[test]
fn checked_with_links() {
    use cedarx::kind::{DecisionProgram as Decision, FullProgram as Full};
    use cedarx::{LoadedRequest, Vm};
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let mut ps = PolicySet::from_str(
        r#"forbid(principal == User::"v", action, resource);
           permit(principal, action == Action::"read", resource) when { principal is Admin };"#,
    )
    .unwrap();
    for t in ["T2", "T3", "T7"] {
        ps.add_template(template(t)).unwrap();
    }
    let uid = |s: &str| EntityUid::from_str(s).unwrap();
    let link = |ps: &mut PolicySet, t: &str, id: &str, p: Option<&str>, r: Option<&str>| {
        let mut vals = HashMap::new();
        if let Some(p) = p {
            vals.insert(SlotId::principal(), uid(p));
        }
        if let Some(r) = r {
            vals.insert(SlotId::resource(), uid(r));
        }
        ps.link(PolicyId::new(t), PolicyId::new(id), vals).unwrap();
    };
    link(&mut ps, "T2", "L0", Some(r#"Group::"g""#), None);
    let base = ps.clone();
    link(
        &mut ps,
        "T3",
        "L1",
        Some(r#"User::"u""#),
        Some(r#"Doc::"d""#),
    );
    link(
        &mut ps,
        "T3",
        "L2",
        Some(r#"User::"v""#),
        Some(r#"Doc::"e""#),
    );
    link(
        &mut ps,
        "T7",
        "L3",
        Some(r#"Group::"g""#),
        Some(r#"Doc::"d""#),
    );
    let entities = cedar_policy::Entities::from_json_str(
        r#"[
          {"uid": {"type": "User", "id": "u"}, "attrs": {"age": 5}, "parents": [{"type": "Group", "id": "g"}]},
          {"uid": {"type": "User", "id": "v"}, "attrs": {"age": 2}, "parents": [{"type": "Group", "id": "g"}]},
          {"uid": {"type": "Admin", "id": "a"}, "attrs": {"level": 2}, "parents": []},
          {"uid": {"type": "Group", "id": "g"}, "attrs": {}, "parents": []},
          {"uid": {"type": "Folder", "id": "f"}, "attrs": {}, "parents": []},
          {"uid": {"type": "Doc", "id": "d"}, "attrs": {"owner": {"type": "User", "id": "u"}},
           "parents": [{"type": "Folder", "id": "f"}]},
          {"uid": {"type": "Doc", "id": "e"}, "attrs": {"owner": {"type": "User", "id": "v"}},
           "parents": []}
        ]"#,
        Some(&schema),
    )
    .unwrap();
    let full = compile_bytes::<Full>(&schema, &ps).unwrap();
    let dec = compile_bytes::<Decision>(&schema, &ps).unwrap();
    let base_full = compile_bytes::<Full>(&schema, &base).unwrap();
    let base_dec = compile_bytes::<Decision>(&schema, &base).unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let requests = fixture::generate(&schema, &entities, &BTreeMap::new(), 10_000);
    assert!(requests.len() > 20);
    let authorizer = cedar_policy::Authorizer::new();
    let mut vm = Vm::new();
    for optims in [false, true] {
        let (mut set, mut dset) = if optims {
            (
                cedarx::PolicySet::<Full>::from_bytes_with(
                    &fixture::shared(&cesc),
                    &base_full,
                    &cedarx::LoadOptions { optimize: true },
                )
                .unwrap(),
                cedarx::PolicySet::<Decision>::from_bytes_with(
                    &fixture::shared(&cesc),
                    &base_dec,
                    &cedarx::LoadOptions { optimize: true },
                )
                .unwrap(),
            )
        } else {
            (
                cedarx::PolicySet::<Full>::from_bytes(&fixture::shared(&cesc), &base_full).unwrap(),
                cedarx::PolicySet::<Decision>::from_bytes(&fixture::shared(&cesc), &base_dec)
                    .unwrap(),
            )
        };
        assert_eq!(set.inner().links().len(), 1);
        // The stores are checked before the reload, for the same compiled schema.
        let store = set.check_store(cedar::store(&entities).unwrap()).unwrap();
        let dstore = dset.check_store(cedar::store(&entities).unwrap()).unwrap();
        if optims {
            set.reload_with(&full, &cedarx::LoadOptions { optimize: true })
                .unwrap();
            dset.reload_with(&dec, &cedarx::LoadOptions { optimize: true })
                .unwrap();
        } else {
            set.reload(&full).unwrap();
            dset.reload(&dec).unwrap();
        }
        assert_eq!(set.inner().templates().len(), 3);
        assert_eq!(set.inner().links().len(), 4);
        assert_eq!(set.inner().policies().len(), 6);
        let ids: Vec<u32> = set
            .inner()
            .metadata()
            .sections
            .iter()
            .map(|s| s.0)
            .collect();
        assert_eq!(ids, [cedarx_kernel::SECTION_LINK_TYPES]);
        for req in &requests {
            let exp = authorizer.is_authorized(req, &ps, &entities);
            let preq = LoadedRequest::new(&cedar::request(req).unwrap()).unwrap();
            let got = set.is_authorized_loaded(&mut vm, &store, &preq).unwrap();
            let allow = exp.decision() == cedar_policy::Decision::Allow;
            assert_eq!(got.decision == cedarx::Decision::Allow, allow, "{req}");
            let exp_det: BTreeSet<String> =
                exp.diagnostics().reason().map(|p| p.to_string()).collect();
            let got_det: BTreeSet<String> = got
                .determining
                .iter()
                .map(|&i| set.inner().policy(i).id.clone())
                .collect();
            assert_eq!(got_det, exp_det, "{req}");
            let d = dset.decide_loaded(&mut vm, &dstore, &preq).unwrap();
            assert_eq!(d == cedarx::Decision::Allow, allow, "decide, {req}");
        }
    }
}

/// The compiled policy set `cedarc` writes for the inputs `inp` with the program of `kind` (`full` or
/// `decision`), or `None` if it fails.
fn run_cedarc(cedarc: &std::path::Path, kind: &str, inp: &fixture::PbInputs) -> Option<Vec<u8>> {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = temp_dir(&format!("bytes-{n}"));
    let out = dir.join("out.cepa");
    let ok = Command::new(cedarc)
        .args(inp.args(kind, &out))
        .output()
        .unwrap()
        .status
        .success();
    let r = if ok {
        Some(std::fs::read(&out).unwrap())
    } else {
        None
    };
    std::fs::remove_dir_all(&dir).unwrap();
    r
}

/// Every case without templates (the fixtures and the cedar-benchmarking
/// tasks) compiles to the same bytes, both kinds, with the `cedarc` of
/// `$CEDARC_BASELINE` and the current one; or both reject it. The baseline must
/// have the command line of `cedarc/README.md` (`--schema`, `--policies`).
/// Skipped if the variable is not set.
#[test]
fn static_bytes_unchanged() {
    let Some(base) = std::env::var_os("CEDARC_BASELINE").map(PathBuf::from) else {
        eprintln!("static_bytes_unchanged: skipped, CEDARC_BASELINE is not set");
        return;
    };
    assert!(base.exists(), "{} not found", base.display());
    let cedarc = fixture::cedarc();
    assert!(
        cedarc.exists(),
        "{} not found; run `cargo build --release` in cedarc/",
        cedarc.display()
    );
    let cases: Vec<fixture::Fixture> = fixture::cases(1).into_iter().flatten().collect();
    let (mut same, mut rejected, mut templated) = (0, 0, 0);
    for f in &cases {
        if f.policies.templates().next().is_some() {
            templated += 1;
            continue;
        }
        // One input for both: cedar-policy's protobuf encoding is not
        // deterministic (the order of the policies), and the compiled policy set holds
        // the hash of the input.
        let dir = temp_dir("bytes-input");
        let input = fixture::PbInputs::write(&dir, "in", &f.schema, &f.policies).unwrap();
        let pairs = [
            (
                run_cedarc(&cedarc, "full", &input),
                run_cedarc(&base, "full", &input),
            ),
            (
                run_cedarc(&cedarc, "decision", &input),
                run_cedarc(&base, "decision", &input),
            ),
        ];
        std::fs::remove_dir_all(&dir).unwrap();
        for (k, (new, old)) in pairs.into_iter().enumerate() {
            match (new, old) {
                (Some(a), Some(b)) => {
                    assert!(a == b, "{} (kind {k}): the artifacts differ", f.name);
                    same += 1;
                }
                (None, None) => rejected += 1,
                (a, b) => panic!(
                    "{} (kind {k}): new cedarc ok: {}, baseline ok: {}",
                    f.name,
                    a.is_some(),
                    b.is_some()
                ),
            }
        }
    }
    eprintln!(
        "static_bytes_unchanged: {same} artifacts byte-identical, {rejected} rejected by both, \
         {templated} cases with templates not compared"
    );
    assert!(same > 0);
}
