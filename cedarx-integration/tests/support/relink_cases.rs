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

//! The relink inputs of `cedarx/tests/relink.rs` on a case with templates, run through two
//! relinks (the Lean `cedarc --relink` and a Rust one), with their outputs compared. Used by
//! `template_diff.rs` (the Rust relink is `cedarc::relink`) and `cli_diff.rs` (the Rust
//! binary). Each test that includes this file declares `mod fixture`.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{EntityUid, PolicyId, PolicySet, SlotId};
use cedarc_kernel::wire::SECTION_LINK_TYPES;

use crate::fixture;

/// A relink: the artifact, the compiled schema, the links message and the removed ids to the
/// relinked artifact, or the message the tool prints.
pub type Relink<'a> = &'a (dyn Fn(&[u8], &[u8], &[u8], &[&str]) -> Result<Vec<u8>, String> + Sync);

/// A file name in `dir` that no other call uses.
pub fn fresh(dir: &Path, ext: &str) -> PathBuf {
    static N: AtomicUsize = AtomicUsize::new(0);
    dir.join(format!("{}.{ext}", N.fetch_add(1, Ordering::Relaxed)))
}

/// The standard output of `exe args`, or its standard error, trimmed, if it fails; an exit
/// code other than 0 and 1 is put in front of the message.
pub fn run_exe(exe: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let out = Command::new(exe).args(args).output().expect("exe");
    let err = String::from_utf8_lossy(&out.stderr).trim().to_string();
    match out.status.code() {
        Some(0) => Ok(out.stdout),
        Some(1) => Err(err),
        c => Err(format!("[exit {c:?}] {err}")),
    }
}

/// `None` if `a` and `b` agree: equal bytes, equal messages, or both fail to parse the links
/// (prost's and Lean's parse messages differ), or both print the usage, the Rust tool with a
/// second line for the forms on Cedar's formats. Else the difference.
pub fn compare(a: &Result<Vec<u8>, String>, b: &Result<Vec<u8>, String>) -> Option<String> {
    match (a, b) {
        (Ok(x), Ok(y)) if x == y => None,
        (Ok(x), Ok(y)) => {
            let d = x
                .iter()
                .zip(y.iter())
                .position(|(p, q)| p != q)
                .unwrap_or(x.len().min(y.len()));
            Some(format!(
                "bytes differ at {d} (lean {} bytes, rust {})",
                x.len(),
                y.len()
            ))
        }
        (Err(x), Err(y)) if x == y => None,
        (Err(x), Err(y)) if x.starts_with("usage:") && y.lines().next() == Some(x.as_str()) => None,
        (Err(x), Err(y))
            if x.starts_with("cedarc: cannot parse") && y.starts_with("cedarc: cannot parse") =>
        {
            None
        }
        (Err(x), Err(y)) => Some(format!("messages differ: lean {x:?}, rust {y:?}")),
        (Ok(_), Err(e)) => Some(format!("rust fails: {e}")),
        (Err(e), Ok(_)) => Some(format!("lean fails: {e}")),
    }
}

/// `exe --relink` on files in `dir`, the links file name in its messages
/// (`Cli/Cedarc.lean`) replaced by `<links.pb>`.
pub fn exe_relink(
    exe: &Path,
    dir: &Path,
    art: &[u8],
    cesc: &[u8],
    lpb: &[u8],
    rm: &[&str],
) -> Result<Vec<u8>, String> {
    let (a, s, l, o) = (
        fresh(dir, "cepa"),
        fresh(dir, "cesc"),
        fresh(dir, "pb"),
        fresh(dir, "cepa"),
    );
    std::fs::write(&a, art).unwrap();
    std::fs::write(&s, cesc).unwrap();
    std::fs::write(&l, lpb).unwrap();
    let mut args = vec!["--relink"];
    for r in rm {
        args.push("--remove");
        args.push(r);
    }
    args.extend([
        a.to_str().unwrap(),
        s.to_str().unwrap(),
        l.to_str().unwrap(),
        o.to_str().unwrap(),
    ]);
    let r = run_exe(exe, &args).map(|_| std::fs::read(&o).unwrap());
    for p in [&a, &s, &l, &o] {
        let _ = std::fs::remove_file(p);
    }
    r.map_err(|e| e.replace(l.to_str().unwrap(), "<links.pb>"))
}

/// Both relinks: the Lean result, and `None` if the two agree, else the difference.
fn relink_both(
    lean: Relink,
    rust: Relink,
    art: &[u8],
    cesc: &[u8],
    lpb: &[u8],
    rm: &[&str],
) -> (Result<Vec<u8>, String>, Option<String>) {
    let l = lean(art, cesc, lpb, rm);
    let d = compare(&l, &rust(art, cesc, lpb, rm));
    (l, d)
}

/// A link: its id, its template id and its slot uids.
#[derive(Clone)]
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

/// The links message: the templates of `base`, and `adds`.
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

fn enc(ps: &PolicySet) -> Vec<u8> {
    ps.encode().unwrap()
}

fn unlinked(ps: &PolicySet, ids: &[PolicyId]) -> PolicySet {
    let mut ps = ps.clone();
    for id in ids {
        ps.unlink(id.clone()).unwrap();
    }
    ps
}

/// The base of a case: its set without the second half of its links; and all its links.
fn base_links(f: &fixture::Fixture) -> (PolicySet, Vec<Link>) {
    let pool = links_of(&f.policies);
    let rm: Vec<PolicyId> = pool[pool.len() / 2..]
        .iter()
        .map(|l| l.id.clone())
        .collect();
    (unlinked(&f.policies, &rm), pool)
}

/// The base of a case: its set without the second half of its links.
pub fn base_of(f: &fixture::Fixture) -> PolicySet {
    base_links(f).0
}

/// The random relinks of `cedarx/tests/relink.rs` (`sequence`), from `art`, the artifact of
/// the base of kind `k`; each step relinks the Lean output of the step before. Returns the
/// number of steps compared; a difference goes into `bad`.
pub fn sequence(
    lean: Relink,
    rust: Relink,
    f: &fixture::Fixture,
    cesc: &[u8],
    mut art: Vec<u8>,
    k: &str,
    bad: &mut Vec<String>,
) -> usize {
    let (mut cur, pool) = base_links(f);
    let mut rng = fixture::Rng(0x9E37_79B9_7F4A_7C15);
    let mut fresh_id = 0usize;
    for step in 0..6 {
        let current = links_of(&cur);
        let nrm = rng.below(4).min(current.len());
        let mut rm: Vec<PolicyId> = Vec::new();
        while rm.len() < nrm {
            let id = rng.pick(&current).id;
            if !rm.contains(&id) {
                rm.push(id);
            }
        }
        let key = |l: &Link| {
            let mut v: Vec<(String, String)> = l
                .vals
                .iter()
                .map(|(k, u)| (k.to_string(), u.to_string()))
                .collect();
            v.sort();
            (l.tid.to_string(), v)
        };
        let kept: BTreeSet<_> = current
            .iter()
            .filter(|l| !rm.contains(&l.id))
            .map(key)
            .collect();
        let free: Vec<&Link> = pool.iter().filter(|l| !kept.contains(&key(l))).collect();
        let nadd = rng.below(6).min(free.len());
        let mut adds: Vec<Link> = Vec::new();
        let mut used = BTreeSet::new();
        while adds.len() < nadd {
            let i = rng.below(free.len());
            if used.insert(i) {
                let mut l = free[i].clone();
                l.id = PolicyId::new(format!("{}#r{fresh_id}", l.tid));
                fresh_id += 1;
                adds.push(l);
            }
        }
        if step == 1
            && let Some(id) = rm.first()
        {
            adds.push(current.iter().find(|l| &l.id == id).unwrap().clone());
        }
        let ids: Vec<String> = rm.iter().map(|i| i.to_string()).collect();
        let ids: Vec<&str> = ids.iter().map(|s| s.as_str()).collect();
        let (l, d) = relink_both(
            lean,
            rust,
            &art,
            cesc,
            &enc(&links_set(&f.policies, &adds)),
            &ids,
        );
        if let Some(d) = d {
            bad.push(format!("{} {k} sequence step {step}: {d}", f.name));
        }
        match l {
            Ok(b) => art = b,
            Err(e) => {
                bad.push(format!(
                    "{} {k} sequence step {step}: lean fails: {e}",
                    f.name
                ));
                return step + 1;
            }
        }
        cur = unlinked(&cur, &rm);
        for l in &adds {
            cur.link(l.tid.clone(), l.id.clone(), l.vals.clone())
                .unwrap();
        }
    }
    6
}

/// Each candidate link alone (`cedarx/tests/relink.rs`, `candidates`), on 4 threads.
/// Returns the numbers of candidates the Lean relink accepts and rejects.
pub fn candidates(
    lean: Relink,
    rust: Relink,
    f: &fixture::Fixture,
    cesc: &[u8],
    art: &[u8],
    bad: &mut Vec<String>,
) -> (usize, usize) {
    let mut extra = vec![EntityUid::from_str(r#"UndeclaredZz::"x""#).unwrap()];
    let mut actions: Vec<EntityUid> = f.schema.actions().cloned().collect();
    actions.sort();
    extra.extend(actions.into_iter().take(2));
    let cands = fixture::link_candidates(&f.schema, &f.entities, &f.policies, &extra).unwrap();
    let chunk = cands.len().div_ceil(4).max(1);
    let res: Vec<(usize, usize, Vec<String>)> = std::thread::scope(|s| {
        let hs: Vec<_> = cands
            .chunks(chunk)
            .map(|cs| {
                std::thread::Builder::new()
                    .stack_size(1 << 26)
                    .spawn_scoped(s, move || {
                        let (mut acc, mut rej, mut bad) = (0, 0, Vec::new());
                        for (tid, vals, _) in cs {
                            let l = Link {
                                id: PolicyId::new("candidate"),
                                tid: tid.clone(),
                                vals: vals.clone(),
                            };
                            let (r, d) = relink_both(
                                lean,
                                rust,
                                art,
                                cesc,
                                &enc(&links_set(&f.policies, &[l])),
                                &[],
                            );
                            if r.is_ok() {
                                acc += 1
                            } else {
                                rej += 1
                            }
                            if let Some(d) = d {
                                bad.push(format!("{} candidate {tid} {vals:?}: {d}", f.name));
                            }
                        }
                        (acc, rej, bad)
                    })
                    .unwrap()
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let (mut acc, mut rej) = (0, 0);
    for (a, r, b) in res {
        acc += a;
        rej += r;
        bad.extend(b);
    }
    (acc, rej)
}

/// `art` without its section `id` (`cedarx/tests/relink.rs`, `without_section`).
fn without_section(art: &[u8], id: u32) -> Vec<u8> {
    let u32_at = |p: usize| u32::from_le_bytes(art[p..p + 4].try_into().unwrap());
    let mut p = 4 + 4 + 32 + 32;
    p += 4 + u32_at(p) as usize;
    let count_at = p;
    let n = u32_at(p);
    p += 4;
    let mut out = art[..p].to_vec();
    for _ in 0..n {
        let len = u32_at(p + 4) as usize;
        if u32_at(p) != id {
            out.extend_from_slice(&art[p..p + 8 + len]);
        }
        p += 8 + len;
    }
    out.extend_from_slice(&art[p..]);
    out[count_at..count_at + 4].copy_from_slice(&(n - 1).to_le_bytes());
    out
}

/// The error cases of `cedarx/tests/relink.rs` (`errors`) on `art`, the artifact of the base
/// of kind `k`; `static_art` is an artifact without templates, `other_cesc` the compiled
/// schema of another schema. Returns the number compared.
#[allow(clippy::too_many_arguments)]
pub fn errors(
    lean: Relink,
    rust: Relink,
    f: &fixture::Fixture,
    cesc: &[u8],
    other_cesc: &[u8],
    art: &[u8],
    static_art: &[u8],
    k: &str,
    bad: &mut Vec<String>,
) -> usize {
    let (base, pool) = base_links(f);
    let current = links_of(&base);
    let spare = pool[current.len()..].first().unwrap_or(&pool[0]).clone();
    let with_id = |id: &str| Link {
        id: PolicyId::new(id),
        ..spare.clone()
    };
    let none = enc(&links_set(&f.policies, &[]));
    #[allow(clippy::type_complexity)]
    let mut cases: Vec<(&str, Vec<u8>, Vec<u8>, Vec<String>, &[u8])> = Vec::new();
    cases.push((
        "unknown removed id",
        art.to_vec(),
        none.clone(),
        vec!["no such link".into()],
        cesc,
    ));
    if let Some(p) = base.policies().find(|p| p.is_static()) {
        cases.push((
            "id of a static policy",
            art.to_vec(),
            enc(&links_set(&f.policies, &[with_id(p.id().as_ref())])),
            vec![],
            cesc,
        ));
        let mut statics = links_set(&f.policies, &[]);
        statics.add(p.clone()).unwrap();
        cases.push((
            "static policy in the links",
            art.to_vec(),
            enc(&statics),
            vec![],
            cesc,
        ));
    }
    let tpl = f.policies.template(&spare.tid).unwrap();
    let tid = base.templates().next().unwrap().id().clone();
    let mut named = PolicySet::new();
    named
        .add_template(tpl.new_id(PolicyId::new("copy")))
        .unwrap();
    named
        .link(PolicyId::new("copy"), tid, spare.vals.clone())
        .unwrap();
    cases.push(("id of a template", art.to_vec(), enc(&named), vec![], cesc));
    if let Some(l) = current.first() {
        cases.push((
            "id of a remaining link",
            art.to_vec(),
            enc(&links_set(&f.policies, &[with_id(l.id.as_ref())])),
            vec![],
            cesc,
        ));
    }
    let one = enc(&links_set(&f.policies, &[with_id("twice")]));
    cases.push((
        "one id added twice",
        art.to_vec(),
        [one.clone(), one].concat(),
        vec![],
        cesc,
    ));
    let mut other = links_set(&f.policies, &[]);
    other
        .add_template(
            base.templates()
                .next()
                .unwrap()
                .new_id(PolicyId::new("no such template")),
        )
        .unwrap();
    other
        .link(
            PolicyId::new("no such template"),
            PolicyId::new("x"),
            spare.vals.clone(),
        )
        .unwrap();
    cases.push(("unknown template", art.to_vec(), enc(&other), vec![], cesc));
    cases.push((
        "no section 2",
        without_section(art, SECTION_LINK_TYPES),
        none.clone(),
        vec![],
        cesc,
    ));
    cases.push((
        "another schema",
        art.to_vec(),
        none.clone(),
        vec![],
        other_cesc,
    ));
    cases.push((
        "no templates",
        static_art.to_vec(),
        none.clone(),
        vec![],
        cesc,
    ));
    cases.push((
        "links not a message",
        art.to_vec(),
        vec![0xff],
        vec![],
        cesc,
    ));
    for (what, a, lpb, rm, s) in &cases {
        let rm: Vec<&str> = rm.iter().map(|r| r.as_str()).collect();
        let (l, d) = relink_both(lean, rust, a, s, lpb, &rm);
        if l.is_ok() {
            bad.push(format!("{} {k} {what}: the Lean relink succeeds", f.name));
        }
        if let Some(d) = d {
            bad.push(format!("{} {k} {what}: {d}", f.name));
        }
    }
    cases.len()
}
