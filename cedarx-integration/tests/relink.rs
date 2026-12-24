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

//! Relinking (`cedarc relink`, `spec/CedarcSpec/Exec/Relink.lean`), through
//! `cedarx_integration::relink_bytes`.
//!
//! On the bench cases with templates (`tax_preparer`, `hotel_chains/templated`, `sales_orgs/templated`), both kinds:
//!
//! * `sequences`: from the templates, the static policies and the first half of the
//!   links of `fixture::with_links`, a random sequence of relinks, each removing up
//!   to 3 links and adding up to 5 from those links. Each relinked compiled policy set is the
//!   input of the next relink, is byte-identical to the compiled policy set `cedarc` compiles
//!   from the cedar-policy set with the same links in the same order (input hash
//!   aside), and loads, by `PolicySet::from_bytes` and by
//!   `PolicySet::reload` / `reload_with` on one checked set. After
//!   the last step the responses agree with cedar-policy's on the case's requests.
//! * `candidates`: each candidate link of the Lean link check
//!   (`fixture::link_candidates`), added alone, is accepted iff the check accepts it.
//! * `errors`: the relinks that must fail fail, with the expected message.

use cedarx_integration::{compile_bytes, compile_schema_bytes, fixture, relink_bytes};

use std::collections::{BTreeSet, HashMap};
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{EntityUid, PolicyId, PolicySet, Schema, SlotId};
use cedarx::Vm;
use cedarx::kind::{DecisionProgram as Decision, FullProgram as Full, Kind};

const CASES: [&str; 3] = [
    "tax_preparer",
    "hotel_chains/templated",
    "sales_orgs/templated",
];

/// The requests of a case for the differential.
const MAX_REQUESTS: usize = 400;

fn cases() -> Vec<fixture::Fixture> {
    let mut out = Vec::new();
    for r in fixture::bench_cases(MAX_REQUESTS) {
        match r {
            Ok(f) if CASES.contains(&f.name.as_str()) => out.push(f),
            Ok(_) => {}
            Err((n, e)) if CASES.contains(&n.as_str()) => panic!("{n}: {e}"),
            Err(_) => {}
        }
    }
    let names: Vec<&str> = out.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names.len(), CASES.len(), "{names:?}");
    out
}

/// A link: its id, its template id and its slot uids.
#[derive(Clone, Debug)]
struct Link {
    id: PolicyId,
    tid: PolicyId,
    vals: HashMap<SlotId, EntityUid>,
}

/// The links of `ps`, in order.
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

/// The set of the links to add: the templates of `base`, and `adds`.
fn links_set(base: &PolicySet, adds: &[Link]) -> PolicySet {
    let mut ps = PolicySet::new();
    for t in base.templates() {
        ps.add_template(t.clone()).unwrap();
    }
    for l in adds {
        ps.link(l.tid.clone(), l.id.clone(), l.vals.clone())
            .unwrap_or_else(|e| panic!("link {}: {e}", l.id));
    }
    ps
}

/// `ps` without the links of ids in `ids`.
fn unlinked(ps: &PolicySet, ids: &[PolicyId]) -> PolicySet {
    let mut ps = ps.clone();
    for id in ids {
        ps.unlink(id.clone()).unwrap();
    }
    ps
}

/// `fresh` with the input hash (bytes 8 to 40) of `relinked`.
fn with_hash_of(mut fresh: Vec<u8>, relinked: &[u8]) -> Vec<u8> {
    fresh[8..40].copy_from_slice(&relinked[8..40]);
    fresh
}

fn relink(
    art: &[u8],
    cesc: &[u8],
    adds: &PolicySet,
    remove: &[PolicyId],
) -> Result<Vec<u8>, String> {
    let rm: Vec<String> = remove.iter().map(|i| i.to_string()).collect();
    let rm: Vec<&str> = rm.iter().map(|s| s.as_str()).collect();
    relink_bytes(art, cesc, adds, &rm).map_err(|e| e.to_string())
}

/// The base of a case: its set without the second half of its links.
fn base_of(f: &fixture::Fixture) -> (PolicySet, Vec<Link>) {
    let pool = links_of(&f.policies);
    let half = pool.len() / 2;
    let rm: Vec<PolicyId> = pool[half..].iter().map(|l| l.id.clone()).collect();
    (unlinked(&f.policies, &rm), pool)
}

/// The random relinks of one case and kind; returns the last compiled policy set and the
/// cedar-policy set it was compared with.
fn sequence<K: Kind>(f: &fixture::Fixture, cesc: &[u8], steps: usize) -> (Vec<u8>, PolicySet) {
    let (mut cur, pool) = base_of(f);
    let mut art = compile_bytes::<K>(&f.schema, &cur).unwrap();
    let mut rng = fixture::Rng(0x9E37_79B9_7F4A_7C15);
    let mut fresh_id = 0usize;
    let mut checked = cedarx::PolicySet::<K>::from_bytes(&fixture::shared(cesc), &art).unwrap();
    for step in 0..steps {
        let current = links_of(&cur);
        let nrm = rng.below(4).min(current.len());
        let mut rm: Vec<PolicyId> = Vec::new();
        while rm.len() < nrm {
            let id = rng.pick(&current).id;
            if !rm.contains(&id) {
                rm.push(id);
            }
        }
        // The pool links not current (by template and slots).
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
        // On the second step, a removed id is added again.
        if step == 1
            && let Some(id) = rm.first()
        {
            let l = current.iter().find(|l| &l.id == id).unwrap().clone();
            adds.push(l);
        }
        let out = relink(&art, cesc, &links_set(&f.policies, &adds), &rm)
            .unwrap_or_else(|e| panic!("{} {} step {step}: {e}", f.name, K::NAME));
        cur = unlinked(&cur, &rm);
        for l in &adds {
            cur.link(l.tid.clone(), l.id.clone(), l.vals.clone())
                .unwrap();
        }
        let fresh = compile_bytes::<K>(&f.schema, &cur).unwrap();
        assert!(
            with_hash_of(fresh, &out) == out,
            "{} {} step {step}: the relinked artifact differs from a compile",
            f.name,
            K::NAME
        );
        cedarx::UncheckedPolicySet::<K>::from_bytes(&out).unwrap();
        if step % 2 == 0 {
            checked.reload(&out).unwrap();
        } else {
            checked
                .reload_with(&out, &cedarx::LoadOptions { optimize: true })
                .unwrap();
        }
        assert_eq!(
            checked.inner().metadata(),
            cedarx::UncheckedPolicySet::<K>::from_bytes(&out)
                .unwrap()
                .metadata()
        );
        assert_eq!(checked.inner().links().len(), links_of(&cur).len());
        eprintln!(
            "{} {} step {step}: removed {}, added {}, {} links",
            f.name,
            K::NAME,
            rm.len(),
            adds.len(),
            links_of(&cur).len()
        );
        art = out;
    }
    (art, cur)
}

#[test]
fn sequences() {
    let authorizer = cedar_policy::Authorizer::new();
    for f in cases() {
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        let steps = 6;
        let (store, packed) = f.packed();
        let mut vm = Vm::new();
        let mut mismatches = 0;

        let (full, ps) = sequence::<Full>(&f, &cesc, steps);
        let set = cedarx::UncheckedPolicySet::<Full>::from_bytes(&full).unwrap();
        for (req, preq) in f.requests.iter().zip(&packed) {
            let exp = authorizer.is_authorized(req, &ps, &f.entities);
            let got = set.is_authorized(&mut vm, &store, preq).unwrap();
            let exp_det: BTreeSet<String> =
                exp.diagnostics().reason().map(|p| p.to_string()).collect();
            let got_det: BTreeSet<String> = got
                .determining
                .iter()
                .map(|&i| set.policy(i).id.clone())
                .collect();
            let allow = exp.decision() == cedar_policy::Decision::Allow;
            if (got.decision == cedarx::Decision::Allow) != allow || got_det != exp_det {
                mismatches += 1;
            }
        }

        let (dec, ps) = sequence::<Decision>(&f, &cesc, steps);
        let dset = cedarx::UncheckedPolicySet::<Decision>::from_bytes(&dec).unwrap();
        for (req, preq) in f.requests.iter().zip(&packed) {
            let exp = authorizer.is_authorized(req, &ps, &f.entities);
            let d = dset.decide(&mut vm, &store, preq).unwrap();
            if (d == cedarx::Decision::Allow) != (exp.decision() == cedar_policy::Decision::Allow) {
                mismatches += 1;
            }
        }
        println!(
            "{}: {steps} relinks per kind, {} requests, {mismatches} mismatches",
            f.name,
            f.requests.len()
        );
        assert_eq!(mismatches, 0, "{}", f.name);
    }
}

#[test]
fn candidates() {
    let (mut total_acc, mut total_rej) = (0, 0);
    for f in cases() {
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        let (base, _) = base_of(&f);
        let art = compile_bytes::<Full>(&f.schema, &base).unwrap();
        // Uids that are not valid (an undeclared type), or of a type that is
        // not that of the slot (an action), so that some candidates are rejected.
        let mut extra = vec![EntityUid::from_str(r#"UndeclaredZz::"x""#).unwrap()];
        let mut actions: Vec<EntityUid> = f.schema.actions().cloned().collect();
        actions.sort();
        extra.extend(actions.into_iter().take(2));
        let cands = fixture::link_candidates(&f.schema, &f.entities, &f.policies, &extra).unwrap();
        let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
        let chunk = cands.len().div_ceil(threads).max(1);
        let bad: Vec<String> = std::thread::scope(|s| {
            let hs: Vec<_> = cands
                .chunks(chunk)
                .map(|cs| {
                    let (art, cesc, f) = (&art, &cesc, &f);
                    s.spawn(move || {
                        let mut bad = Vec::new();
                        for (tid, vals, accepted) in cs {
                            let l = Link {
                                id: PolicyId::new("candidate"),
                                tid: tid.clone(),
                                vals: vals.clone(),
                            };
                            let r = relink(art, cesc, &links_set(&f.policies, &[l]), &[]);
                            if r.is_ok() != *accepted {
                                bad.push(format!("{tid} {vals:?}: accepted={accepted}, {r:?}"));
                            }
                        }
                        bad
                    })
                })
                .collect();
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        let acc = cands.iter().filter(|c| c.2).count();
        let rej = cands.len() - acc;
        println!(
            "{}: {acc} accepted and {rej} rejected candidates, {} wrong",
            f.name,
            bad.len()
        );
        assert!(bad.is_empty(), "{}: {bad:#?}", f.name);
        total_acc += acc;
        total_rej += rej;
    }
    println!("candidates: {total_acc} accepted, {total_rej} rejected");
    assert!(total_acc > 0 && total_rej > 0);
}

/// `cedarc::relink` on the links message `links_pb`, which may hold several messages.
fn relink_raw(
    art: &[u8],
    cesc: &[u8],
    links_pb: &[u8],
    remove: &[&str],
) -> Result<Vec<u8>, String> {
    cedarc::relink(art, cesc, links_pb, remove).map_err(|e| e.to_string())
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

fn expect_err(what: &str, r: Result<Vec<u8>, String>, keyword: &str) {
    match r {
        Ok(_) => panic!("{what}: the relink succeeds"),
        Err(e) => assert!(e.contains(keyword), "{what}: {e}"),
    }
}

#[test]
fn errors() {
    let mut checked = BTreeSet::new();
    for f in cases() {
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        let (base, pool) = base_of(&f);
        let art = compile_bytes::<Full>(&f.schema, &base).unwrap();
        let current = links_of(&base);
        let spare = pool[current.len()..].first().unwrap_or(&pool[0]).clone();
        let with_id = |id: &str| Link {
            id: PolicyId::new(id),
            ..spare.clone()
        };
        let n = &f.name;

        expect_err(
            &format!("{n}: unknown removed id"),
            relink(
                &art,
                &cesc,
                &links_set(&f.policies, &[]),
                &[PolicyId::new("no such link")],
            ),
            "is not in the compiled policy set",
        );
        checked.insert("unknown removed id");
        if let Some(p) = base.policies().find(|p| p.is_static()) {
            expect_err(
                &format!("{n}: id of a static policy"),
                relink(
                    &art,
                    &cesc,
                    &links_set(&f.policies, &[with_id(p.id().as_ref())]),
                    &[],
                ),
                "is a static policy",
            );
            checked.insert("id of a static policy");
            let mut statics = links_set(&f.policies, &[]);
            statics.add(p.clone()).unwrap();
            expect_err(
                &format!("{n}: static policy in the links"),
                relink(&art, &cesc, &statics, &[]),
                "is a static policy",
            );
            checked.insert("static policy in the links");
        }
        // cedar-policy does not link under the id of a template of the set, so
        // the link names a copy of the template.
        let tpl = f.policies.template(&spare.tid).unwrap();
        let tid = base.templates().next().unwrap().id().clone();
        let mut named = PolicySet::new();
        named
            .add_template(tpl.new_id(PolicyId::new("copy")))
            .unwrap();
        named
            .link(PolicyId::new("copy"), tid, spare.vals.clone())
            .unwrap();
        expect_err(
            &format!("{n}: id of a template"),
            relink(&art, &cesc, &named, &[]),
            "is a template",
        );
        checked.insert("id of a template");
        if let Some(l) = current.first() {
            expect_err(
                &format!("{n}: id of a remaining link"),
                relink(
                    &art,
                    &cesc,
                    &links_set(&f.policies, &[with_id(l.id.as_ref())]),
                    &[],
                ),
                "is a link",
            );
            checked.insert("id of a remaining link");
        }
        // Two links of one id: two messages, which protobuf concatenates.
        let one = links_set(&f.policies, &[with_id("twice")])
            .encode()
            .unwrap();
        let two = [one.clone(), one].concat();
        expect_err(
            &format!("{n}: one id added twice"),
            relink_raw(&art, &cesc, &two, &[]),
            "added twice",
        );
        checked.insert("one id added twice");
        // A template that is not in the compiled policy set.
        let mut other = links_set(&f.policies, &[]);
        let t = base
            .templates()
            .next()
            .unwrap()
            .new_id(PolicyId::new("no such template"));
        other.add_template(t).unwrap();
        other
            .link(
                PolicyId::new("no such template"),
                PolicyId::new("x"),
                spare.vals.clone(),
            )
            .unwrap();
        expect_err(
            &format!("{n}: unknown template"),
            relink(&art, &cesc, &other, &[]),
            "not found",
        );
        checked.insert("unknown template");
        expect_err(
            &format!("{n}: no section 2"),
            relink(
                &without_section(&art, cedarx_kernel::SECTION_LINK_TYPES),
                &cesc,
                &links_set(&f.policies, &[]),
                &[],
            ),
            "no linkTypes section",
        );
        checked.insert("no section 2");
        let (other_schema, _) = Schema::from_cedarschema_str(
            "entity U; action a appliesTo { principal: U, resource: U };",
        )
        .unwrap();
        let other_cesc = compile_schema_bytes(&other_schema).unwrap();
        expect_err(
            &format!("{n}: another schema"),
            relink(&art, &other_cesc, &links_set(&f.policies, &[]), &[]),
            "another schema",
        );
        checked.insert("another schema");
        let plain = PolicySet::from_str("permit(principal, action, resource);").unwrap();
        let static_art = compile_bytes::<Full>(&f.schema, &plain).unwrap();
        expect_err(
            &format!("{n}: no templates"),
            relink(&static_art, &cesc, &links_set(&f.policies, &[]), &[]),
            "no templates",
        );
        checked.insert("no templates");
    }
    println!("errors checked: {checked:?}");
    assert_eq!(checked.len(), 10, "{checked:?}");
}
