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

//! Experimental: sets sliced to fixed request variables (`SlicedPolicySet`,
//! `docs/SLICING_DESIGN.md` §9).
//!
//! The reference is the unsliced set loaded from the same compiled policy set. For each way to fix
//! the principal, the action and the resource, the test runs a grid of requests on both: a request
//! that matches the fixed UIDs gets the same response (decision, determining policies, erroring
//! policies, with the sliced indices mapped through `original_index`); any other is
//! `AuthzError::InvalidForSlice` naming the first variable that differs. Checked and unchecked
//! sets, `from_bytes` and `from_bytes_with`.

#[allow(dead_code)]
use cedarx_integration::{compile_bytes, compile_schema_bytes, fixture};

use std::collections::{BTreeSet, HashMap};
use std::str::FromStr;
use std::sync::{Arc, OnceLock};

use cedar_policy::{PolicyId, Schema};
use cedarx::{
    AuthzError, CompiledSchema, Decision, Entity, EntityUid, LoadedRequest, PolicySet, Request,
    Response, SliceVar, SliceWith, SliceWithHierarchy, SlicedDecisionSession, SlicedDecisionSet,
    SlicedPolicySet, SlicedSession, SlicingError, Store, UncheckedPolicySet,
    UncheckedSlicedDecisionSet, UncheckedSlicedPolicySet, UncheckedStore, Value, Vm, cedar, kind,
};

const SCHEMA: &str = r#"
entity Group in [Group];
entity User in [Group] {
  level: Long,
  boss?: User,
} tags String;
entity Doc in [Group] {
  owner: User,
  public: Bool,
};
action all;
action read, write in [all] appliesTo {
  principal: User,
  resource: Doc,
  context: {},
};
"#;

const USERS: usize = 12;
const DOCS: usize = 6;

/// Policies without a `==` on the principal, the action or the resource, in every set.
const OPEN: &str = r#"
@id("o0") permit(principal, action == Action::"read", resource)
  when { principal in Group::"admins" };
@id("o1") permit(principal, action, resource)
  when { resource.owner == principal };
@id("o2") forbid(principal, action, resource)
  when { principal in Group::"banned" };
@id("o3") permit(principal, action, resource in Group::"public");
"#;

/// A few pinned policies: below the threshold at which the compiler emits `jmpuid`.
const FEW: &str = r#"
@id("a0") permit(principal == User::"u1", action, resource);
@id("a1") permit(principal == User::"u2", action, resource)
  when { resource.owner == principal };
@id("a2") forbid(principal == User::"u3", action, resource == Doc::"d1");
@id("a3") permit(principal, action, resource == Doc::"d2")
  when { principal.level * 4611686018427387904 > 0 };
"#;

/// Policies with `in` tests on the principal, the action and the resource: in the scope with
/// conditions after it, alone in the scope (h0, not rewritten), in `when`, with a set on the right.
const HIER: &str = r#"
@id("h0") permit(principal in Group::"admins", action, resource);
@id("h1") forbid(principal in Group::"banned", action, resource)
  when { resource in Group::"public" };
@id("h2") permit(principal, action, resource in Group::"public")
  when { principal in Group::"staff" };
@id("h3") permit(principal, action, resource)
  when { principal in [Group::"admins", Group::"banned"] && resource in [Group::"public", Group::"locked"] };
@id("h4") permit(principal, action, resource)
  when { action in Action::"all" && resource in Group::"public" };
@id("h5") forbid(principal, action, resource)
  when { action in [Action::"all", Action::"write"] && principal in Group::"locked" };
@id("h6") permit(principal in Group::"admins", action, resource)
  when { principal.level * 4611686018427387904 > 0 };
@id("h7") permit(principal, action, resource)
  when { resource.owner == principal && principal in Group::"staff" };
@id("h8") permit(principal == User::"u0", action, resource in Group::"public")
  when { action in Action::"all" };
"#;

/// Twenty-four policies pinned to a principal, two per user: the compiler emits dispatch.
fn many() -> String {
    let mut s = String::new();
    for i in 0..2 * USERS {
        let eff = if i % 5 == 4 { "forbid" } else { "permit" };
        let act = if i % 6 == 0 {
            r#"action == Action::"read""#
        } else {
            "action"
        };
        let res = if i % 3 == 0 {
            format!(r#"resource == Doc::"d{}""#, i % DOCS)
        } else {
            "resource".to_string()
        };
        // the arithmetic of some conditions overflows: the policy errors
        let cond = match i % 4 {
            0 => "principal.level > 2",
            1 => "principal.level * 4611686018427387904 > 0",
            2 => "resource.owner.level < 9",
            _ => "principal.level >= 0",
        };
        s += &format!(
            "@id(\"m{i}\") {eff}(principal == User::\"u{}\", {act}, {res}) when {{ {cond} }};\n",
            i % USERS
        );
    }
    s
}

struct Arts {
    cesc: Vec<u8>,
    few: Vec<u8>,
    many: Vec<u8>,
    /// Only pinned policies.
    pinned: Vec<u8>,
    tpl: Vec<u8>,
    hier: Vec<u8>,
    dec: Vec<u8>,
    /// The compiled policy sets of kind decision of the same policy sets as `many`, `pinned`, `tpl`
    /// and `hier`.
    dec_many: Vec<u8>,
    dec_pinned: Vec<u8>,
    dec_tpl: Vec<u8>,
    dec_hier: Vec<u8>,
    /// The policy sets as cedar-policy holds them, for the decisions it gives.
    c_few: cedar_policy::PolicySet,
    c_many: cedar_policy::PolicySet,
    c_pinned: cedar_policy::PolicySet,
    c_tpl: cedar_policy::PolicySet,
    c_hier: cedar_policy::PolicySet,
}

fn arts() -> &'static Arts {
    static A: OnceLock<Arts> = OnceLock::new();
    A.get_or_init(|| {
        let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
        let set = |t: &str| cedar_policy::PolicySet::from_str(t).unwrap();
        let full =
            |ps: &cedar_policy::PolicySet| compile_bytes::<kind::FullProgram>(&schema, ps).unwrap();
        let few = set(&format!("{OPEN}{FEW}"));
        let many_text = many();
        let mut tpl = few.clone();
        tpl.add_template(
            cedar_policy::Template::parse(
                Some(PolicyId::new("T")),
                "permit(principal == ?principal, action, resource);",
            )
            .unwrap(),
        )
        .unwrap();
        tpl.link(
            PolicyId::new("T"),
            PolicyId::new("L"),
            HashMap::from([(
                cedar_policy::SlotId::principal(),
                cedar_policy::EntityUid::from_str(r#"User::"u1""#).unwrap(),
            )]),
        )
        .unwrap();
        let dec = |ps: &cedar_policy::PolicySet| {
            compile_bytes::<kind::DecisionProgram>(&schema, ps).unwrap()
        };
        let many_set = set(&format!("{OPEN}{many_text}"));
        let pinned_set = set(&many_text);
        let hier_set = set(HIER);
        Arts {
            cesc: compile_schema_bytes(&schema).unwrap(),
            few: full(&few),
            many: full(&many_set),
            pinned: full(&pinned_set),
            tpl: full(&tpl),
            hier: full(&hier_set),
            dec: dec(&few),
            dec_many: dec(&many_set),
            dec_pinned: dec(&pinned_set),
            dec_tpl: dec(&tpl),
            dec_hier: dec(&hier_set),
            c_few: few,
            c_many: many_set,
            c_pinned: pinned_set,
            c_tpl: tpl,
            c_hier: hier_set,
        }
    })
}

fn uid(ty: &str, id: impl Into<String>) -> EntityUid {
    EntityUid::parse_type(ty, id)
}

fn entities() -> Vec<Entity> {
    let mut es = vec![
        Entity::new(uid("Group", "admins")).parent(uid("Group", "staff")),
        Entity::new(uid("Group", "staff")),
        Entity::new(uid("Group", "locked")),
        Entity::new(uid("Group", "public")),
        Entity::new(uid("Group", "banned")),
        Entity::new(uid("Action", "all")),
        Entity::new(uid("Action", "read")).parent(uid("Action", "all")),
        Entity::new(uid("Action", "write")).parent(uid("Action", "all")),
    ];
    for i in 0..USERS {
        let mut u =
            Entity::new(uid("User", format!("u{i}"))).attr("level", Value::Long((i % 11) as i64));
        if i % 3 == 0 {
            u = u.parent(uid("Group", "admins"));
        }
        if i % 5 == 4 {
            u = u.parent(uid("Group", "banned"));
        }
        if i % 2 == 0 && i > 0 {
            u = u.attr("boss", Value::EntityUid(uid("User", format!("u{}", i - 1))));
        }
        es.push(u);
    }
    for i in 0..DOCS {
        let mut d = Entity::new(uid("Doc", format!("d{i}")))
            .attr(
                "owner",
                Value::EntityUid(uid("User", format!("u{}", i * 2))),
            )
            .attr("public", Value::Bool(i % 2 == 0));
        if i % 2 == 0 {
            d = d.parent(uid("Group", "public"));
        }
        es.push(d);
    }
    es
}

/// The principals, actions and resources of the request grid: the users, one user that is not an
/// entity, both actions, the documents.
fn principals() -> Vec<EntityUid> {
    (0..USERS)
        .map(|i| uid("User", format!("u{i}")))
        .chain([uid("User", "nobody")])
        .collect()
}
fn actions() -> Vec<EntityUid> {
    vec![uid("Action", "read"), uid("Action", "write")]
}
fn resources() -> Vec<EntityUid> {
    (0..DOCS).map(|i| uid("Doc", format!("d{i}"))).collect()
}

fn request(p: &EntityUid, a: &EntityUid, r: &EntityUid) -> Request {
    Request {
        principal: p.clone(),
        action: a.clone(),
        resource: r.clone(),
        context: Default::default(),
    }
}

/// The eight ways to fix the variables, but the empty one, with the UIDs `(p, a, r)`.
fn withs(p: &EntityUid, a: &EntityUid, r: &EntityUid) -> Vec<SliceWith> {
    (1..8)
        .map(|m| {
            let mut w = SliceWith::new();
            if m & 1 != 0 {
                w = w.principal(p.clone());
            }
            if m & 2 != 0 {
                w = w.action(a.clone());
            }
            if m & 4 != 0 {
                w = w.resource(r.clone());
            }
            w
        })
        .collect()
}

/// The first variable of `req` that `with` fixes to another UID.
fn mismatch(
    with: &SliceWith,
    req: &Request,
    fixed: &(EntityUid, EntityUid, EntityUid),
    m: usize,
) -> Option<SliceVar> {
    let _ = with;
    if m & 1 != 0 && req.principal != fixed.0 {
        Some(SliceVar::Principal)
    } else if m & 2 != 0 && req.action != fixed.1 {
        Some(SliceVar::Action)
    } else if m & 4 != 0 && req.resource != fixed.2 {
        Some(SliceVar::Resource)
    } else {
        None
    }
}

fn mapped(r: &Response, orig: impl Fn(u32) -> u32) -> Response {
    Response {
        decision: r.decision,
        determining: r.determining.iter().map(|&i| orig(i)).collect(),
        erroring: r.erroring.iter().map(|(i, e)| (orig(*i), *e)).collect(),
    }
}

/// What the run compared, to check that the grid was not vacuous.
#[derive(Default, Debug)]
struct Seen {
    matched: usize,
    refused: usize,
    allow: usize,
    erroring: usize,
    determining: usize,
}

/// Run the grid on the unsliced and the sliced set, checked and unchecked.
fn differential(art: &[u8], fixed: &(EntityUid, EntityUid, EntityUid), optims: bool) -> Seen {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let cstore = Store::new(&cs, ents.clone()).unwrap();
    let ustore = UncheckedStore::new(ents).unwrap();
    let plain = if optims {
        PolicySet::<kind::FullProgram>::from_bytes_with(
            &cs,
            art,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap()
    } else {
        PolicySet::<kind::FullProgram>::from_bytes(&cs, art).unwrap()
    };
    let mut seen = Seen::default();
    for (m, with) in (1usize..8).zip(withs(&fixed.0, &fixed.1, &fixed.2)) {
        let sliced = if optims {
            SlicedPolicySet::from_bytes(
                &cs,
                art,
                &with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap()
        } else {
            SlicedPolicySet::from_bytes(&cs, art, &with, &cedarx::SliceOptions::default()).unwrap()
        };
        let usliced = if optims {
            UncheckedSlicedPolicySet::from_bytes(
                art,
                &with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap()
        } else {
            UncheckedSlicedPolicySet::from_bytes(art, &with, &cedarx::SliceOptions::default())
                .unwrap()
        };
        assert!(sliced.len() <= plain.len());
        assert_eq!(sliced.len(), usliced.len());
        for i in 0..sliced.len() as u32 {
            let o = sliced.original_index(i);
            let (x, y) = (sliced.policy(i), plain.get(o).unwrap());
            assert_eq!((&x.id, x.effect), (&y.id, y.effect), "set {m}, policy {i}");
        }
        let mut sess = SlicedSession::new(&sliced, &cstore);
        let mut psess = cedarx::Session::new(&plain, &cstore);
        let mut vm = Vm::new();
        let mut out = Response::default();
        for p in &principals() {
            for ac in &actions() {
                for r in &resources() {
                    let req = request(p, ac, r);
                    let want = psess.is_authorized(&req).unwrap();
                    let packed = LoadedRequest::new(&req).unwrap();
                    match mismatch(&with, &req, fixed, m) {
                        None => {
                            seen.matched += 1;
                            let got = sess.is_authorized(&req).unwrap();
                            let got = mapped(&got, |i| sliced.original_index(i));
                            assert_eq!(got, want, "set {m}, {req:?}");
                            usliced
                                .is_authorized_into(&mut vm, &ustore, &packed, &mut out)
                                .unwrap();
                            assert_eq!(
                                mapped(&out, |i| usliced.original_index(i)),
                                want,
                                "unchecked, set {m}, {req:?}"
                            );
                            seen.allow += (want.decision == Decision::Allow) as usize;
                            seen.erroring += !want.erroring.is_empty() as usize;
                            seen.determining += !want.determining.is_empty() as usize;
                        }
                        Some(v) => {
                            seen.refused += 1;
                            let e = AuthzError::InvalidForSlice(v);
                            assert_eq!(
                                sess.is_authorized(&req),
                                Err(e.clone()),
                                "set {m}, {req:?}"
                            );
                            let before = out.clone();
                            assert_eq!(
                                usliced.is_authorized_into(&mut vm, &ustore, &packed, &mut out),
                                Err(e)
                            );
                            assert_eq!(
                                out, before,
                                "a refused request does not touch the response"
                            );
                        }
                    }
                }
            }
        }
    }
    seen
}

fn fixed_tuples() -> Vec<(EntityUid, EntityUid, EntityUid)> {
    vec![
        (uid("User", "u1"), uid("Action", "write"), uid("Doc", "d2")),
        (uid("User", "u4"), uid("Action", "read"), uid("Doc", "d0")),
        (uid("User", "u6"), uid("Action", "read"), uid("Doc", "d3")),
        (
            uid("User", "nobody"),
            uid("Action", "write"),
            uid("Doc", "d5"),
        ),
    ]
}

fn run_all(art: &[u8]) {
    for optims in [false, true] {
        let mut total = Seen::default();
        for fixed in fixed_tuples() {
            let s = differential(art, &fixed, optims);
            total.matched += s.matched;
            total.refused += s.refused;
            total.allow += s.allow;
            total.erroring += s.erroring;
            total.determining += s.determining;
        }
        assert!(total.matched > 0 && total.refused > 0, "{total:?}");
        assert!(total.allow > 0 && total.determining > 0, "{total:?}");
    }
}

fn ops(set: &UncheckedPolicySet<kind::FullProgram>) -> usize {
    set.program().ops.len()
}

fn has_uid_dispatch(set: &UncheckedPolicySet<kind::FullProgram>) -> bool {
    set.program()
        .ops
        .iter()
        .any(|o| matches!(o, cedarx::Op::JmpUid(..)))
}

fn has_principal_dispatch(set: &UncheckedPolicySet<kind::FullProgram>) -> bool {
    set.program()
        .ops
        .iter()
        .any(|o| matches!(o, cedarx::Op::JmpUid(cedarx::Var::Principal, ..)))
}

#[test]
fn few_pinned_no_dispatch() {
    let a = arts();
    let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.few).unwrap();
    assert!(
        !has_uid_dispatch(&plain),
        "a `jmpuid` in the set of few pinned policies"
    );
    run_all(&a.few);
}

#[test]
fn many_pinned_with_dispatch() {
    let a = arts();
    assert!(has_uid_dispatch(
        &UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.many).unwrap()
    ));
    let s = differential(&a.many, &fixed_tuples()[0], false);
    assert!(
        s.erroring > 0,
        "some matched request has an erroring policy: {s:?}"
    );
    run_all(&a.many);
}

#[test]
fn pinned_only_with_dispatch() {
    let a = arts();
    assert!(has_uid_dispatch(
        &UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.pinned).unwrap()
    ));
    run_all(&a.pinned);
}

/// Slicing drops the pinned policies of other UIDs and their instructions.
#[test]
fn slicing_removes_policies_and_instructions() {
    let a = arts();
    for art in [&a.many, &a.pinned] {
        let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(art).unwrap();
        let with = SliceWith::new().principal(uid("User", "u3"));
        let s = UncheckedSlicedPolicySet::from_bytes(art, &with, &cedarx::SliceOptions::default())
            .unwrap();
        assert!(
            s.len() < plain.policies().len(),
            "{} of {}",
            s.len(),
            plain.policies().len()
        );
        assert!(
            ops(s.inner()) < ops(&plain),
            "{} of {}",
            ops(s.inner()),
            ops(&plain)
        );
        assert!(
            !has_principal_dispatch(s.inner()),
            "the dispatch on the principal is resolved"
        );
        assert_eq!(s.fuel(), ops(&plain));
        assert_eq!(s.slice_with(), &with);
    }
    // in the set of pinned policies only, u3 keeps the two policies pinned to it
    let with = SliceWith::new().principal(uid("User", "u3"));
    let s =
        UncheckedSlicedPolicySet::from_bytes(&a.pinned, &with, &cedarx::SliceOptions::default())
            .unwrap();
    assert_eq!(s.len(), 2);
    assert_eq!(
        (s.policy(0).id.as_str(), s.original_index(0)),
        ("policy3", 3)
    );
    assert_eq!(
        (s.policy(1).id.as_str(), s.original_index(1)),
        ("policy15", 15)
    );
}

/// A UID that no policy is pinned to keeps only the policies without a `==` on that variable
/// (none in the set of pinned policies: the program is empty and every request is a deny).
#[test]
fn slices_to_no_policy() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let store = Store::new(&cs, entities()).unwrap();
    let with = SliceWith::new().principal(uid("User", "nobody"));
    let s = SlicedPolicySet::from_bytes(&cs, &a.pinned, &with, &cedarx::SliceOptions::default())
        .unwrap();
    assert!(s.is_empty());
    let mut sess = SlicedSession::new(&s, &store);
    let r = sess
        .is_authorized(&request(
            &uid("User", "nobody"),
            &uid("Action", "read"),
            &uid("Doc", "d1"),
        ))
        .unwrap();
    assert_eq!(r, Response::default());
    run_all(&a.pinned);
}

/// A set with templates is loaded unfiltered, with the same check of the requests.
#[test]
fn templates_unfiltered() {
    let a = arts();
    let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.tpl).unwrap();
    assert!(!plain.templates().is_empty() && !plain.links().is_empty());
    for optims in [false, true] {
        let with = SliceWith::new().principal(uid("User", "u1"));
        let s = if optims {
            UncheckedSlicedPolicySet::from_bytes(
                &a.tpl,
                &with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap()
        } else {
            UncheckedSlicedPolicySet::from_bytes(&a.tpl, &with, &cedarx::SliceOptions::default())
                .unwrap()
        };
        assert_eq!(s.len(), plain.policies().len());
        assert_eq!(s.links().len(), plain.links().len());
        assert_eq!(ops(s.inner()), ops(&plain));
        assert_eq!(s.original_index(5), 5);
    }
    run_all(&a.tpl);
}

#[test]
fn errors() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let with = SliceWith::new().principal(uid("User", "u1"));
    assert_eq!(
        SlicedPolicySet::from_bytes(
            &cs,
            &a.few,
            &SliceWith::new(),
            &cedarx::SliceOptions::default()
        )
        .err(),
        Some(SlicingError::Empty)
    );
    assert!(matches!(
        SlicedPolicySet::from_bytes(&cs, &a.dec, &with, &cedarx::SliceOptions::default()),
        Err(SlicingError::Load(_))
    ));
    assert!(matches!(
        SlicedPolicySet::from_bytes(
            &cs,
            b"not an artifact",
            &with,
            &cedarx::SliceOptions::default()
        ),
        Err(SlicingError::Load(_))
    ));
    // a compiled schema of another schema
    let (other, _) = Schema::from_cedarschema_str(
        "entity User; action read appliesTo { principal: User, resource: User, context: {} };",
    )
    .unwrap();
    let ocs = CompiledSchema::from_bytes(&compile_schema_bytes(&other).unwrap())
        .unwrap()
        .into_shared();
    assert!(matches!(
        SlicedPolicySet::from_bytes(&ocs, &a.few, &with, &cedarx::SliceOptions::default()),
        Err(SlicingError::Load(_))
    ));
    // a request that is not valid for the schema is `Invalid`, before the slice check
    let store = Store::new(&cs, entities()).unwrap();
    let s =
        SlicedPolicySet::from_bytes(&cs, &a.few, &with, &cedarx::SliceOptions::default()).unwrap();
    let mut sess = SlicedSession::new(&s, &store);
    let bad = request(
        &uid("User", "u2"),
        &uid("Action", "read"),
        &uid("User", "u1"),
    );
    assert!(matches!(
        sess.is_authorized(&bad),
        Err(AuthzError::Invalid(_))
    ));
    let _: Arc<CompiledSchema> = cs;
}

/// The fixtures of the repository (`benches/*`, with the links `fixture::with_links` generates
/// for their templates): every non-empty subset of the variables, fixed to those of one of the
/// first requests, and the requests of the fixture, on the unchecked sets.
#[test]
fn fixtures() {
    let (mut matched, mut refused, mut dropped, mut templated) = (0, 0, 0, 0);
    for dir in fixture::fixture_dirs() {
        let fx = fixture::load(&dir, 40);
        let (full, _) = fx.artifacts().unwrap();
        let (store, packed) = fx.packed();
        let reqs: Vec<Request> = fx
            .requests
            .iter()
            .map(|r| cedar::request(r).unwrap())
            .collect();
        for optims in [false, true] {
            let plain = if optims {
                UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
                    &full,
                    &cedarx::LoadOptions { optimize: true },
                )
            } else {
                UncheckedPolicySet::<kind::FullProgram>::from_bytes(&full)
            }
            .unwrap();
            let mut vm = Vm::new();
            let want: Vec<Response> = packed
                .iter()
                .map(|p| plain.is_authorized(&mut vm, &store, p).unwrap())
                .collect();
            for r0 in reqs.iter().step_by((reqs.len() / 3).max(1)) {
                let fixed = (r0.principal.clone(), r0.action.clone(), r0.resource.clone());
                for (m, with) in (1usize..8).zip(withs(&fixed.0, &fixed.1, &fixed.2)) {
                    let s = if optims {
                        UncheckedSlicedPolicySet::from_bytes(
                            &full,
                            &with,
                            &cedarx::SliceOptions {
                                optimize: true,
                                hierarchy: None,
                            },
                        )
                    } else {
                        UncheckedSlicedPolicySet::from_bytes(
                            &full,
                            &with,
                            &cedarx::SliceOptions::default(),
                        )
                    }
                    .unwrap_or_else(|e| panic!("{}: {e}", fx.name));
                    dropped += plain.policies().len() - s.len();
                    templated += !plain.templates().is_empty() as usize;
                    for ((req, p), w) in reqs.iter().zip(&packed).zip(&want) {
                        match mismatch(&with, req, &fixed, m) {
                            None => {
                                matched += 1;
                                let got = s.is_authorized(&mut vm, &store, p).unwrap();
                                assert_eq!(
                                    &mapped(&got, |i| s.original_index(i)),
                                    w,
                                    "{}: set {m}, {req:?}",
                                    fx.name
                                );
                            }
                            Some(v) => {
                                refused += 1;
                                assert_eq!(
                                    s.is_authorized(&mut vm, &store, p),
                                    Err(AuthzError::InvalidForSlice(v)),
                                    "{}",
                                    fx.name
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "fixtures: {matched} matched, {refused} refused, {dropped} policies dropped, {templated} loads with templates"
    );
    assert!(matched > 0 && refused > 0);
}

/// The transitive closure of the parents of `u` in `ents`; empty for an entity that is absent.
fn closure(ents: &[Entity], u: &EntityUid) -> BTreeSet<EntityUid> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![u.clone()];
    while let Some(x) = todo.pop() {
        if let Some(e) = ents.iter().find(|e| e.uid == x) {
            for p in &e.parents {
                if seen.insert(p.clone()) {
                    todo.push(p.clone());
                }
            }
        }
    }
    seen
}

/// `withs` with the ancestors the entities `ents` have.
fn hier_withs(
    ents: &[Entity],
    p: &EntityUid,
    a: &EntityUid,
    r: &EntityUid,
) -> Vec<SliceWithHierarchy> {
    (1..8)
        .map(|m| {
            let mut w = SliceWithHierarchy::new();
            if m & 1 != 0 {
                w = w.principal(p.clone(), closure(ents, p));
            }
            if m & 2 != 0 {
                w = w.action(a.clone(), closure(ents, a));
            }
            if m & 4 != 0 {
                w = w.resource(r.clone(), closure(ents, r));
            }
            w
        })
        .collect()
}

fn load_hier(
    cs: &Arc<CompiledSchema>,
    art: &[u8],
    w: &SliceWithHierarchy,
    optims: bool,
) -> SlicedPolicySet {
    if optims {
        SlicedPolicySet::from_bytes(
            cs,
            art,
            &w.uids(),
            &cedarx::SliceOptions {
                optimize: true,
                hierarchy: Some(w.clone()),
            },
        )
        .unwrap()
    } else {
        SlicedPolicySet::from_bytes(
            cs,
            art,
            &w.uids(),
            &cedarx::SliceOptions {
                optimize: false,
                hierarchy: Some(w.clone()),
            },
        )
        .unwrap()
    }
}

fn uload_hier(art: &[u8], w: &SliceWithHierarchy, optims: bool) -> UncheckedSlicedPolicySet {
    if optims {
        UncheckedSlicedPolicySet::from_bytes(
            art,
            &w.uids(),
            &cedarx::SliceOptions {
                optimize: true,
                hierarchy: Some(w.clone()),
            },
        )
        .unwrap()
    } else {
        UncheckedSlicedPolicySet::from_bytes(
            art,
            &w.uids(),
            &cedarx::SliceOptions {
                optimize: false,
                hierarchy: Some(w.clone()),
            },
        )
        .unwrap()
    }
}

/// `differential` for sets sliced with the ancestors the store holds: the same response as the
/// unsliced set for a request that has the fixed UIDs, `InvalidForSlice` for another.
fn differential_hier(art: &[u8], fixed: &(EntityUid, EntityUid, EntityUid), optims: bool) -> Seen {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let cstore = Store::new(&cs, ents.clone()).unwrap();
    let ustore = UncheckedStore::new(ents.clone()).unwrap();
    let plain = if optims {
        PolicySet::<kind::FullProgram>::from_bytes_with(
            &cs,
            art,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap()
    } else {
        PolicySet::<kind::FullProgram>::from_bytes(&cs, art).unwrap()
    };
    let mut seen = Seen::default();
    for (m, hw) in (1usize..8).zip(hier_withs(&ents, &fixed.0, &fixed.1, &fixed.2)) {
        let with = hw.uids();
        let sliced = load_hier(&cs, art, &hw, optims);
        let usliced = uload_hier(art, &hw, optims);
        assert_eq!(sliced.slice_with_hierarchy(), Some(&hw));
        assert_eq!(sliced.slice_with(), &with);
        assert!(sliced.len() <= plain.len());
        assert_eq!(sliced.len(), usliced.len());
        for i in 0..sliced.len() as u32 {
            let o = sliced.original_index(i);
            let (x, y) = (sliced.policy(i), plain.get(o).unwrap());
            assert_eq!((&x.id, x.effect), (&y.id, y.effect), "set {m}, policy {i}");
        }
        let mut sess = SlicedSession::new(&sliced, &cstore);
        let mut psess = cedarx::Session::new(&plain, &cstore);
        let mut vm = Vm::new();
        let mut out = Response::default();
        for p in &principals() {
            for ac in &actions() {
                for r in &resources() {
                    let req = request(p, ac, r);
                    let packed = LoadedRequest::new(&req).unwrap();
                    match mismatch(&with, &req, fixed, m) {
                        None => {
                            seen.matched += 1;
                            let want = psess.is_authorized(&req).unwrap();
                            let got = sess.is_authorized(&req).unwrap();
                            assert_eq!(
                                mapped(&got, |i| sliced.original_index(i)),
                                want,
                                "set {m}, {req:?}"
                            );
                            usliced
                                .is_authorized_into(&mut vm, &ustore, &packed, &mut out)
                                .unwrap();
                            assert_eq!(
                                mapped(&out, |i| usliced.original_index(i)),
                                want,
                                "unchecked, set {m}, {req:?}"
                            );
                            seen.allow += (want.decision == Decision::Allow) as usize;
                            seen.erroring += !want.erroring.is_empty() as usize;
                            seen.determining += !want.determining.is_empty() as usize;
                        }
                        Some(v) => {
                            seen.refused += 1;
                            let e = AuthzError::InvalidForSlice(v);
                            assert_eq!(
                                sess.is_authorized(&req),
                                Err(e.clone()),
                                "set {m}, {req:?}"
                            );
                            assert_eq!(
                                usliced.is_authorized_into(&mut vm, &ustore, &packed, &mut out),
                                Err(e)
                            );
                        }
                    }
                }
            }
        }
    }
    seen
}

/// Fixed entities with ancestors that include and exclude the groups of the policies: u0 is in
/// `admins` and, through it, `staff`; u4 is `banned`; u9 is both; u1 has none; `nobody` is not an
/// entity. d0 is in `public`, d3 is not.
fn hier_tuples() -> Vec<(EntityUid, EntityUid, EntityUid)> {
    vec![
        (uid("User", "u0"), uid("Action", "read"), uid("Doc", "d0")),
        (uid("User", "u4"), uid("Action", "write"), uid("Doc", "d3")),
        (uid("User", "u9"), uid("Action", "read"), uid("Doc", "d2")),
        (uid("User", "u1"), uid("Action", "write"), uid("Doc", "d1")),
        (
            uid("User", "nobody"),
            uid("Action", "read"),
            uid("Doc", "d5"),
        ),
    ]
}

fn run_hier(art: &[u8]) {
    for optims in [false, true] {
        let mut total = Seen::default();
        for fixed in hier_tuples() {
            let s = differential_hier(art, &fixed, optims);
            total.matched += s.matched;
            total.refused += s.refused;
            total.allow += s.allow;
            total.erroring += s.erroring;
            total.determining += s.determining;
        }
        assert!(total.matched > 0 && total.refused > 0, "{total:?}");
        assert!(
            total.allow > 0 && total.determining > 0 && total.erroring > 0,
            "{total:?}"
        );
    }
}

/// Principal, action and resource `in` tests, alone and combined, with a set on the right.
#[test]
fn hierarchy_same_response() {
    run_hier(&arts().hier);
}

/// The sets of the other tests have `in` tests too (`OPEN`), with `==` policies beside them.
#[test]
fn hierarchy_with_pinned_policies() {
    let a = arts();
    run_hier(&a.few);
    run_hier(&a.many);
}

/// With the ancestors, the `in` tests they decide are dropped: fewer policies and instructions
/// than a set sliced by the same UIDs alone.
#[test]
fn hierarchy_removes_policies_and_instructions() {
    let a = arts();
    let ents = entities();
    let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.hier).unwrap();
    let (mut fewer_policies, mut fewer_ops) = (0, 0);
    for (p, ac, r) in hier_tuples() {
        for (m, hw) in (1usize..8).zip(hier_withs(&ents, &p, &ac, &r)) {
            let plain_slice = UncheckedSlicedPolicySet::from_bytes(
                &a.hier,
                &hw.uids(),
                &cedarx::SliceOptions::default(),
            )
            .unwrap();
            let s = UncheckedSlicedPolicySet::from_bytes(
                &a.hier,
                &hw.uids(),
                &cedarx::SliceOptions {
                    optimize: false,
                    hierarchy: Some(hw.clone()),
                },
            )
            .unwrap();
            assert!(s.len() <= plain_slice.len(), "set {m}");
            assert!(ops(s.inner()) <= ops(plain_slice.inner()), "set {m}");
            assert_eq!(s.fuel(), ops(&plain), "set {m}");
            assert_eq!(s.slice_with_hierarchy(), Some(&hw));
            fewer_policies += (s.len() < plain_slice.len()) as usize;
            fewer_ops += (ops(s.inner()) < ops(plain_slice.inner())) as usize;
        }
    }
    assert!(
        fewer_policies > 0 && fewer_ops > 0,
        "{fewer_policies} {fewer_ops}"
    );
    // u1 has no ancestors: the `in` on the principal in h6 is false, so h6 goes (h0 is the value of
    // the policy, not a branch, and stays)
    let with = SliceWithHierarchy::new().principal(uid("User", "u1"), []);
    let s = UncheckedSlicedPolicySet::from_bytes(
        &a.hier,
        &with.uids(),
        &cedarx::SliceOptions {
            optimize: false,
            hierarchy: Some(with.clone()),
        },
    )
    .unwrap();
    let plain_slice = UncheckedSlicedPolicySet::from_bytes(
        &a.hier,
        &with.uids(),
        &cedarx::SliceOptions::default(),
    )
    .unwrap();
    assert_eq!(plain_slice.len(), plain.policies().len());
    let ids: Vec<&str> = s.policies().iter().map(|p| p.id.as_str()).collect();
    assert!(
        !ids.contains(&"policy6") && ids.contains(&"policy0"),
        "{ids:?}"
    );
    assert!(s.len() < plain_slice.len() && ops(s.inner()) < ops(plain_slice.inner()));
}

/// Fixed with the ancestors of `with`, the request of `req_with` against `ents`, checked and
/// unchecked, `from_bytes` with and without `optimize`.
fn hier_outcome(
    hw: &SliceWithHierarchy,
    ents: &[Entity],
    req: &Request,
) -> Vec<Result<Response, AuthzError>> {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let cstore = Store::new(&cs, ents.to_vec()).unwrap();
    let ustore = UncheckedStore::new(ents.to_vec()).unwrap();
    let packed = LoadedRequest::new(req).unwrap();
    let mut vm = Vm::new();
    let mut res = Vec::new();
    for optims in [false, true] {
        let s = load_hier(&cs, &a.hier, hw, optims);
        res.push(SlicedSession::new(&s, &cstore).is_authorized(req));
        let u = uload_hier(&a.hier, hw, optims);
        let mut out = Response::default();
        let before = out.clone();
        res.push(
            u.is_authorized_into(&mut vm, &ustore, &packed, &mut out)
                .map(|_| out.clone())
                .inspect_err(|_| {
                    assert_eq!(out, before, "a refused request does not touch the response")
                }),
        );
    }
    res
}

fn set(us: &[EntityUid]) -> BTreeSet<EntityUid> {
    us.iter().cloned().collect()
}

/// A checked sliced set fixed on an action with ancestors, with a hierarchy, on a store that holds
/// no action entity: the action's pins are compared with the schema's ancestors (the checked
/// store answers the actions from the compiled schema). `check_store` is `Ok`, the answers are
/// those of the unsliced set on the same store and on the store with the actions, and a wrong pin
/// on the action is `InvalidHierarchyForSlice(Action)`, after the principal and before the
/// resource.
#[test]
fn hierarchy_on_store_without_action_entities() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let all = entities();
    let ents: Vec<Entity> = all
        .iter()
        .filter(|e| e.uid.ty.encoded() != "Action")
        .cloned()
        .collect();
    let store = Store::new(&cs, ents.clone()).unwrap();
    let full = Store::new(&cs, all.clone()).unwrap();
    assert_eq!(store.len(), full.len());
    let unsliced = PolicySet::from_bytes(&cs, &a.hier).unwrap();
    let g = |n: &str| uid("Group", n);
    for (p, act, r) in hier_tuples() {
        let hw = SliceWithHierarchy::new()
            .principal_from_store(&store, p.clone())
            .action_from_store(&store, act.clone())
            .resource_from_store(&store, r.clone());
        assert_eq!(
            hw,
            SliceWithHierarchy::new()
                .principal(p.clone(), closure(&all, &p))
                .action(act.clone(), closure(&all, &act))
                .resource(r.clone(), closure(&all, &r))
        );
        for optims in [false, true] {
            let s = load_hier(&cs, &a.hier, &hw, optims);
            assert_eq!(s.check_store(&store), Ok(()));
            assert_eq!(s.check_store(&full), Ok(()));
            let req = request(&p, &act, &r);
            let got = SlicedSession::new(&s, &store).is_authorized(&req).unwrap();
            let want = cedarx::Session::new(&unsliced, &store)
                .is_authorized(&req)
                .unwrap();
            let on_full = cedarx::Session::new(&unsliced, &full)
                .is_authorized(&req)
                .unwrap();
            assert_eq!(want, on_full, "{p:?} {act:?} {r:?}");
            assert_eq!(
                mapped(&got, |i| s.original_index(i)),
                want,
                "{p:?} {act:?} {r:?}"
            );
        }
    }
    let (u0, read, d0) = (uid("User", "u0"), uid("Action", "read"), uid("Doc", "d0"));
    let req = request(&u0, &read, &d0);
    let v = |var| Err(AuthzError::InvalidHierarchyForSlice(var));
    for (hw, want) in [
        (
            SliceWithHierarchy::new().action(read.clone(), []),
            v(SliceVar::Action),
        ),
        (
            SliceWithHierarchy::new()
                .action(read.clone(), [uid("Action", "all"), uid("Action", "write")]),
            v(SliceVar::Action),
        ),
        (
            SliceWithHierarchy::new()
                .principal(u0.clone(), [])
                .action(read.clone(), []),
            v(SliceVar::Principal),
        ),
        (
            SliceWithHierarchy::new()
                .action(read.clone(), [])
                .resource(d0.clone(), []),
            v(SliceVar::Action),
        ),
        (
            SliceWithHierarchy::new()
                .principal(u0.clone(), [g("admins"), g("staff")])
                .action(read.clone(), [uid("Action", "all")])
                .resource(d0.clone(), []),
            v(SliceVar::Resource),
        ),
    ] {
        for optims in [false, true] {
            let s = load_hier(&cs, &a.hier, &hw, optims);
            let got = SlicedSession::new(&s, &store)
                .is_authorized(&req)
                .map(|_| ());
            assert_eq!(got, want, "{hw:?}");
            assert_eq!(s.check_store(&store), want, "{hw:?}");
        }
    }
}

/// A claim of ancestors that is not the store's: `InvalidHierarchyForSlice` naming the variable,
/// for an extra ancestor, a missing one, and the direct parents only (not the closure).
#[test]
fn hierarchy_mismatch() {
    let ents = entities();
    let g = |n: &str| uid("Group", n);
    let (u0, read, d0) = (uid("User", "u0"), uid("Action", "read"), uid("Doc", "d0"));
    let req = request(&u0, &read, &d0);
    assert_eq!(closure(&ents, &u0), set(&[g("admins"), g("staff")]));
    let ok = SliceWithHierarchy::new()
        .principal(u0.clone(), [g("admins"), g("staff")])
        .action(read.clone(), [uid("Action", "all")])
        .resource(d0.clone(), [g("public")]);
    for r in hier_outcome(&ok, &ents, &req) {
        assert!(r.is_ok(), "{r:?}");
    }
    let v = |var| Err(AuthzError::InvalidHierarchyForSlice(var));
    let cases: Vec<(&str, SliceWithHierarchy, SliceVar)> = vec![
        (
            "principal missing",
            SliceWithHierarchy::new().principal(u0.clone(), [g("admins")]),
            SliceVar::Principal,
        ),
        (
            "principal direct parents only",
            SliceWithHierarchy::new().principal(u0.clone(), [g("admins")]),
            SliceVar::Principal,
        ),
        (
            "principal none",
            SliceWithHierarchy::new().principal(u0.clone(), []),
            SliceVar::Principal,
        ),
        (
            "principal extra",
            SliceWithHierarchy::new().principal(u0.clone(), [g("admins"), g("staff"), g("banned")]),
            SliceVar::Principal,
        ),
        (
            "principal other group",
            SliceWithHierarchy::new().principal(u0.clone(), [g("admins"), g("banned")]),
            SliceVar::Principal,
        ),
        (
            "action none",
            SliceWithHierarchy::new().action(read.clone(), []),
            SliceVar::Action,
        ),
        (
            "action extra",
            SliceWithHierarchy::new()
                .action(read.clone(), [uid("Action", "all"), uid("Action", "write")]),
            SliceVar::Action,
        ),
        (
            "resource none",
            SliceWithHierarchy::new().resource(d0.clone(), []),
            SliceVar::Resource,
        ),
        (
            "resource extra",
            SliceWithHierarchy::new().resource(d0.clone(), [g("public"), g("locked")]),
            SliceVar::Resource,
        ),
    ];
    for (name, hw, var) in cases {
        for r in hier_outcome(&hw, &ents, &req) {
            assert_eq!(r, v(var), "{name}");
        }
    }
    // the first variable that differs is named
    let two = SliceWithHierarchy::new()
        .principal(u0.clone(), [])
        .resource(d0.clone(), []);
    for r in hier_outcome(&two, &ents, &req) {
        assert_eq!(r, v(SliceVar::Principal));
    }
    let two = SliceWithHierarchy::new()
        .action(read.clone(), [uid("Action", "all")])
        .resource(d0.clone(), []);
    for r in hier_outcome(&two, &ents, &req) {
        assert_eq!(r, v(SliceVar::Resource));
    }
    // a request with another UID is refused for the UID, before the ancestors are compared
    let wrong = SliceWithHierarchy::new().principal(u0.clone(), []);
    let other = request(&uid("User", "u3"), &read, &d0);
    for r in hier_outcome(&wrong, &ents, &other) {
        assert_eq!(r, Err(AuthzError::InvalidForSlice(SliceVar::Principal)));
    }
    // a set sliced by UIDs alone does not look at the ancestors
    let plain = SliceWith::new().principal(u0.clone());
    let cs = CompiledSchema::from_bytes(&arts().cesc)
        .unwrap()
        .into_shared();
    let mut changed = ents.clone();
    changed
        .iter_mut()
        .find(|e| e.uid == u0)
        .unwrap()
        .parents
        .clear();
    let store = Store::new(&cs, changed).unwrap();
    let s =
        SlicedPolicySet::from_bytes(&cs, &arts().hier, &plain, &cedarx::SliceOptions::default())
            .unwrap();
    assert!(SlicedSession::new(&s, &store).is_authorized(&req).is_ok());
}

/// The store changes under a set sliced with the ancestors the store held: a parent removed
/// from a group in the middle of the chain, a parent added.
#[test]
fn hierarchy_store_changes() {
    let ents = entities();
    let g = |n: &str| uid("Group", n);
    let (u0, read, d0) = (uid("User", "u0"), uid("Action", "read"), uid("Doc", "d0"));
    let req = request(&u0, &read, &d0);
    let hw = SliceWithHierarchy::new()
        .principal(u0.clone(), closure(&ents, &u0))
        .resource(d0.clone(), closure(&ents, &d0));
    for r in hier_outcome(&hw, &ents, &req) {
        assert!(r.is_ok(), "{r:?}");
    }
    let edit = |f: &dyn Fn(&mut Entity)| {
        let mut es = ents.clone();
        for e in es.iter_mut() {
            f(e);
        }
        es
    };
    // `admins` no longer has `staff`: u0's closure loses it
    let es = edit(&|e| {
        if e.uid == g("admins") {
            e.parents.clear();
        }
    });
    for r in hier_outcome(&hw, &es, &req) {
        assert_eq!(
            r,
            Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Principal))
        );
    }
    // d0 gains a parent
    let es = edit(&|e| {
        if e.uid == d0 {
            e.parents.push(g("locked"));
        }
    });
    for r in hier_outcome(&hw, &es, &req) {
        assert_eq!(
            r,
            Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource))
        );
    }
    // another entity's parents do not matter
    let es = edit(&|e| {
        if e.uid == uid("User", "u1") {
            e.parents.push(g("locked"));
        }
    });
    for r in hier_outcome(&hw, &es, &req) {
        assert!(r.is_ok(), "{r:?}");
    }
}

/// A fixed entity that is not in the store has no ancestors: an empty claim matches, a claim of
/// some does not.
#[test]
fn hierarchy_absent_entity() {
    let ents = entities();
    let (nobody, read, d1) = (
        uid("User", "nobody"),
        uid("Action", "read"),
        uid("Doc", "d1"),
    );
    assert!(closure(&ents, &nobody).is_empty());
    let req = request(&nobody, &read, &d1);
    let empty = SliceWithHierarchy::new().principal(nobody.clone(), []);
    for r in hier_outcome(&empty, &ents, &req) {
        assert!(r.is_ok(), "{r:?}");
    }
    let some = SliceWithHierarchy::new().principal(nobody.clone(), [uid("Group", "admins")]);
    for r in hier_outcome(&some, &ents, &req) {
        assert_eq!(
            r,
            Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Principal))
        );
    }
    // an empty claim for the resource of the store that has ancestors does not
    let doc = SliceWithHierarchy::new().resource(uid("Doc", "d0"), []);
    let req = request(&uid("User", "u1"), &read, &uid("Doc", "d0"));
    for r in hier_outcome(&doc, &ents, &req) {
        assert_eq!(
            r,
            Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource))
        );
    }
}

#[test]
fn hierarchy_errors() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    assert_eq!(
        SlicedPolicySet::from_bytes(
            &cs,
            &a.hier,
            &SliceWithHierarchy::new().uids(),
            &cedarx::SliceOptions {
                optimize: false,
                hierarchy: Some(SliceWithHierarchy::new().clone())
            }
        )
        .err(),
        Some(SlicingError::Empty)
    );
    let with = SliceWithHierarchy::new().principal(uid("User", "u1"), []);
    assert!(matches!(
        SlicedPolicySet::from_bytes(
            &cs,
            &a.dec,
            &with.uids(),
            &cedarx::SliceOptions {
                optimize: false,
                hierarchy: Some(with.clone())
            }
        ),
        Err(SlicingError::Load(_))
    ));
    // repeated ancestors count once, in any order
    let g = |n: &str| uid("Group", n);
    let x = SliceWithHierarchy::new()
        .principal(uid("User", "u0"), [g("staff"), g("admins"), g("staff")]);
    let y = SliceWithHierarchy::new().principal(uid("User", "u0"), [g("admins"), g("staff")]);
    assert_eq!(x, y);
    let req = request(
        &uid("User", "u0"),
        &uid("Action", "read"),
        &uid("Doc", "d0"),
    );
    for r in hier_outcome(&x, &entities(), &req) {
        assert!(r.is_ok(), "{r:?}");
    }
}

// ---- step 1: from_vec, report, check_store, from_store, policy_original ----

fn pid(i: usize) -> String {
    format!("policy{i}")
}

/// `from_vec*` gives the same set as `from_bytes*`: policies, `original_index`, fuel, report.
#[test]
fn from_vec_same_as_from_bytes() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let with = SliceWith::new().principal(uid("User", "u3"));
    let hw =
        SliceWithHierarchy::new().principal(uid("User", "u0"), closure(&ents, &uid("User", "u0")));
    for art in [&a.few, &a.many, &a.pinned, &a.tpl] {
        for optims in [false, true] {
            let (x, y) = if optims {
                (
                    SlicedPolicySet::from_bytes(
                        &cs,
                        art,
                        &with,
                        &cedarx::SliceOptions {
                            optimize: true,
                            hierarchy: None,
                        },
                    )
                    .unwrap(),
                    SlicedPolicySet::from_vec(
                        &cs,
                        art.clone(),
                        &with,
                        &cedarx::SliceOptions {
                            optimize: true,
                            hierarchy: None,
                        },
                    )
                    .unwrap(),
                )
            } else {
                (
                    SlicedPolicySet::from_bytes(&cs, art, &with, &cedarx::SliceOptions::default())
                        .unwrap(),
                    SlicedPolicySet::from_vec(
                        &cs,
                        art.clone(),
                        &with,
                        &cedarx::SliceOptions::default(),
                    )
                    .unwrap(),
                )
            };
            assert_eq!(format!("{:?}", x.policies()), format!("{:?}", y.policies()));
            assert_eq!(x.report(), y.report());
            assert_eq!(x.inner().fuel(), y.inner().fuel());
            assert_eq!(
                format!("{:?}", x.inner().inner().program().ops),
                format!("{:?}", y.inner().inner().program().ops)
            );
            for i in 0..x.len() as u32 {
                assert_eq!(x.original_index(i), y.original_index(i));
            }
        }
    }
    for optims in [false, true] {
        let (x, y) = if optims {
            (
                UncheckedSlicedPolicySet::from_bytes(
                    &a.hier,
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: true,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
                UncheckedSlicedPolicySet::from_vec(
                    a.hier.clone(),
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: true,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
            )
        } else {
            (
                UncheckedSlicedPolicySet::from_bytes(
                    &a.hier,
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: false,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
                UncheckedSlicedPolicySet::from_vec(
                    a.hier.clone(),
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: false,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
            )
        };
        assert_eq!(format!("{:?}", x.policies()), format!("{:?}", y.policies()));
        assert_eq!(x.report(), y.report());
        assert_eq!(
            format!("{:?}", x.inner().program().ops),
            format!("{:?}", y.inner().program().ops)
        );
        let (cx, cy) = if optims {
            (
                SlicedPolicySet::from_bytes(
                    &cs,
                    &a.hier,
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: true,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
                SlicedPolicySet::from_vec(
                    &cs,
                    a.hier.clone(),
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: true,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
            )
        } else {
            (
                SlicedPolicySet::from_bytes(
                    &cs,
                    &a.hier,
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: false,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
                SlicedPolicySet::from_vec(
                    &cs,
                    a.hier.clone(),
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: false,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap(),
            )
        };
        assert_eq!(
            format!("{:?}", cx.policies()),
            format!("{:?}", cy.policies())
        );
        assert_eq!(cx.report(), cy.report());
    }
    // the plain sets
    for art in [&a.few, &a.tpl] {
        let x = PolicySet::<kind::FullProgram>::from_bytes(&cs, art).unwrap();
        let y = PolicySet::<kind::FullProgram>::from_vec(&cs, art.clone()).unwrap();
        assert_eq!(format!("{:?}", x.policies()), format!("{:?}", y.policies()));
        let x = PolicySet::<kind::FullProgram>::from_bytes_with(
            &cs,
            art,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap();
        let y = PolicySet::<kind::FullProgram>::from_vec_with(
            &cs,
            art.clone(),
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap();
        assert_eq!(format!("{:?}", x.policies()), format!("{:?}", y.policies()));
        let x = UncheckedPolicySet::<kind::FullProgram>::from_bytes(art).unwrap();
        let y = UncheckedPolicySet::<kind::FullProgram>::from_vec(art.clone()).unwrap();
        assert_eq!(format!("{:?}", x.policies()), format!("{:?}", y.policies()));
    }
    let x = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
        &a.dec,
        &cedarx::LoadOptions { optimize: true },
    )
    .unwrap();
    let y = UncheckedPolicySet::<kind::DecisionProgram>::from_vec_with(
        a.dec.clone(),
        &cedarx::LoadOptions { optimize: true },
    )
    .unwrap();
    assert_eq!(
        format!("{:?}", x.program().ops),
        format!("{:?}", y.program().ops)
    );
    // the errors are the same
    assert!(UncheckedPolicySet::<kind::FullProgram>::from_vec(a.dec.clone()).is_err());
    assert_eq!(
        UncheckedPolicySet::<kind::FullProgram>::from_vec(b"not an artifact".to_vec()).err(),
        UncheckedPolicySet::<kind::FullProgram>::from_bytes(b"not an artifact").err()
    );
}

#[test]
fn report_counts() {
    let a = arts();
    let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.pinned).unwrap();
    let with = SliceWith::new().principal(uid("User", "u3"));
    let s =
        UncheckedSlicedPolicySet::from_bytes(&a.pinned, &with, &cedarx::SliceOptions::default())
            .unwrap();
    let r = s.report();
    assert_eq!(r.artifact_policies, plain.policies().len());
    assert_eq!((r.kept, r.dropped), (2, plain.policies().len() - 2));
    assert_eq!(r.kept, s.len());
    assert_eq!(r.artifact_ops, s.fuel());
    assert_eq!(r.artifact_ops, ops(&plain));
    assert_eq!(r.ops, ops(s.inner()));
    assert!(r.filtered && r.ops < r.artifact_ops);
    assert_eq!(r.dropped_ids, None);
    // with the flag, the ids of the dropped policies, in the order of the compiled policy set
    let s = UncheckedSlicedPolicySet::from_bytes(
        &a.pinned,
        &with.clone().report_dropped_ids(),
        &cedarx::SliceOptions::default(),
    )
    .unwrap();
    let ids = s.report().dropped_ids.clone().unwrap();
    assert_eq!(ids.len(), s.report().dropped);
    let kept: BTreeSet<String> = s.policies().iter().map(|p| p.id.clone()).collect();
    assert!(ids.iter().all(|i| !kept.contains(i)));
    let expect: Vec<String> = (0..plain.policies().len())
        .map(pid)
        .filter(|i| !kept.contains(i))
        .collect();
    assert_eq!(ids, expect);
    // the same through the hierarchy builder and the checked set
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let hw = SliceWithHierarchy::new()
        .principal(uid("User", "u3"), closure(&entities(), &uid("User", "u3")));
    let c = SlicedPolicySet::from_bytes(
        &cs,
        &a.pinned,
        &hw.clone().report_dropped_ids().uids(),
        &cedarx::SliceOptions {
            optimize: false,
            hierarchy: Some(hw.clone().report_dropped_ids().clone()),
        },
    )
    .unwrap();
    assert_eq!(
        c.report().dropped_ids.as_ref().unwrap().len(),
        c.report().dropped
    );
    assert_eq!(c.report().kept, c.len());
    // a set with templates is not filtered
    let t = UncheckedSlicedPolicySet::from_bytes(
        &a.tpl,
        &with.clone().report_dropped_ids(),
        &cedarx::SliceOptions::default(),
    )
    .unwrap();
    let r = t.report();
    assert!(!r.filtered);
    assert_eq!((r.dropped, r.kept), (0, r.artifact_policies));
    assert_eq!(r.dropped_ids, Some(vec![]));
    assert_eq!(r.ops, r.artifact_ops);
}

#[test]
fn from_store_matches_closure() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let store = Store::new(&cs, ents.clone()).unwrap();
    // the store does not hold the schema's actions; `Store::ancestors` returns their
    // ancestors in the schema, so compare with the closure over those too
    let mut all = ents.clone();
    all.push(Entity::new(uid("Action", "read")).parent(uid("Action", "all")));
    for u in ["u0", "u4", "u9", "u1", "nobody"] {
        let u = uid("User", u);
        assert_eq!(store.ancestors(&u), closure(&ents, &u), "{u:?}");
        let x = SliceWithHierarchy::new().principal_from_store(&store, u.clone());
        assert_eq!(
            x,
            SliceWithHierarchy::new().principal(u.clone(), closure(&ents, &u))
        );
    }
    for d in 0..DOCS {
        let d = uid("Doc", format!("d{d}"));
        let x = SliceWithHierarchy::new().resource_from_store(&store, d.clone());
        assert_eq!(
            x,
            SliceWithHierarchy::new().resource(d.clone(), closure(&ents, &d))
        );
    }
    let read = uid("Action", "read");
    let x = SliceWithHierarchy::new().action_from_store(&store, read.clone());
    assert_eq!(
        x,
        SliceWithHierarchy::new().action(read.clone(), closure(&all, &read))
    );
    assert_eq!(store.ancestors(&read), set(&[uid("Action", "all")]));
    // a set built that way answers on the store it was read from
    let hw = SliceWithHierarchy::new()
        .principal_from_store(&store, uid("User", "u0"))
        .action_from_store(&store, read.clone())
        .resource_from_store(&store, uid("Doc", "d0"));
    let s = SlicedPolicySet::from_bytes(
        &cs,
        &a.hier,
        &hw.uids(),
        &cedarx::SliceOptions {
            optimize: false,
            hierarchy: Some(hw.clone()),
        },
    )
    .unwrap();
    let req = request(&uid("User", "u0"), &read, &uid("Doc", "d0"));
    assert!(SlicedSession::new(&s, &store).is_authorized(&req).is_ok());
    assert_eq!(s.check_store(&store), Ok(()));
}

#[test]
fn check_store_tests() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let store = Store::new(&cs, ents.clone()).unwrap();
    let ustore = UncheckedStore::new(ents.clone()).unwrap();
    let (u0, read, d0) = (uid("User", "u0"), uid("Action", "read"), uid("Doc", "d0"));
    let hw = SliceWithHierarchy::new()
        .principal_from_store(&store, u0.clone())
        .resource_from_store(&store, d0.clone());
    let s = SlicedPolicySet::from_bytes(
        &cs,
        &a.hier,
        &hw.uids(),
        &cedarx::SliceOptions {
            optimize: false,
            hierarchy: Some(hw.clone()),
        },
    )
    .unwrap();
    let u = UncheckedSlicedPolicySet::from_bytes(
        &a.hier,
        &hw.uids(),
        &cedarx::SliceOptions {
            optimize: false,
            hierarchy: Some(hw.clone()),
        },
    )
    .unwrap();
    assert_eq!(s.check_store(&store), Ok(()));
    assert_eq!(u.check_store(&ustore), Ok(()));
    // `admins` loses `staff`: the principal's closure changes
    let edit = |f: &dyn Fn(&mut Entity)| {
        let mut es = ents.clone();
        es.iter_mut().for_each(f);
        es
    };
    let es = edit(&|e| {
        if e.uid == uid("Group", "admins") {
            e.parents.clear();
        }
    });
    let (bad, ubad) = (
        Store::new(&cs, es.clone()).unwrap(),
        UncheckedStore::new(es).unwrap(),
    );
    let e = Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Principal));
    assert_eq!(s.check_store(&bad), e);
    assert_eq!(u.check_store(&ubad), e);
    // the request gets the same error
    let req = request(&u0, &read, &d0);
    assert_eq!(
        SlicedSession::new(&s, &bad).is_authorized(&req).map(|_| ()),
        e
    );
    // d0 gains a parent
    let es = edit(&|x| {
        if x.uid == d0 {
            x.parents.push(uid("Group", "locked"));
        }
    });
    let bad = Store::new(&cs, es).unwrap();
    assert_eq!(
        s.check_store(&bad),
        Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource))
    );
    // a set sliced by UIDs alone reads no hierarchy
    let plain = SlicedPolicySet::from_bytes(
        &cs,
        &a.hier,
        &SliceWith::new().principal(u0.clone()),
        &cedarx::SliceOptions::default(),
    )
    .unwrap();
    assert_eq!(plain.check_store(&bad), Ok(()));
    // a store of another compiled schema
    let (other, _) = Schema::from_cedarschema_str(
        "entity User; action read appliesTo { principal: User, resource: User, context: {} };",
    )
    .unwrap();
    let ocs = CompiledSchema::from_bytes(&compile_schema_bytes(&other).unwrap())
        .unwrap()
        .into_shared();
    let ostore = Store::new(&ocs, [Entity::new(uid("User", "x"))]).unwrap();
    assert_eq!(
        s.check_store(&ostore),
        Err(AuthzError::Invalid(
            cedarx::SchemaError::OtherCompiledSchema
        ))
    );
}

#[test]
fn policy_original_matches_policy() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let with = SliceWith::new().principal(uid("User", "u3"));
    let s = SlicedPolicySet::from_bytes(&cs, &a.pinned, &with, &cedarx::SliceOptions::default())
        .unwrap();
    let u =
        UncheckedSlicedPolicySet::from_bytes(&a.pinned, &with, &cedarx::SliceOptions::default())
            .unwrap();
    assert_eq!(s.len(), 2);
    for i in 0..s.len() as u32 {
        let (o, p) = s.policy_original(i);
        assert_eq!(
            (o, format!("{p:?}")),
            (s.original_index(i), format!("{:?}", s.policy(i)))
        );
        let (uo, up) = u.policy_original(i);
        assert_eq!((uo, format!("{up:?}")), (o, format!("{p:?}")));
    }
    assert_eq!(s.policy_original(1).0, 15);
}

// ---- step 2: decision programs ----

/// The entities of `ents` as cedar-policy's. Only the values the test entities use.
fn cedar_entities(ents: &[Entity]) -> cedar_policy::Entities {
    fn cuid(u: &EntityUid) -> serde_json::Value {
        serde_json::json!({"type": u.ty.encoded(), "id": u.eid})
    }
    fn val(v: &Value) -> serde_json::Value {
        match v {
            Value::Bool(b) => (*b).into(),
            Value::Long(l) => (*l).into(),
            Value::EntityUid(u) => serde_json::json!({"__entity": cuid(u)}),
            other => panic!("unsupported {other:?}"),
        }
    }
    let json: Vec<_> = ents
        .iter()
        .map(|e| {
            serde_json::json!({
                "uid": cuid(&e.uid),
                "attrs": e.attrs.iter().map(|(k, v)| (k.clone(), val(v))).collect::<serde_json::Map<_, _>>(),
                "parents": e.parents.iter().map(cuid).collect::<Vec<_>>(),
            })
        })
        .collect();
    cedar_policy::Entities::from_json_value(json.into(), None).unwrap()
}

fn cedar_decision(
    ps: &cedar_policy::PolicySet,
    es: &cedar_policy::Entities,
    r: &Request,
) -> Decision {
    let u = |u: &EntityUid| {
        cedar_policy::EntityUid::from_str(&format!("{}::{:?}", u.ty.encoded(), u.eid)).unwrap()
    };
    let req = cedar_policy::Request::new(
        u(&r.principal),
        u(&r.action),
        u(&r.resource),
        cedar_policy::Context::empty(),
        None,
    )
    .unwrap();
    match cedar_policy::Authorizer::new()
        .is_authorized(&req, ps, es)
        .decision()
    {
        cedar_policy::Decision::Allow => Decision::Allow,
        cedar_policy::Decision::Deny => Decision::Deny,
    }
}

/// The checked and the unchecked decision sets, from `from_bytes*` or `from_vec*`, with the
/// ancestors if `hw` is given.
fn dload(
    cs: &Arc<CompiledSchema>,
    art: &[u8],
    with: &SliceWith,
    hw: Option<&SliceWithHierarchy>,
    optims: bool,
    vec: bool,
) -> (SlicedDecisionSet, UncheckedSlicedDecisionSet) {
    let v = || art.to_vec();
    match (hw, optims, vec) {
        (None, false, false) => (
            SlicedDecisionSet::from_bytes(cs, art, with, &cedarx::SliceOptions::default()).unwrap(),
            UncheckedSlicedDecisionSet::from_bytes(art, with, &cedarx::SliceOptions::default())
                .unwrap(),
        ),
        (None, true, false) => (
            SlicedDecisionSet::from_bytes(
                cs,
                art,
                with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap(),
            UncheckedSlicedDecisionSet::from_bytes(
                art,
                with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap(),
        ),
        (None, false, true) => (
            SlicedDecisionSet::from_vec(cs, v(), with, &cedarx::SliceOptions::default()).unwrap(),
            UncheckedSlicedDecisionSet::from_vec(v(), with, &cedarx::SliceOptions::default())
                .unwrap(),
        ),
        (None, true, true) => (
            SlicedDecisionSet::from_vec(
                cs,
                v(),
                with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap(),
            UncheckedSlicedDecisionSet::from_vec(
                v(),
                with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
            .unwrap(),
        ),
        (Some(h), false, false) => (
            SlicedDecisionSet::from_bytes(
                cs,
                art,
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: false,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
            UncheckedSlicedDecisionSet::from_bytes(
                art,
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: false,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
        ),
        (Some(h), true, false) => (
            SlicedDecisionSet::from_bytes(
                cs,
                art,
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
            UncheckedSlicedDecisionSet::from_bytes(
                art,
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
        ),
        (Some(h), false, true) => (
            SlicedDecisionSet::from_vec(
                cs,
                v(),
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: false,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
            UncheckedSlicedDecisionSet::from_vec(
                v(),
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: false,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
        ),
        (Some(h), true, true) => (
            SlicedDecisionSet::from_vec(
                cs,
                v(),
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
            UncheckedSlicedDecisionSet::from_vec(
                v(),
                &h.uids(),
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: Some(h.clone()),
                },
            )
            .unwrap(),
        ),
    }
}

/// The compiled policy sets of one policy set for the decision tests.
struct DecCase<'a> {
    full: &'a [u8],
    dec: &'a [u8],
    cedar: &'a cedar_policy::PolicySet,
}

/// The grid of `differential`, on the decision program: a request with the fixed UIDs gets the
/// decision of the unsliced decision program, of the full program and of cedar-policy;
/// another is `InvalidForSlice`. Checked and unchecked, `from_bytes` and `from_vec`, with
/// `hier` the sets are sliced with the ancestors the store holds.
fn decision_differential(
    c: &DecCase,
    fixed: &(EntityUid, EntityUid, EntityUid),
    optims: bool,
    hier: bool,
) -> Seen {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let cstore = Store::new(&cs, ents.clone()).unwrap();
    let ustore = UncheckedStore::new(ents.clone()).unwrap();
    let cents = cedar_entities(&ents);
    let full = PolicySet::<kind::FullProgram>::from_bytes(&cs, c.full).unwrap();
    let plain = PolicySet::<kind::DecisionProgram>::from_bytes(&cs, c.dec).unwrap();
    let mut seen = Seen::default();
    let hws = hier_withs(&ents, &fixed.0, &fixed.1, &fixed.2);
    for (m, with) in (1usize..8).zip(withs(&fixed.0, &fixed.1, &fixed.2)) {
        let hw = hier.then(|| &hws[m - 1]);
        let with = hw.map_or(with, |h| h.uids());
        for vec in [false, true] {
            let (sliced, usliced) = dload(&cs, c.dec, &with, hw, optims, vec);
            let mut sess = SlicedDecisionSession::new(&sliced, &cstore);
            let mut psess = cedarx::Session::new(&plain, &cstore);
            let mut fsess = cedarx::Session::new(&full, &cstore);
            let mut vm = Vm::new();
            assert_eq!(sliced.report().kept, sliced.len());
            for p in &principals() {
                for ac in &actions() {
                    for r in &resources() {
                        let req = request(p, ac, r);
                        let packed = LoadedRequest::new(&req).unwrap();
                        match mismatch(&with, &req, fixed, m) {
                            None => {
                                seen.matched += 1;
                                let want = psess.decide(&req).unwrap();
                                assert_eq!(
                                    want,
                                    fsess.is_authorized(&req).unwrap().decision,
                                    "full, set {m}, {req:?}"
                                );
                                assert_eq!(
                                    want,
                                    cedar_decision(c.cedar, &cents, &req),
                                    "cedar-policy, set {m}, {req:?}"
                                );
                                assert_eq!(sess.decide(&req), Ok(want), "set {m}, {req:?}");
                                assert_eq!(
                                    usliced.decide(&mut vm, &ustore, &packed),
                                    Ok(want),
                                    "unchecked, set {m}, {req:?}"
                                );
                                seen.allow += (want == Decision::Allow) as usize;
                            }
                            Some(v) => {
                                seen.refused += 1;
                                let e = AuthzError::InvalidForSlice(v);
                                assert_eq!(sess.decide(&req), Err(e.clone()), "set {m}, {req:?}");
                                assert_eq!(usliced.decide(&mut vm, &ustore, &packed), Err(e));
                            }
                        }
                    }
                }
            }
        }
    }
    seen
}

fn run_decisions(c: DecCase, hier: bool) {
    let tuples = if hier { hier_tuples() } else { fixed_tuples() };
    for optims in [false, true] {
        let mut total = Seen::default();
        for fixed in &tuples {
            let s = decision_differential(&c, fixed, optims, hier);
            total.matched += s.matched;
            total.refused += s.refused;
            total.allow += s.allow;
        }
        assert!(
            total.matched > 0 && total.refused > 0 && total.allow > 0,
            "{total:?}"
        );
    }
}

#[test]
fn decision_sliced_same_decision() {
    let a = arts();
    run_decisions(
        DecCase {
            full: &a.few,
            dec: &a.dec,
            cedar: &a.c_few,
        },
        false,
    );
    run_decisions(
        DecCase {
            full: &a.many,
            dec: &a.dec_many,
            cedar: &a.c_many,
        },
        false,
    );
    run_decisions(
        DecCase {
            full: &a.pinned,
            dec: &a.dec_pinned,
            cedar: &a.c_pinned,
        },
        false,
    );
}

#[test]
fn decision_hierarchy_same_decision() {
    let a = arts();
    run_decisions(
        DecCase {
            full: &a.hier,
            dec: &a.dec_hier,
            cedar: &a.c_hier,
        },
        true,
    );
    run_decisions(
        DecCase {
            full: &a.few,
            dec: &a.dec,
            cedar: &a.c_few,
        },
        true,
    );
    run_decisions(
        DecCase {
            full: &a.many,
            dec: &a.dec_many,
            cedar: &a.c_many,
        },
        true,
    );
}

/// The decision program shrinks, the policy table does not, and the fuel is that of the compiled
/// policy set.
#[test]
fn decision_shrinks() {
    let a = arts();
    let plain = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&a.dec_many).unwrap();
    for optims in [false, true] {
        let with = SliceWith::new().principal(uid("User", "u3"));
        let s = if optims {
            UncheckedSlicedDecisionSet::from_bytes(
                &a.dec_many,
                &with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
        } else {
            UncheckedSlicedDecisionSet::from_bytes(
                &a.dec_many,
                &with,
                &cedarx::SliceOptions::default(),
            )
        }
        .unwrap();
        let r = s.report();
        assert_eq!(r.artifact_ops, plain.program().ops.len());
        assert_eq!(s.fuel(), r.artifact_ops);
        assert!(r.filtered && r.ops < r.artifact_ops, "{r:?}");
        assert_eq!(r.ops, s.inner().program().ops.len());
        // the policy table is that of the compiled policy set
        assert_eq!(s.len(), plain.policies().len());
        assert_eq!(
            (r.kept, r.dropped, r.artifact_policies),
            (s.len(), 0, s.len())
        );
        assert_eq!(
            format!("{:?}", s.policies()),
            format!("{:?}", plain.policies())
        );
        assert!(
            !s.inner()
                .program()
                .ops
                .iter()
                .any(|o| matches!(o, cedarx::Op::JmpUid(cedarx::Var::Principal, ..)))
        );
    }
    // a compiled policy set of kind full is refused by the decision loaders, a compiled policy set
    // of kind decision by the full ones
    let with = SliceWith::new().principal(uid("User", "u3"));
    assert!(matches!(
        UncheckedSlicedDecisionSet::from_bytes(&a.many, &with, &cedarx::SliceOptions::default()),
        Err(SlicingError::Load(_))
    ));
    assert!(matches!(
        UncheckedSlicedDecisionSet::from_bytes(
            &a.dec_many,
            &SliceWith::new(),
            &cedarx::SliceOptions::default()
        ),
        Err(SlicingError::Empty)
    ));
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    assert!(matches!(
        SlicedDecisionSet::from_bytes(&cs, &a.pinned, &with, &cedarx::SliceOptions::default()),
        Err(SlicingError::Load(_))
    ));
}

/// No permit survives: the sliced program has no instruction that writes a result slot, and every
/// request that passes the check is a deny, as for the unsliced program.
#[test]
fn decision_never_allows() {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let ents = entities();
    let store = Store::new(&cs, ents.clone()).unwrap();
    let cents = cedar_entities(&ents);
    let plain = PolicySet::<kind::DecisionProgram>::from_bytes(&cs, &a.dec_pinned).unwrap();
    let with = SliceWith::new().principal(uid("User", "nobody"));
    for optims in [false, true] {
        let (s, u) = dload(&cs, &a.dec_pinned, &with, None, optims, false);
        assert!(
            !u.inner()
                .program()
                .ops
                .iter()
                .any(|o| matches!(o, cedarx::Op::SetRes(_) | cedarx::Op::SetResLit(..)))
        );
        let mut sess = SlicedDecisionSession::new(&s, &store);
        let mut psess = cedarx::Session::new(&plain, &store);
        let mut n = 0;
        for ac in &actions() {
            for r in &resources() {
                let req = request(&uid("User", "nobody"), ac, r);
                assert_eq!(psess.decide(&req).unwrap(), Decision::Deny);
                assert_eq!(cedar_decision(&a.c_pinned, &cents, &req), Decision::Deny);
                assert_eq!(sess.decide(&req), Ok(Decision::Deny));
                n += 1;
            }
        }
        assert!(n > 0);
        // another principal is still refused, not denied
        let req = request(
            &uid("User", "u1"),
            &uid("Action", "read"),
            &uid("Doc", "d0"),
        );
        assert_eq!(
            sess.decide(&req),
            Err(AuthzError::InvalidForSlice(SliceVar::Principal))
        );
    }
}

/// A decision set with templates is not sliced; its decisions are those of the plain set.
#[test]
fn decision_templates_unfiltered() {
    let a = arts();
    let plain = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&a.dec_tpl).unwrap();
    assert!(!plain.templates().is_empty() && !plain.links().is_empty());
    for optims in [false, true] {
        let with = SliceWith::new().principal(uid("User", "u1"));
        let s = if optims {
            UncheckedSlicedDecisionSet::from_bytes(
                &a.dec_tpl,
                &with,
                &cedarx::SliceOptions {
                    optimize: true,
                    hierarchy: None,
                },
            )
        } else {
            UncheckedSlicedDecisionSet::from_bytes(
                &a.dec_tpl,
                &with,
                &cedarx::SliceOptions::default(),
            )
        }
        .unwrap();
        assert!(!s.report().filtered);
        assert_eq!(s.report().ops, s.report().artifact_ops);
        assert_eq!(s.len(), plain.policies().len());
        assert_eq!(s.links().len(), plain.links().len());
        assert_eq!(s.inner().program().ops.len(), plain.program().ops.len());
    }
    run_decisions(
        DecCase {
            full: &a.tpl,
            dec: &a.dec_tpl,
            cedar: &a.c_tpl,
        },
        false,
    );
}

/// The decision a set gives for `req` on `ents`: checked and unchecked, `from_bytes` and
/// `optimize` on or off, with the ancestors `hw`.
fn hier_decisions(
    hw: &SliceWithHierarchy,
    ents: &[Entity],
    req: &Request,
) -> Vec<Result<Decision, AuthzError>> {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let cstore = Store::new(&cs, ents.to_vec()).unwrap();
    let ustore = UncheckedStore::new(ents.to_vec()).unwrap();
    let packed = LoadedRequest::new(req).unwrap();
    let mut vm = Vm::new();
    let mut res = Vec::new();
    for optims in [false, true] {
        let (s, u) = dload(&cs, &a.dec_hier, &hw.uids(), Some(hw), optims, false);
        res.push(SlicedDecisionSession::new(&s, &cstore).decide(req));
        res.push(u.decide(&mut vm, &ustore, &packed));
    }
    res
}

/// The checks of the hierarchy on the decision set: a store that differs from the claim is
/// `InvalidHierarchyForSlice`, a request for other identifiers than the fixed ones is
/// `InvalidForSlice` (first), a store that matches is answered with the unsliced decision.
#[test]
fn decision_hierarchy_checks() {
    let a = arts();
    let ents = entities();
    let g = |n: &str| uid("Group", n);
    let (u0, read, d0) = (uid("User", "u0"), uid("Action", "read"), uid("Doc", "d0"));
    let req = request(&u0, &read, &d0);
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let plain = PolicySet::<kind::DecisionProgram>::from_bytes(&cs, &a.dec_hier).unwrap();
    let want = cedarx::Session::new(&plain, &Store::new(&cs, ents.clone()).unwrap())
        .decide(&req)
        .unwrap();
    let hw = SliceWithHierarchy::new()
        .principal(u0.clone(), closure(&ents, &u0))
        .resource(d0.clone(), closure(&ents, &d0));
    for r in hier_decisions(&hw, &ents, &req) {
        assert_eq!(r, Ok(want));
    }
    let edit = |f: &dyn Fn(&mut Entity)| {
        let mut es = ents.clone();
        es.iter_mut().for_each(f);
        es
    };
    let es = edit(&|e| {
        if e.uid == g("admins") {
            e.parents.clear();
        }
    });
    for r in hier_decisions(&hw, &es, &req) {
        assert_eq!(
            r,
            Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Principal))
        );
    }
    let es = edit(&|e| {
        if e.uid == d0 {
            e.parents.push(g("locked"));
        }
    });
    for r in hier_decisions(&hw, &es, &req) {
        assert_eq!(
            r,
            Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource))
        );
    }
    // identifiers other than the fixed ones: refused for the UID, whatever the store holds
    for other in [
        request(&uid("User", "u3"), &read, &d0),
        request(&u0, &read, &uid("Doc", "d3")),
        request(&uid("User", "nobody"), &read, &uid("Doc", "d5")),
    ] {
        for store in [&ents, &es] {
            let v = if other.principal != u0 {
                SliceVar::Principal
            } else {
                SliceVar::Resource
            };
            for r in hier_decisions(&hw, store, &other) {
                assert_eq!(r, Err(AuthzError::InvalidForSlice(v)), "{other:?}");
            }
        }
    }
    // `check_store` on the decision sets, with `from_store`
    let store = Store::new(&cs, ents.clone()).unwrap();
    let hw2 = SliceWithHierarchy::new()
        .principal_from_store(&store, u0.clone())
        .resource_from_store(&store, d0.clone());
    let s = SlicedDecisionSet::from_bytes(
        &cs,
        &a.dec_hier,
        &hw2.uids(),
        &cedarx::SliceOptions {
            optimize: false,
            hierarchy: Some(hw2.clone()),
        },
    )
    .unwrap();
    assert_eq!(s.check_store(&store), Ok(()));
    let bad = Store::new(&cs, es).unwrap();
    assert_eq!(
        s.check_store(&bad),
        Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource))
    );
}

/// The fixtures of the repository: the sliced decision against the unsliced decision program and
/// cedar-policy, for the requests that match the fixed UIDs.
#[test]
fn decision_fixtures() {
    let (mut matched, mut refused, mut allowed) = (0, 0, 0);
    for dir in fixture::fixture_dirs() {
        let fx = fixture::load(&dir, 40);
        let (_, dec) = fx.artifacts().unwrap();
        let (store, packed) = fx.packed();
        let reqs: Vec<Request> = fx
            .requests
            .iter()
            .map(|r| cedar::request(r).unwrap())
            .collect();
        let authorizer = cedar_policy::Authorizer::new();
        for optims in [false, true] {
            let plain = if optims {
                UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
                    &dec,
                    &cedarx::LoadOptions { optimize: true },
                )
            } else {
                UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dec)
            }
            .unwrap();
            let mut vm = Vm::new();
            let want: Vec<Decision> = packed
                .iter()
                .map(|p| plain.decide(&mut vm, &store, p).unwrap())
                .collect();
            for r0 in reqs.iter().step_by((reqs.len() / 3).max(1)) {
                let fixed = (r0.principal.clone(), r0.action.clone(), r0.resource.clone());
                for (m, with) in (1usize..8).zip(withs(&fixed.0, &fixed.1, &fixed.2)) {
                    let s = if optims {
                        UncheckedSlicedDecisionSet::from_bytes(
                            &dec,
                            &with,
                            &cedarx::SliceOptions {
                                optimize: true,
                                hierarchy: None,
                            },
                        )
                    } else {
                        UncheckedSlicedDecisionSet::from_bytes(
                            &dec,
                            &with,
                            &cedarx::SliceOptions::default(),
                        )
                    }
                    .unwrap_or_else(|e| panic!("{}: {e}", fx.name));
                    for (((req, p), w), creq) in
                        reqs.iter().zip(&packed).zip(&want).zip(&fx.requests)
                    {
                        match mismatch(&with, req, &fixed, m) {
                            None => {
                                matched += 1;
                                assert_eq!(
                                    s.decide(&mut vm, &store, p),
                                    Ok(*w),
                                    "{}: set {m}, {req:?}",
                                    fx.name
                                );
                                let c = authorizer
                                    .is_authorized(creq, &fx.policies, &fx.entities)
                                    .decision();
                                assert_eq!(
                                    *w == Decision::Allow,
                                    c == cedar_policy::Decision::Allow,
                                    "{}",
                                    fx.name
                                );
                                allowed += (*w == Decision::Allow) as usize;
                            }
                            Some(v) => {
                                refused += 1;
                                assert_eq!(
                                    s.decide(&mut vm, &store, p),
                                    Err(AuthzError::InvalidForSlice(v)),
                                    "{}",
                                    fx.name
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!("decision fixtures: {matched} matched, {refused} refused, {allowed} allowed");
    assert!(matched > 0 && refused > 0);
}

/// Is there a `jmp` to the next instruction in `ops`? `slice_program` does not copy a `jmp t` that
/// has no copied instruction between it and `t`, so none is left.
fn jmp_to_next(ops: &[cedarx::Op]) -> Option<usize> {
    ops.iter().enumerate().find_map(|(pc, o)| match o {
        cedarx::Op::Jmp(t) if *t as usize == pc + 1 => Some(pc),
        _ => None,
    })
}

/// No sliced program has a `jmp` to the next instruction: for every set of fixed variables, the
/// full and the decision program, with and without the load-time passes, with and without the
/// ancestors, and for the sets of few, many and only pinned policies and with a hierarchy. A set with
/// templates is loaded unsliced (`templates_unfiltered`), so it keeps the compiler's own `jmp`.
#[test]
fn no_jmp_to_the_next_instruction_after_the_slice() {
    let a = arts();
    let ents = entities();
    let mut sliced = 0;
    let mut dropped_blocks = 0;
    for (art, dec) in [
        (&a.few, &a.dec),
        (&a.many, &a.dec_many),
        (&a.pinned, &a.dec_pinned),
        (&a.hier, &a.dec_hier),
    ] {
        let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(art).unwrap();
        for fixed in fixed_tuples().iter().chain(&[(
            uid("User", "u3"),
            uid("Action", "read"),
            uid("Doc", "d1"),
        )]) {
            for with in withs(&fixed.0, &fixed.1, &fixed.2) {
                let s = UncheckedSlicedPolicySet::from_bytes(
                    art,
                    &with,
                    &cedarx::SliceOptions::default(),
                )
                .unwrap();
                assert_eq!(jmp_to_next(&s.inner().program().ops), None, "full {with:?}");
                let d = UncheckedSlicedDecisionSet::from_bytes(
                    dec,
                    &with,
                    &cedarx::SliceOptions::default(),
                )
                .unwrap();
                assert_eq!(
                    jmp_to_next(&d.inner().program().ops),
                    None,
                    "decision {with:?}"
                );
                sliced += 2;
                dropped_blocks += plain.policies().len() - s.len();
            }
            for hw in hier_withs(&ents, &fixed.0, &fixed.1, &fixed.2) {
                let s = uload_hier(art, &hw, false);
                assert_eq!(
                    jmp_to_next(&s.inner().program().ops),
                    None,
                    "full hier {hw:?}"
                );
                let d = UncheckedSlicedDecisionSet::from_bytes(
                    dec,
                    &hw.uids(),
                    &cedarx::SliceOptions {
                        optimize: false,
                        hierarchy: Some(hw.clone()),
                    },
                )
                .unwrap();
                assert_eq!(
                    jmp_to_next(&d.inner().program().ops),
                    None,
                    "decision hier {hw:?}"
                );
                sliced += 2;
            }
        }
    }
    assert!(
        sliced > 100 && dropped_blocks > 0,
        "{sliced} programs, {dropped_blocks} dropped policies"
    );
}

/// The elision shortens the sliced program by the `jmp` the rewrite leaves for each dropped scope
/// test, and a set with `trybeg` handlers (the erroring policies of `many`) and one with a `jmpact`
/// dispatch (the action is not fixed) are still run as the unsliced set runs them.
#[test]
fn elision_keeps_handlers_and_dispatch() {
    let a = arts();
    let plain = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&a.many).unwrap();
    assert!(
        plain
            .program()
            .ops
            .iter()
            .any(|o| matches!(o, cedarx::Op::TryBeg(_))),
        "handlers in the set"
    );
    assert!(
        plain
            .program()
            .ops
            .iter()
            .any(|o| matches!(o, cedarx::Op::JmpAct(..))),
        "an action dispatch"
    );
    // the principal is fixed, the action is not: the `jmpact` stays, with the entries renumbered
    let with = SliceWith::new().principal(uid("User", "u3"));
    let s = UncheckedSlicedPolicySet::from_bytes(&a.many, &with, &cedarx::SliceOptions::default())
        .unwrap();
    let ops = &s.inner().program().ops;
    assert!(
        ops.iter().any(|o| matches!(o, cedarx::Op::TryBeg(_))),
        "the handlers of the kept policies"
    );
    assert!(
        ops.iter().any(|o| matches!(o, cedarx::Op::JmpAct(..))),
        "the action dispatch"
    );
    assert_eq!(jmp_to_next(ops), None);
    for (pc, o) in ops.iter().enumerate() {
        match o {
            cedarx::Op::TryBeg(t)
            | cedarx::Op::Jmp(t)
            | cedarx::Op::JmpFalse(t)
            | cedarx::Op::JmpTrue(t) => {
                assert!(
                    (*t as usize) > pc && (*t as usize) < ops.len(),
                    "target {t} at {pc}"
                );
            }
            cedarx::Op::JmpAct(tbl, d) => {
                assert!((*d as usize) > pc && (*d as usize) < ops.len());
                assert!(
                    tbl.iter()
                        .all(|e| (e.1 as usize) > pc && (e.1 as usize) < ops.len())
                );
            }
            _ => {}
        }
    }
    run_all(&a.many);
}
