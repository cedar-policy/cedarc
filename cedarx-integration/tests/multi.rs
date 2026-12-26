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

//! `UncheckedMultiPolicySet` and its forms (`docs/MULTI_POLICY_SET.md` §4): several
//! full policy sets of one schema, run as the union of their policies.
//!
//! On a small schema with policies that are satisfied, false or raise an
//! error depending on the request, the policies are split into two and into
//! three sets, each compiled by `cedarc`, and loaded by both loaders. On every
//! request the runner must give cedar-policy's response on the whole set, and
//! the response of one compiled policy set compiled from the whole set (the ids of the
//! determining and the erroring policies, through `UncheckedMultiPolicySet::policy`).
//!
//! `split_cases` does the same on the benchmark cases (`tests/fixture/mod.rs`),
//! split by policy and by principal and resource scope.

use cedarx_integration::{
    compile_bytes, compile_schema, compile_schema_bytes, compile_unchecked, fixture,
};

use std::collections::BTreeMap;
use std::str::FromStr;

use cedar_policy::{
    Context, Entities, EntityUid, Policy, PolicyId, PolicySet, Request, RestrictedExpression,
    Schema,
};
use cedarx::{
    AuthzError, CompiledSchema, Decision, LoadedRequest, MultiPolicySet, MultiSession, Response,
    SchemaError, UncheckedMultiPolicySet, UncheckedMultiSession, Vm, cedar, kind,
};

const SCHEMA: &str = "entity User; entity Doc { public: Bool, owner: User };
    action read, write appliesTo { principal: User, resource: Doc, context: { n: Long } };";

/// The policies, by id. `e` raises an overflow error for `n >= 2`.
const POLICIES: &[(&str, &str)] = &[
    (
        "a",
        r#"permit(principal == User::"alice", action, resource);"#,
    ),
    (
        "b",
        r#"permit(principal, action == Action::"read", resource) when { resource.public };"#,
    ),
    (
        "c",
        r#"forbid(principal, action == Action::"write", resource) unless { principal == resource.owner };"#,
    ),
    (
        "d",
        r#"permit(principal, action, resource) when { context.n > 3 };"#,
    ),
    (
        "e",
        r#"forbid(principal, action, resource) when { context.n * 9223372036854775807 > 0 };"#,
    ),
];

const ENTITIES: &str = r#"[
    {"uid":{"type":"User","id":"alice"},"attrs":{},"parents":[]},
    {"uid":{"type":"User","id":"bob"},"attrs":{},"parents":[]},
    {"uid":{"type":"Doc","id":"d1"},"attrs":{"public":true,"owner":{"__entity":{"type":"User","id":"bob"}}},"parents":[]},
    {"uid":{"type":"Doc","id":"d2"},"attrs":{"public":false,"owner":{"__entity":{"type":"User","id":"alice"}}},"parents":[]}
]"#;

fn schema(text: &str) -> Schema {
    Schema::from_cedarschema_str(text).unwrap().0
}

/// The policy set of the policies `ids` of [`POLICIES`].
fn policies(ids: &[&str]) -> PolicySet {
    let mut ps = PolicySet::new();
    for (id, text) in POLICIES {
        if ids.contains(id) {
            ps.add(Policy::parse(Some(PolicyId::new(*id)), *text).unwrap())
                .unwrap();
        }
    }
    ps
}

fn all_ids() -> Vec<&'static str> {
    POLICIES.iter().map(|(id, _)| *id).collect()
}

fn requests(schema: &Schema) -> Vec<Request> {
    let uid = |s: &str| EntityUid::from_str(s).unwrap();
    let mut out = Vec::new();
    for p in ["alice", "bob"] {
        for a in ["read", "write"] {
            for r in ["d1", "d2"] {
                for n in [0, 1, 5] {
                    let ctx =
                        Context::from_pairs([("n".to_string(), RestrictedExpression::new_long(n))])
                            .unwrap();
                    out.push(
                        Request::new(
                            uid(&format!(r#"User::"{p}""#)),
                            uid(&format!(r#"Action::"{a}""#)),
                            uid(&format!(r#"Doc::"{r}""#)),
                            ctx,
                            Some(schema),
                        )
                        .unwrap(),
                    );
                }
            }
        }
    }
    out
}

/// The decision, the ids of the determining policies and the ids of the
/// erroring policies with their errors, in the order of the response.
type Ids = (Decision, Vec<String>, Vec<(String, cedarx::CedarError)>);

fn ids_of(resp: &Response, id: impl Fn(u32) -> String) -> Ids {
    (
        resp.decision,
        resp.determining.iter().map(|&i| id(i)).collect(),
        resp.erroring.iter().map(|&(i, e)| (id(i), e)).collect(),
    )
}

/// The same as sets, ignoring the order and the errors.
fn sorted(r: &Ids) -> (Decision, Vec<String>, Vec<String>) {
    let mut d = r.1.clone();
    d.sort();
    let mut e: Vec<String> = r.2.iter().map(|(i, _)| i.clone()).collect();
    e.sort();
    (r.0, d, e)
}

fn cedar_response(
    req: &Request,
    ps: &PolicySet,
    es: &Entities,
) -> (Decision, Vec<String>, Vec<String>) {
    let r = cedar_policy::Authorizer::new().is_authorized(req, ps, es);
    let dec = match r.decision() {
        cedar_policy::Decision::Allow => Decision::Allow,
        cedar_policy::Decision::Deny => Decision::Deny,
    };
    let mut det: Vec<String> = r.diagnostics().reason().map(|p| p.to_string()).collect();
    det.sort();
    let mut err: Vec<String> = r
        .diagnostics()
        .errors()
        .map(|e| match e {
            cedar_policy::AuthorizationError::PolicyEvaluationError(e) => e.policy_id().to_string(),
        })
        .collect();
    err.sort();
    (dec, det, err)
}

/// Two and three sets give the response of cedar-policy on the whole set and of
/// one compiled policy set of the whole set, for both loaders, through `is_authorized`,
/// `is_authorized_into` with one reused `Response`, `UncheckedMultiSession`,
/// `MultiPolicySet` and `MultiSession`.
#[test]
fn union_is_one_artifact() {
    let sch = schema(SCHEMA);
    let whole = policies(&all_ids());
    let es = Entities::from_json_str(ENTITIES, Some(&sch)).unwrap();
    let store = cedar::store(&es).unwrap();
    let cschema = compile_schema(&sch).unwrap().into_shared();
    let wbytes = compile_bytes::<kind::FullProgram>(&sch, &whole).unwrap();
    let wset: cedarx::UncheckedPolicySet = cedarx::UncheckedPolicySet::from_bytes(&wbytes).unwrap();
    let reqs = requests(&sch);
    let splits: &[&[&[&str]]] = &[
        &[&["a", "b"], &["c", "d", "e"]],
        &[&["e", "a"], &["b"], &["d", "c"]],
    ];
    let (mut allow, mut errors) = (0, 0);
    for split in splits {
        let bytes: Vec<Vec<u8>> = split
            .iter()
            .map(|ids| compile_bytes::<kind::FullProgram>(&sch, &policies(ids)).unwrap())
            .collect();
        for optims in [false, true] {
            let sets: Vec<cedarx::UncheckedPolicySet> = bytes
                .iter()
                .map(|b| {
                    if optims {
                        cedarx::UncheckedPolicySet::from_bytes_with(
                            b,
                            &cedarx::LoadOptions { optimize: true },
                        )
                        .unwrap()
                    } else {
                        cedarx::UncheckedPolicySet::from_bytes(b).unwrap()
                    }
                })
                .collect();
            let refs: Vec<&cedarx::UncheckedPolicySet> = sets.iter().collect();
            let multi = UncheckedMultiPolicySet::new(&refs).unwrap();
            assert_eq!(multi.len(), POLICIES.len());
            assert_eq!(multi.sets().len(), split.len());
            assert_eq!(multi.schema_id(), Some(cschema.schema_id()));
            let csets: Vec<cedarx::PolicySet> = sets
                .iter()
                .map(|s| cedarx::PolicySet::new(s.clone(), &cschema).unwrap())
                .collect();
            let crefs: Vec<&cedarx::PolicySet> = csets.iter().collect();
            let checked = MultiPolicySet::new(&crefs).unwrap();
            let cstore = csets[0].check_store(store.clone()).unwrap();
            let mut session = UncheckedMultiSession::new(&multi, &store);
            let mut csession = MultiSession::new(&checked, &cstore);
            let mut vm = Vm::new();
            let mut out = Response::default();
            for req in &reqs {
                let ctx = || format!("{split:?}, optims {optims}: {req}");
                let r = cedar::request(req).unwrap();
                let preq = LoadedRequest::new(&r).unwrap();
                let got = multi.is_authorized(&mut vm, &store, &preq).unwrap();
                let gids = ids_of(&got, |i| multi.policy(i).id.clone());
                let want = wset.is_authorized(&mut vm, &store, &preq).unwrap();
                let wids = ids_of(&want, |i| wset.policy(i).id.clone());
                assert_eq!(sorted(&gids), sorted(&wids), "whole artifact, {}", ctx());
                assert_eq!(
                    sorted(&gids),
                    cedar_response(req, &whole, &es),
                    "cedar, {}",
                    ctx()
                );
                // the errors of a policy are those of the whole compiled policy set
                let errs: BTreeMap<_, _> = gids.2.iter().cloned().collect();
                let werrs: BTreeMap<_, _> = wids.2.iter().cloned().collect();
                assert_eq!(errs, werrs, "errors, {}", ctx());
                // global indices are increasing
                assert!(got.determining.windows(2).all(|w| w[0] < w[1]), "{}", ctx());
                assert!(
                    got.erroring.windows(2).all(|w| w[0].0 < w[1].0),
                    "{}",
                    ctx()
                );
                multi
                    .is_authorized_into(&mut vm, &store, &preq, &mut out)
                    .unwrap();
                assert_eq!(out, got, "is_authorized_into, {}", ctx());
                assert_eq!(
                    session.is_authorized(&r).unwrap(),
                    got,
                    "session, {}",
                    ctx()
                );
                let mut sout = Response::default();
                session.is_authorized_into(&r, &mut sout).unwrap();
                assert_eq!(sout, got, "session into, {}", ctx());
                assert_eq!(
                    csession.determining_ids(&got).collect::<Vec<_>>(),
                    got.determining
                        .iter()
                        .map(|&i| checked.policy(i).id.as_str())
                        .collect::<Vec<_>>(),
                    "session ids, {}",
                    ctx()
                );
                assert_eq!(
                    checked
                        .is_authorized_loaded(&mut vm, &cstore, &preq)
                        .unwrap(),
                    got,
                    "checked, {}",
                    ctx()
                );
                checked
                    .is_authorized_loaded_into(&mut vm, &cstore, &preq, &mut sout)
                    .unwrap();
                assert_eq!(sout, got, "checked into, {}", ctx());
                assert_eq!(
                    checked.is_authorized(&cstore, &r).unwrap(),
                    got,
                    "checked one request, {}",
                    ctx()
                );
                assert_eq!(
                    csession.is_authorized(&r).unwrap(),
                    got,
                    "checked session, {}",
                    ctx()
                );
                csession.is_authorized_into(&r, &mut sout).unwrap();
                assert_eq!(sout, got, "checked session into, {}", ctx());
                allow += (got.decision == Decision::Allow) as usize;
                errors += !got.erroring.is_empty() as usize;
            }
        }
    }
    println!(
        "{} requests, {allow} allowed, {errors} with errors",
        reqs.len() * 4
    );
    // the cases are not all of one kind
    assert!(allow > 0 && allow < reqs.len() * 4);
    assert!(errors > 0);
}

/// `locate` inverts the offsets of the sets, including an empty set in the
/// middle, and `policy` reads the set it names.
#[test]
fn locate_inverts_offsets() {
    let sch = schema(SCHEMA);
    let parts: &[&[&str]] = &[&["a", "b"], &[], &["c"], &["d", "e"]];
    let sets: Vec<cedarx::UncheckedPolicySet> = parts
        .iter()
        .map(|ids| compile_unchecked::<kind::FullProgram>(&sch, &policies(ids)).unwrap())
        .collect();
    let refs: Vec<&cedarx::UncheckedPolicySet> = sets.iter().collect();
    let multi = UncheckedMultiPolicySet::new(&refs).unwrap();
    assert_eq!(multi.len(), 5);
    let mut g = 0u32;
    for (s, set) in sets.iter().enumerate() {
        for j in 0..set.policies().len() as u32 {
            assert_eq!(multi.locate(g), (s, j));
            assert_eq!(multi.policy(g).id, set.policy(j).id);
            g += 1;
        }
    }
    assert!(std::panic::catch_unwind(|| multi.locate(5)).is_err());
}

/// The empty list denies with no policies, as Cedar on no policies.
#[test]
fn empty_list_denies() {
    let sch = schema(SCHEMA);
    let es = Entities::from_json_str(ENTITIES, Some(&sch)).unwrap();
    let store = cedar::store(&es).unwrap();
    let multi = UncheckedMultiPolicySet::new(&[]).unwrap();
    assert_eq!(multi.len(), 0);
    assert!(multi.is_empty());
    assert_eq!(multi.schema_id(), None);
    let mut vm = Vm::new();
    for req in requests(&sch) {
        let preq = LoadedRequest::new(&cedar::request(&req).unwrap()).unwrap();
        assert_eq!(
            multi.is_authorized(&mut vm, &store, &preq).unwrap(),
            Response::default()
        );
        assert_eq!(
            cedar_response(&req, &PolicySet::new(), &es),
            (Decision::Deny, vec![], vec![])
        );
    }
}

/// `UncheckedMultiPolicySet::new` rejects a set without a schema id, sets of two
/// schemas, and the same set twice (duplicated ids); `MultiPolicySet::new`
/// rejects checked sets of different compiled schemas and the empty list; a
/// checked runner rejects a `Store` of another compiled schema.
#[test]
fn rejected() {
    let sch = schema(SCHEMA);
    let other = schema(&format!(
        "{SCHEMA} action delete appliesTo {{ principal: User, resource: Doc }};"
    ));
    let ab = compile_bytes::<kind::FullProgram>(&sch, &policies(&["a", "b"])).unwrap();
    let c = compile_unchecked::<kind::FullProgram>(&sch, &policies(&["c"])).unwrap();
    let c_other = compile_unchecked::<kind::FullProgram>(&other, &policies(&["c"])).unwrap();
    let set_ab: cedarx::UncheckedPolicySet = cedarx::UncheckedPolicySet::from_bytes(&ab).unwrap();
    let mut none = ab.clone();
    let at = cedarx_kernel::cepa::SCHEMA_ID_AT;
    none[at..at + cedarx_kernel::schema::SCHEMA_ID_LEN].fill(0);
    let set_none: cedarx::UncheckedPolicySet =
        cedarx::UncheckedPolicySet::from_bytes(&none).unwrap();
    assert_eq!(set_none.metadata().schema_id, None);

    let e = UncheckedMultiPolicySet::new(&[&c, &set_none]).unwrap_err();
    assert!(e.message().contains("no schema id"), "{e}");
    let e = UncheckedMultiPolicySet::new(&[&set_none]).unwrap_err();
    assert!(e.message().contains("no schema id"), "{e}");
    let e = UncheckedMultiPolicySet::new(&[&set_ab, &c_other]).unwrap_err();
    assert!(e.message().contains("different schemas"), "{e}");
    let e = UncheckedMultiPolicySet::new(&[&set_ab, &c, &set_ab]).unwrap_err();
    assert!(
        e.message().contains(r#""a""#) && e.message().contains("0 and 2"),
        "{e}"
    );
    assert!(UncheckedMultiPolicySet::new(&[&set_ab, &c]).is_ok());

    let cschema = compile_schema(&sch).unwrap().into_shared();
    let cother = compile_schema(&other).unwrap().into_shared();
    // checked sets carry their compiled schema; a runner over sets of two
    // schemas is rejected, and the empty list has no schema.
    let cset_ab = cedarx::PolicySet::new(set_ab.clone(), &cschema).unwrap();
    let cset_c = cedarx::PolicySet::new(c.clone(), &cschema).unwrap();
    let cset_c_other = cedarx::PolicySet::new(c_other.clone(), &cother).unwrap();
    let e = MultiPolicySet::new(&[&cset_ab, &cset_c_other]).unwrap_err();
    assert!(e.message().contains("different schemas"), "{e}");
    // a set whose schema id does not match its compiled schema is rejected at
    // the checked single set.
    let e = cedarx::PolicySet::new(set_none.clone(), &cschema).unwrap_err();
    assert!(e.message().contains("no schema id"), "{e}");
    let e = MultiPolicySet::new(&[]).unwrap_err();
    assert!(e.message().contains("at least one set"), "{e}");

    // a store checked by another compiled schema of the same schema
    let es = Entities::from_json_str(ENTITIES, Some(&sch)).unwrap();
    let store = cedar::store(&es).unwrap();
    let checked = MultiPolicySet::new(&[&cset_ab, &cset_c]).unwrap();
    let cschema2 = CompiledSchema::from_bytes(&compile_schema_bytes(&sch).unwrap())
        .unwrap()
        .into_shared();
    let single = cedarx::PolicySet::new(set_ab.clone(), &cschema2).unwrap();
    let ostore = single.check_store(store.clone()).unwrap();
    let mine = cset_ab.check_store(store).unwrap();
    let req = &requests(&sch)[0];
    let preq = LoadedRequest::new(&cedar::request(req).unwrap()).unwrap();
    let mut vm = Vm::new();
    assert_eq!(
        checked.is_authorized_loaded(&mut vm, &ostore, &preq),
        Err(AuthzError::Invalid(SchemaError::OtherCompiledSchema))
    );
    assert!(checked.is_authorized_loaded(&mut vm, &mine, &preq).is_ok());
    let mut s = MultiSession::new(&checked, &ostore);
    assert_eq!(
        s.is_authorized(&cedar::request(req).unwrap()),
        Err(AuthzError::Invalid(SchemaError::OtherCompiledSchema))
    );
}

/// FNV-1a, so that the scope splits do not change from run to run.
fn fnv(s: &str) -> u64 {
    s.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ b as u64).wrapping_mul(0x100_0000_01b3)
    })
}

/// `statics` in `n` subsets: subset `key(i, p) % n` holds the policy `p` at `i`.
/// Empty subsets are dropped.
fn split_static(
    statics: &[Policy],
    n: usize,
    key: impl Fn(usize, &Policy) -> usize,
) -> Vec<PolicySet> {
    let mut out: Vec<PolicySet> = (0..n).map(|_| PolicySet::new()).collect();
    for (i, p) in statics.iter().enumerate() {
        out[key(i, p) % n].add(p.clone()).unwrap();
    }
    out.retain(|s| s.policies().next().is_some());
    out
}

/// On each benchmark case (the `benches` fixtures and the cedar-benchmarking
/// tasks that load and compile), the static policies are split into subsets
/// three ways: round-robin into 3, and by the principal and by the resource
/// constraint, hashed into at most 8. On a case with templates, the templates
/// and their links (`fixture::with_links`) form one more subset. Each subset is
/// compiled on its own and loaded by both loaders. On every request,
/// `UncheckedMultiPolicySet::is_authorized` must give cedar-policy's decision,
/// determining and erroring policies on the whole set, and those of one
/// compiled policy set of the whole set, with the same error per policy; and
/// `is_authorized_into` with one reused `Response`, `UncheckedMultiSession` and
/// `MultiPolicySet` must give the same response.
#[test]
fn split_cases() {
    let mut summary = Vec::new();
    let mut total = 0usize;
    for c in fixture::cases(2_000) {
        let f = match c {
            Ok(f) if !f.requests.is_empty() => f,
            Ok(f) => {
                summary.push(format!("{}: skipped, no request", f.name));
                continue;
            }
            Err((n, e)) => {
                summary.push(format!("{n}: skipped, {e}"));
                continue;
            }
        };
        let required = !f.name.starts_with("cbm/");
        let wbytes = match compile_bytes::<kind::FullProgram>(&f.schema, &f.policies) {
            Ok(b) => b,
            Err(e) if !required => {
                let first = e.to_string().lines().next().unwrap_or("").to_string();
                summary.push(format!("{}: skipped, {first}", f.name));
                continue;
            }
            Err(e) => panic!("{}: cedarc: {e}", f.name),
        };
        let wset: cedarx::UncheckedPolicySet =
            cedarx::UncheckedPolicySet::from_bytes(&wbytes).unwrap();
        let cschema = compile_schema(&f.schema).unwrap().into_shared();
        let store = cedar::store(&f.entities).unwrap();

        let mut statics: Vec<Policy> = f
            .policies
            .policies()
            .filter(|p| p.template_id().is_none())
            .cloned()
            .collect();
        statics.sort_by_key(|p| p.id().to_string());
        // The templates and their links, without the static policies.
        let templated = (f.policies.templates().next().is_some()).then(|| {
            let mut t = f.policies.clone();
            for p in &statics {
                t.remove_static(p.id().clone()).unwrap();
            }
            t
        });
        let mut splits: Vec<(&str, Vec<PolicySet>)> = vec![
            ("policy", split_static(&statics, 3, |i, _| i)),
            (
                "principal",
                split_static(&statics, 8, |_, p| {
                    fnv(&format!("{:?}", p.principal_constraint())) as usize
                }),
            ),
            (
                "resource",
                split_static(&statics, 8, |_, p| {
                    fnv(&format!("{:?}", p.resource_constraint())) as usize
                }),
            ),
        ];
        if let Some(t) = &templated
            && t.policies().next().is_some()
        {
            for (_, s) in &mut splits {
                s.push(t.clone());
            }
        }

        // cedar-policy's response and that of the whole compiled policy set, per request.
        let mut vm = Vm::new();
        let authorizer = cedar_policy::Authorizer::new();
        let reqs: Vec<_> = f
            .requests
            .iter()
            .map(|req| {
                let r = cedar::request(req).unwrap();
                let preq = LoadedRequest::new(&r).unwrap();
                let w = wset.is_authorized(&mut vm, &store, &preq).unwrap();
                let wids = ids_of(&w, |i| wset.policy(i).id.clone());
                let exp = authorizer.is_authorized(req, &f.policies, &f.entities);
                let dec = match exp.decision() {
                    cedar_policy::Decision::Allow => Decision::Allow,
                    cedar_policy::Decision::Deny => Decision::Deny,
                };
                let mut det: Vec<String> =
                    exp.diagnostics().reason().map(|p| p.to_string()).collect();
                det.sort();
                let mut err: Vec<String> = exp
                    .diagnostics()
                    .errors()
                    .map(|e| match e {
                        cedar_policy::AuthorizationError::PolicyEvaluationError(e) => {
                            e.policy_id().to_string()
                        }
                    })
                    .collect();
                err.sort();
                (req, r, preq, wids, (dec, det, err))
            })
            .collect();

        let mut sizes = Vec::new();
        for (name, subsets) in &splits {
            sizes.push(format!("{name} {}", subsets.len()));
            let bytes: Vec<Vec<u8>> = subsets
                .iter()
                .map(|s| {
                    compile_bytes::<kind::FullProgram>(&f.schema, s)
                        .unwrap_or_else(|e| panic!("{}: {name} subset: {e}", f.name))
                })
                .collect();
            for optims in [false, true] {
                let sets: Vec<cedarx::UncheckedPolicySet> = bytes
                    .iter()
                    .map(|b| {
                        if optims {
                            cedarx::UncheckedPolicySet::from_bytes_with(
                                b,
                                &cedarx::LoadOptions { optimize: true },
                            )
                            .unwrap()
                        } else {
                            cedarx::UncheckedPolicySet::from_bytes(b).unwrap()
                        }
                    })
                    .collect();
                let refs: Vec<&cedarx::UncheckedPolicySet> = sets.iter().collect();
                let multi = UncheckedMultiPolicySet::new(&refs).unwrap();
                assert_eq!(multi.len(), wset.policies().len(), "{}: {name}", f.name);
                let csets: Vec<cedarx::PolicySet> = sets
                    .iter()
                    .map(|s| cedarx::PolicySet::new(s.clone(), &cschema).unwrap())
                    .collect();
                let crefs: Vec<&cedarx::PolicySet> = csets.iter().collect();
                let checked = MultiPolicySet::new(&crefs).unwrap();
                let cstore = csets[0].check_store(store.clone()).unwrap();
                let mut session = UncheckedMultiSession::new(&multi, &store);
                let mut out = Response::default();
                for (req, r, preq, wids, cedar_ids) in &reqs {
                    let ctx = || format!("{}: {name}, optims {optims}: {req}", f.name);
                    let got = multi.is_authorized(&mut vm, &store, preq).unwrap();
                    let gids = ids_of(&got, |i| multi.policy(i).id.clone());
                    assert_eq!(&sorted(&gids), cedar_ids, "cedar, {}", ctx());
                    assert_eq!(sorted(&gids), sorted(wids), "whole artifact, {}", ctx());
                    let errs: BTreeMap<_, _> = gids.2.iter().cloned().collect();
                    let werrs: BTreeMap<_, _> = wids.2.iter().cloned().collect();
                    assert_eq!(errs, werrs, "errors, {}", ctx());
                    multi
                        .is_authorized_into(&mut vm, &store, preq, &mut out)
                        .unwrap();
                    assert_eq!(out, got, "is_authorized_into, {}", ctx());
                    assert_eq!(session.is_authorized(r).unwrap(), got, "session, {}", ctx());
                    assert_eq!(
                        checked
                            .is_authorized_loaded(&mut vm, &cstore, preq)
                            .unwrap(),
                        got,
                        "checked, {}",
                        ctx()
                    );
                }
            }
        }
        total += f.requests.len();
        summary.push(format!(
            "{}: {} policies ({} static), subsets per split: {}, {} requests",
            f.name,
            wset.policies().len(),
            statics.len(),
            sizes.join(", "),
            f.requests.len()
        ));
    }
    for s in &summary {
        eprintln!("{s}");
    }
    eprintln!("total requests: {total}");
}
