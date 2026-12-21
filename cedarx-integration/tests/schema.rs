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

//! The compiled schema (`CompiledSchema`, `cedarc --schema`) against
//! cedar-policy's validation of requests and entities.
//!
//! For each fixture, the schema is compiled once. Then, from the first
//! requests and entities of the fixture, the test builds inputs that break the
//! schema in one place each: a context attribute or an entity attribute
//! replaced by a value of each kind, removed, or added; the principal, resource
//! or action replaced by a UID of each declared type (with an eid that is not
//! one of an enum's) or of an undeclared one; a parent or a tag added to an
//! entity. On every input the compiled schema must accept exactly when
//! cedar-policy, given the schema, accepts (`Request::new`,
//! `Entities::from_entities`).
//!
//! `SCHEMA_DUMP=<dir>` also writes, per fixture, `<dir>/<fixture>/input.pb`
//! (the schema) and `requests/NNNNN.pb` (`AuthorizationRequest`s with the
//! inputs), for `cedarx-schema-check`, which compares the Lean checks of the
//! compiled schema (`checkRequest`, `checkEntities`) with Cedar's Lean
//! validation on the same inputs.

use cedarx_integration::{compile_bytes, compile_schema, compile_schema_bytes, fixture};

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{
    Context, Entities, Entity, EntityId, EntityTypeName, EntityUid, PolicySet, Request,
    RestrictedExpression as RE, Schema,
};
use cedarx::{CompiledSchema, cedar};

const REQUESTS: usize = 2;

/// A verdict: accepted, or why not.
type Verdict = Result<(), String>;
/// A request input: what changed, the principal, action and resource, and the context.
type ReqCase = (String, (EntityUid, EntityUid, EntityUid), Vec<(String, RE)>);
const ENTITIES: usize = 10;

/// A value of each kind, and UIDs of every declared type and an undeclared one.
fn values(uids: &[EntityUid]) -> Vec<(String, RE)> {
    let mut v = vec![
        ("long".into(), RE::new_long(7)),
        ("string".into(), RE::new_string("x".into())),
        ("bool".into(), RE::new_bool(true)),
        ("set_long".into(), RE::new_set([RE::new_long(1)])),
        (
            "set_string".into(),
            RE::new_set([RE::new_string("a".into())]),
        ),
        ("set_empty".into(), RE::new_set([])),
        ("record_empty".into(), RE::new_record([]).unwrap()),
        ("decimal".into(), RE::new_decimal("1.0")),
        ("ip".into(), RE::new_ip("1.2.3.4")),
        ("datetime".into(), RE::new_datetime("2024-01-01")),
        ("duration".into(), RE::new_duration("1h")),
    ];
    for u in uids {
        v.push((format!("uid {u}"), RE::new_entity_uid(u.clone())));
    }
    v
}

/// A UID of each declared entity type with eid `x`, and one of an undeclared type.
fn type_uids(schema: &Schema) -> Vec<EntityUid> {
    let mut us: Vec<EntityUid> = schema
        .entity_types()
        .map(|t| EntityUid::from_type_name_and_id(t.clone(), EntityId::new("x")))
        .collect();
    us.push(EntityUid::from_str(r#"ZzUndeclared::"q""#).unwrap());
    us
}

struct Dump {
    dir: PathBuf,
    n: usize,
    pols: Vec<u8>,
}

impl Dump {
    fn new(root: &Path, name: &str, schema: &Schema) -> Dump {
        let dir = root.join(name.replace('/', "_"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("requests")).unwrap();
        let input = cedar::validation_request(schema, &PolicySet::new()).unwrap();
        std::fs::write(dir.join("input.pb"), input).unwrap();
        Dump {
            dir,
            n: 0,
            pols: PolicySet::new().encode().unwrap(),
        }
    }

    fn write(&mut self, req: &Request, es: &Entities) {
        let m = fixture::authorization_request(
            &req.encode().unwrap(),
            &self.pols,
            &es.encode().unwrap(),
        );
        let p = self.dir.join("requests").join(format!("{:05}.pb", self.n));
        std::fs::write(p, m).unwrap();
        self.n += 1;
    }
}

#[derive(Default)]
struct Tally {
    checked: usize,
    accepted: usize,
    mismatches: Vec<String>,
}

impl Tally {
    fn add(&mut self, what: String, spec: Verdict, ours: Verdict) {
        self.checked += 1;
        if spec.is_ok() {
            self.accepted += 1;
        }
        if spec.is_ok() != ours.is_ok() {
            self.mismatches.push(format!(
                "{what}: cedar-policy {}, compiled schema {}",
                spec.err().unwrap_or("accepts".into()),
                ours.err().unwrap_or("accepts".into())
            ));
        }
    }
}

fn context_pairs(c: &Context) -> Vec<(String, RE)> {
    c.clone().into_iter().collect()
}

/// A request built with no schema, as both cedar-policy's validation and the
/// compiled schema see it.
fn check_req(
    schema: &Schema,
    compiled_schema: &CompiledSchema,
    (p, a, r): (&EntityUid, &EntityUid, &EntityUid),
    ctx: Vec<(String, RE)>,
) -> Option<(Request, Verdict, Verdict)> {
    let ctx = Context::from_pairs(ctx).ok()?;
    let spec = Request::new(p.clone(), a.clone(), r.clone(), ctx.clone(), Some(schema))
        .map(|_| ())
        .map_err(|e| e.to_string());
    let req = Request::new(p.clone(), a.clone(), r.clone(), ctx, None).unwrap();
    let ours = compiled_schema
        .check_request(&cedar::request(&req).unwrap())
        .map_err(|e| e.to_string());
    Some((req, spec, ours))
}

fn run_fixture(
    f: &fixture::Fixture,
    compiled_schema: &CompiledSchema,
    dump: &mut Option<Dump>,
    t: &mut Tally,
) {
    let uids = type_uids(&f.schema);
    let vals = values(&uids);
    let actions: Vec<EntityUid> = f.schema.actions().cloned().collect();
    // The fixture's own requests and entities are valid.
    for r in &f.requests {
        let ours = compiled_schema.check_request(&cedar::request(r).unwrap());
        t.add(
            format!("{} valid request", f.name),
            Ok(()),
            ours.map_err(|e| e.to_string()),
        );
    }
    let all: Vec<cedarx::Entity> = f
        .entities
        .iter()
        .map(|e| cedar::entity(e).unwrap())
        .collect();
    t.add(
        format!("{} valid entities", f.name),
        Ok(()),
        compiled_schema
            .check_entities(&all)
            .map_err(|e| e.to_string()),
    );

    // Requests.
    for r in f.requests.iter().take(REQUESTS) {
        let (p, a, res) = (
            r.principal().unwrap(),
            r.action().unwrap(),
            r.resource().unwrap(),
        );
        let base = context_pairs(r.context().unwrap());
        let mut cases: Vec<ReqCase> = Vec::new();
        let same = (p.clone(), a.clone(), res.clone());
        for (i, (k, _)) in base.iter().enumerate() {
            for (vn, v) in &vals {
                let mut c = base.clone();
                c[i].1 = v.clone();
                cases.push((format!("context.{k} = {vn}"), same.clone(), c));
            }
            let mut c = base.clone();
            c.remove(i);
            cases.push((format!("context without {k}"), same.clone(), c));
        }
        let mut c = base.clone();
        c.push(("zz_extra".into(), RE::new_long(1)));
        cases.push(("context with zz_extra".into(), same.clone(), c));
        for u in &uids {
            cases.push((
                format!("principal {u}"),
                (u.clone(), a.clone(), res.clone()),
                base.clone(),
            ));
            cases.push((
                format!("resource {u}"),
                (p.clone(), a.clone(), u.clone()),
                base.clone(),
            ));
        }
        let mut acts = actions.clone();
        acts.push(EntityUid::from_str(r#"Action::"zz_undeclared""#).unwrap());
        for x in acts {
            cases.push((
                format!("action {x}"),
                (p.clone(), x, res.clone()),
                base.clone(),
            ));
        }
        for (what, (p, a, r), ctx) in cases {
            if let Some((req, spec, ours)) =
                check_req(&f.schema, compiled_schema, (&p, &a, &r), ctx)
            {
                t.add(format!("{}: {what}", f.name), spec, ours);
                if let Some(d) = dump {
                    d.write(&req, &f.entities);
                }
            }
        }
    }

    // Entities: one entity changed, with the action entities.
    let action_set: HashSet<&EntityUid> = actions.iter().collect();
    let act_entities: Vec<Entity> = f
        .entities
        .iter()
        .filter(|e| action_set.contains(&e.uid()))
        .cloned()
        .collect();
    let first_req = f.requests.first();
    let mut n = 0;
    for e in f.entities.iter() {
        if action_set.contains(&e.uid()) || !cedar::entity(e).unwrap().tags.is_empty() {
            continue;
        }
        if n == ENTITIES {
            break;
        }
        n += 1;
        let (uid, attrs, parents) = e.clone().into_inner();
        let mut cases: Vec<(String, Entity)> = Vec::new();
        let mk = |a: HashMap<String, RE>, ps: HashSet<EntityUid>| {
            Entity::new(uid.clone(), a, ps).map_err(|e| e.to_string())
        };
        for k in attrs.keys() {
            for (vn, v) in &vals {
                let mut a = attrs.clone();
                a.insert(k.clone(), v.clone());
                if let Ok(x) = mk(a, parents.clone()) {
                    cases.push((format!("{uid}.{k} = {vn}"), x));
                }
            }
            let mut a = attrs.clone();
            a.remove(k);
            cases.push((
                format!("{uid} without {k}"),
                mk(a, parents.clone()).unwrap(),
            ));
        }
        let mut a = attrs.clone();
        a.insert("zz_extra".into(), RE::new_long(1));
        cases.push((
            format!("{uid} with zz_extra"),
            mk(a, parents.clone()).unwrap(),
        ));
        for u in &uids {
            let mut ps = parents.clone();
            ps.insert(u.clone());
            cases.push((format!("{uid} in {u}"), mk(attrs.clone(), ps).unwrap()));
        }
        cases.push((
            format!("{uid} with a tag"),
            Entity::new_with_tags(
                uid.clone(),
                attrs.clone(),
                parents.clone(),
                [("zz_tag".to_string(), RE::new_long(1))],
            )
            .unwrap(),
        ));
        if !EntityTypeName::from_str("ZzUndeclared").is_ok_and(|t| &t == uid.type_name()) {
            let other = EntityUid::from_str(r#"ZzUndeclared::"e""#).unwrap();
            cases.push((
                format!("{uid} as {other}"),
                Entity::new(other, attrs.clone(), parents.clone()).unwrap(),
            ));
        }
        for (what, x) in cases {
            let mut list = act_entities.clone();
            list.push(x.clone());
            let spec = Entities::from_entities(
                std::iter::once(x.clone()).chain(act_entities.clone()),
                Some(&f.schema),
            )
            .map(|_| ())
            .map_err(|e| e.to_string());
            let Ok(es) = Entities::from_entities(list, None) else {
                continue;
            };
            let ours: Vec<cedarx::Entity> = es.iter().map(|e| cedar::entity(e).unwrap()).collect();
            t.add(
                format!("{}: {what}", f.name),
                spec,
                compiled_schema
                    .check_entities(&ours)
                    .map_err(|e| e.to_string()),
            );
            if let (Some(d), Some(r)) = (dump.as_mut(), first_req) {
                d.write(r, &es);
            }
        }
    }
}

#[test]
fn compiled_schema_agrees_with_cedar_policy() {
    let dump_root = std::env::var_os("SCHEMA_DUMP").map(PathBuf::from);
    let fixtures: Vec<fixture::Fixture> = fixture::cases(20).into_iter().flatten().collect();
    let mut t = Tally::default();
    let mut lines = Vec::new();
    for f in &fixtures {
        let compiled_schema = compile_schema(&f.schema)
            .unwrap_or_else(|e| panic!("{}: cedarc --schema: {e}", f.name));
        let mut dump = dump_root.as_ref().map(|r| Dump::new(r, &f.name, &f.schema));
        let (c0, a0, m0) = (t.checked, t.accepted, t.mismatches.len());
        run_fixture(f, &compiled_schema, &mut dump, &mut t);
        lines.push(format!(
            "{:<45} {:>6} inputs {:>6} valid {:>4} mismatches",
            f.name,
            t.checked - c0,
            t.accepted - a0,
            t.mismatches.len() - m0
        ));
    }
    for l in &lines {
        println!("{l}");
    }
    println!(
        "{} inputs, {} valid, {} mismatches",
        t.checked,
        t.accepted,
        t.mismatches.len()
    );
    for m in t.mismatches.iter().take(40) {
        println!("  {m}");
    }
    assert!(t.mismatches.is_empty());
}

/// `cedarx::PolicySet`: on each fixture, a checked store and the fixture's
/// requests give the responses of the unchecked policy set; a request with an
/// undeclared context attribute, which cedar-policy rejects with the schema,
/// is `AuthzError::Invalid`; and a store checked by another compiled schema
/// is refused. The same with the load-time rewrites (`from_bytes_with`)
/// and through a `Session`, whose `is_authorized_into` (one reused
/// `Response`) answers as its `is_authorized`. `reload` and
/// `reload_with` reject the artifact of another schema and a decision
/// artifact, leaving the set unchanged; after `reload` of the same artifact,
/// the store checked before answers as above.
#[test]
fn checked_policy_set() {
    use cedarx::{AuthzError, PackedRequest, SchemaError, Session, UncheckedStore, Vm, kind};
    let fixtures: Vec<fixture::Fixture> = fixture::fixture_dirs()
        .iter()
        .map(|d| fixture::load(d, 20))
        .collect();
    let mut cases = 0;
    let mut other: Option<cedarx::PolicySet> = None;
    let mut other_cesc: Option<Vec<u8>> = None;
    let mut other_art: Option<Vec<u8>> = None;
    let mut rejected = 0;
    for f in &fixtures {
        if f.requests.is_empty() {
            continue;
        }
        let Ok(art) = compile_bytes::<kind::FullProgram>(&f.schema, &f.policies) else {
            continue;
        };
        let dart = compile_bytes::<kind::DecisionProgram>(&f.schema, &f.policies).unwrap();
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        let mut set: cedarx::PolicySet =
            cedarx::PolicySet::from_bytes(&fixture::shared(&cesc), &art).unwrap();
        assert_eq!(
            set.inner().metadata().schema_id,
            Some(set.compiled_schema().schema_id()),
            "{}",
            f.name
        );
        // the compiled schema of the previous fixture, of another schema, is rejected
        if let Some(prev) = &other_cesc {
            let pc = cedarx::CompiledSchema::from_bytes(prev).unwrap();
            if pc.schema_id() != set.compiled_schema().schema_id() {
                let e = cedarx::PolicySet::<kind::FullProgram>::from_bytes(
                    &fixture::shared(prev),
                    &art,
                )
                .unwrap_err();
                assert!(e.message().contains("different schemas"), "{}: {e}", f.name);
                // the artifact of the previous fixture is not reloaded, and the
                // set is unchanged
                let prev_art = other_art.as_deref().unwrap();
                let before = set.inner().metadata().clone();
                let e = set.reload(prev_art).unwrap_err();
                assert!(e.message().contains("different schemas"), "{}: {e}", f.name);
                let e = set
                    .reload_with(prev_art, &cedarx::LoadOptions { optimize: true })
                    .unwrap_err();
                assert!(e.message().contains("different schemas"), "{}: {e}", f.name);
                assert_eq!(set.inner().metadata(), &before, "{}", f.name);
                rejected += 1;
            }
        }
        other_cesc = Some(cesc.clone());
        other_art = Some(art.clone());
        // the same compiled schema, so the stores `set` checks are checked for `dset`
        let dset = cedarx::PolicySet::new(
            cedarx::UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dart).unwrap(),
            set.compiled_schema(),
        )
        .unwrap();
        let ents: Vec<cedarx::Entity> = f
            .entities
            .iter()
            .map(|e| cedar::entity(e).unwrap())
            .collect();
        let oset: cedarx::PolicySet = cedarx::PolicySet::from_bytes_with(
            &fixture::shared(&cesc),
            &art,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap();
        let odset = cedarx::PolicySet::<kind::DecisionProgram>::from_bytes_with(
            &fixture::shared(&cesc),
            &dart,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap();
        assert!(
            cedarx::PolicySet::<kind::DecisionProgram>::from_bytes_with(
                &fixture::shared(&cesc),
                &art,
                &cedarx::LoadOptions { optimize: true }
            )
            .is_err()
        );
        assert!(
            cedarx::PolicySet::<kind::FullProgram>::from_bytes_with(
                &fixture::shared(&cesc),
                &dart,
                &cedarx::LoadOptions { optimize: true }
            )
            .is_err()
        );
        let store = set
            .check_store(UncheckedStore::new(ents.clone()).unwrap())
            .unwrap();
        let ostore = oset
            .check_store(UncheckedStore::new(ents.clone()).unwrap())
            .unwrap();
        let odstore = odset
            .check_store(UncheckedStore::new(ents).unwrap())
            .unwrap();
        // a decision artifact is not reloaded into a full set, and the set is
        // unchanged; the same artifact is, and `store`, checked before, stays
        // checked for it (the loop below)
        let (before, n) = (set.inner().metadata().clone(), set.inner().policies().len());
        assert!(set.reload(&dart).is_err(), "{}", f.name);
        assert!(
            set.reload_with(&dart, &cedarx::LoadOptions { optimize: true })
                .is_err(),
            "{}",
            f.name
        );
        assert_eq!(set.inner().metadata(), &before, "{}", f.name);
        assert_eq!(set.inner().policies().len(), n, "{}", f.name);
        set.reload(&art).unwrap();
        let mut vm = Vm::new();
        let mut session = Session::new(&set, &store);
        let mut dsession = Session::new(&dset, &store);
        let mut out = cedarx::Response::default();
        for r in &f.requests {
            let req = cedar::request(r).unwrap();
            let p = PackedRequest::new(&req).unwrap();
            let want = set.inner().is_authorized(&mut vm, store.store(), &p);
            assert_eq!(
                set.is_authorized_packed(&mut vm, &store, &p),
                want,
                "{}",
                f.name
            );
            assert_eq!(
                oset.is_authorized_packed(&mut vm, &ostore, &p),
                want,
                "{}",
                f.name
            );
            assert_eq!(session.is_authorized(&req), want, "{}", f.name);
            assert_eq!(
                session
                    .is_authorized_into(&req, &mut out)
                    .map(|()| out.clone()),
                want,
                "is_authorized_into, {}",
                f.name
            );
            let want = dset.inner().decide(&mut vm, store.store(), &p);
            assert_eq!(dset.decide_packed(&mut vm, &store, &p), want, "{}", f.name);
            assert_eq!(
                odset.decide_packed(&mut vm, &odstore, &p),
                want,
                "{}",
                f.name
            );
            assert_eq!(dsession.decide(&req), want, "{}", f.name);
            cases += 1;
        }
        let r = &f.requests[0];
        let mut ctx = context_pairs(r.context().unwrap());
        ctx.push(("zz_undeclared".into(), RE::new_long(1)));
        let (p, a, res) = (
            r.principal().unwrap(),
            r.action().unwrap(),
            r.resource().unwrap(),
        );
        if let Some((req, Err(_), Err(_))) =
            check_req(&f.schema, set.compiled_schema(), (p, a, res), ctx)
        {
            let req = cedar::request(&req).unwrap();
            let pr = PackedRequest::new(&req).unwrap();
            let bad = || -> Result<(), AuthzError> {
                Err(AuthzError::Invalid(SchemaError::Context {
                    action: req.action.clone(),
                }))
            };
            assert_eq!(
                set.is_authorized_packed(&mut vm, &store, &pr).map(|_| ()),
                bad(),
                "{}",
                f.name
            );
            assert_eq!(dset.decide_packed(&mut vm, &store, &pr).map(|_| ()), bad());
            assert_eq!(session.is_authorized(&req).map(|_| ()), bad());
            assert_eq!(session.is_authorized_into(&req, &mut out), bad());
            assert_eq!(dsession.decide(&req).map(|_| ()), bad());
        } else {
            panic!("{}: an undeclared context attribute is accepted", f.name);
        }
        if let Some(o) = &other {
            let p = PackedRequest::new(&cedar::request(r).unwrap()).unwrap();
            assert_eq!(
                o.is_authorized_packed(&mut vm, &store, &p).map(|_| ()),
                Err(AuthzError::Invalid(SchemaError::OtherCompiledSchema))
            );
            let mut os = Session::new(o, &store);
            assert_eq!(
                os.is_authorized(&cedar::request(r).unwrap()).map(|_| ()),
                Err(AuthzError::Invalid(SchemaError::OtherCompiledSchema))
            );
        }
        other = Some(set);
    }
    println!(
        "{cases} requests through cedarx::PolicySet; {rejected} compiled schemas of another schema rejected"
    );
    assert!(cases > 0);
    assert!(rejected > 0);
}

/// An artifact whose schema id is zeros, as `cedarc` writes for a schema that
/// `cedarc --schema` does not compile (here the id of a compiled artifact,
/// overwritten; the kernel does not read it): `PolicySet::from_bytes` loads it
/// with no schema id, `cedarx::PolicySet::from_bytes` rejects it, and `reload`
/// and `reload_with` reject it, leaving the set unchanged.
#[test]
fn checked_policy_set_without_schema_id() {
    use cedarx::kind;
    let (schema, _) = Schema::from_cedarschema_str(
        "entity User; entity Doc;
         action read appliesTo { principal: User, resource: Doc };",
    )
    .unwrap();
    let policies = PolicySet::from_str(r#"permit(principal, action, resource);"#).unwrap();
    let art = compile_bytes::<kind::FullProgram>(&schema, &policies).unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let mut none = art.clone();
    let at = cedarx_kernel::artifact::SCHEMA_ID_AT;
    none[at..at + cedarx_kernel::schema::SCHEMA_ID_LEN].fill(0);
    let p = cedarx::UncheckedPolicySet::<kind::FullProgram>::from_bytes(&none).unwrap();
    assert_eq!(p.metadata().schema_id, None);
    let e = cedarx::PolicySet::<kind::FullProgram>::from_bytes(&fixture::shared(&cesc), &none)
        .unwrap_err();
    assert!(e.message().contains("no schema id"), "{e}");
    let mut set: cedarx::PolicySet =
        cedarx::PolicySet::from_bytes(&fixture::shared(&cesc), &art).unwrap();
    let before = set.inner().metadata().clone();
    let e = set.reload(&none).unwrap_err();
    assert!(e.message().contains("no schema id"), "{e}");
    let e = set
        .reload_with(&none, &cedarx::LoadOptions { optimize: true })
        .unwrap_err();
    assert!(e.message().contains("no schema id"), "{e}");
    assert_eq!(set.inner().metadata(), &before);
    assert!(before.schema_id.is_some());
}

/// The request errors name the part that fails, in the order the kernel checks them: the action,
/// the principal, the resource, the context.
#[test]
fn request_errors_name_the_part() {
    use cedarx::{Request, SchemaError, Value};
    let (schema, _) = Schema::from_cedarschema_str(
        "entity User; entity Doc;
         action read appliesTo { principal: User, resource: Doc, context: { n: Long } };",
    )
    .unwrap();
    let cs = CompiledSchema::from_bytes(&compile_schema_bytes(&schema).unwrap()).unwrap();
    let uid = |s: &str| cedar::uid(&EntityUid::from_str(s).unwrap());
    let req = |p: &str, a: &str, r: &str, n: Value| Request {
        principal: uid(p),
        action: uid(a),
        resource: uid(r),
        context: [("n".to_string(), n)].into(),
    };
    let (u, d, rd) = (r#"User::"u""#, r#"Doc::"d""#, r#"Action::"read""#);
    let action = uid(rd);
    for (r, want) in [
        (req(u, rd, d, Value::Long(1)), Ok(())),
        (
            req(u, r#"Action::"write""#, d, Value::Long(1)),
            Err(SchemaError::UnknownAction(uid(r#"Action::"write""#))),
        ),
        (
            req(d, rd, d, Value::Long(1)),
            Err(SchemaError::Principal {
                action: action.clone(),
                principal: uid(d),
            }),
        ),
        (
            req(u, rd, u, Value::Long(1)),
            Err(SchemaError::Resource {
                action: action.clone(),
                resource: uid(u),
            }),
        ),
        (
            req(u, rd, d, Value::Bool(true)),
            Err(SchemaError::Context {
                action: action.clone(),
            }),
        ),
    ] {
        assert_eq!(cs.check_request(&r), want, "{r:?}");
    }
}

/// A value nested deeper than `MAX_DEPTH` is `TooDeep` when converted, before the conversion
/// recurses past the limit.
#[test]
fn too_deep_value() {
    use cedarx::{PackError, Value};
    let max = cedarx::arena::MAX_DEPTH;
    for (n, ok) in [(max, true), (max + 1, false)] {
        let mut v = Value::Long(1);
        for _ in 0..n {
            v = Value::Set(vec![v]);
        }
        assert_eq!(v.to_pvalue().err(), (!ok).then_some(PackError::TooDeep));
    }
}

/// `cedarx::PolicySet::check_store` adds the schema's action entities that the
/// store lacks: on a small hierarchy (`edit` in `view` in `read`), a store with
/// none, some or all of them, or with `edit` in `view` only, checks, and gives
/// the store of cedar-policy's `Entities` read with the schema, and its
/// answers. The Lean `checkStore` accepts the `edit` in `view` store too
/// (`hierTests`, `spec/Tests/SchemaCheck.lean`). An action entity of the
/// store whose ancestors or attributes are not the schema's is rejected, as
/// before.
#[test]
fn check_store_adds_actions() {
    use cedarx::{Decision, PackedRequest, SchemaError, UncheckedStore, Vm, kind};
    let (schema, _) = Schema::from_cedarschema_str(
        "entity User; entity Doc;
         action read appliesTo { principal: User, resource: Doc };
         action view in [read] appliesTo { principal: User, resource: Doc };
         action edit in [view] appliesTo { principal: User, resource: Doc };",
    )
    .unwrap();
    let policies = PolicySet::from_str(
        r#"permit(principal, action in Action::"view", resource);
           forbid(principal, action == Action::"edit", resource) unless { principal == User::"alice" };"#,
    )
    .unwrap();
    let art = compile_bytes::<kind::FullProgram>(&schema, &policies).unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let set: cedarx::PolicySet =
        cedarx::PolicySet::from_bytes(&fixture::shared(&cesc), &art).unwrap();
    let uid = |s: &str| cedar::uid(&EntityUid::from_str(s).unwrap());
    let ent = |s: &str, ps: &[&str]| {
        ps.iter()
            .fold(cedarx::Entity::new(uid(s)), |e, p| e.parent(uid(p)))
    };
    let users = || {
        vec![
            ent(r#"User::"alice""#, &[]),
            ent(r#"User::"bob""#, &[]),
            ent(r#"Doc::"d""#, &[]),
        ]
    };
    let want = cedar::store(
        &Entities::from_json_str(
            r#"[{"uid":{"type":"User","id":"alice"},"attrs":{},"parents":[]},
                {"uid":{"type":"User","id":"bob"},"attrs":{},"parents":[]},
                {"uid":{"type":"Doc","id":"d"},"attrs":{},"parents":[]}]"#,
            Some(&schema),
        )
        .unwrap(),
    )
    .unwrap();
    let read = ent(r#"Action::"read""#, &[]);
    let view = ent(r#"Action::"view""#, &[r#"Action::"read""#]);
    let edit = ent(
        r#"Action::"edit""#,
        &[r#"Action::"view""#, r#"Action::"read""#],
    );
    let all = [read.clone(), view.clone(), edit.clone()];
    // none, some, all of the actions
    let mut vm = Vm::new();
    for acts in [
        vec![],
        vec![view.clone()],
        vec![edit.clone(), read.clone()],
        all.to_vec(),
        // parents that reach the schema's ancestors only through an added action, or
        // through a given one, which the closure completes; cedar-policy rejects the
        // first (`ActionDeclarationMismatch`), the Lean `addActions` accepts both
        vec![ent(r#"Action::"edit""#, &[r#"Action::"view""#])],
        vec![
            ent(r#"Action::"edit""#, &[r#"Action::"view""#]),
            view.clone(),
        ],
    ] {
        let mut es = users();
        es.extend(acts.iter().cloned());
        let store = set.check_store(UncheckedStore::new(es).unwrap()).unwrap();
        assert_eq!(store.store().canonical(), want.canonical(), "{acts:?}");
        for (p, a, allow) in [
            ("alice", "read", false),
            ("alice", "view", true),
            ("alice", "edit", true),
            ("bob", "view", true),
            ("bob", "edit", false),
        ] {
            let req = cedarx::Request {
                principal: uid(&format!(r#"User::"{p}""#)),
                action: uid(&format!(r#"Action::"{a}""#)),
                resource: uid(r#"Doc::"d""#),
                context: Default::default(),
            };
            let pr = PackedRequest::new(&req).unwrap();
            let d = set
                .is_authorized_packed(&mut vm, &store, &pr)
                .unwrap()
                .decision;
            assert_eq!(d == Decision::Allow, allow, "{acts:?} {p} {a}");
        }
    }
    // with every action, the store is returned as it is
    let mut es = users();
    es.extend(all.iter().cloned());
    let s = UncheckedStore::new(es).unwrap();
    assert!(set.compiled_schema().add_actions(s.clone()).unwrap() == s);
    // an action entity whose ancestors or attributes are not the schema's
    for bad in [
        vec![ent(r#"Action::"view""#, &[])],
        vec![ent(
            r#"Action::"view""#,
            &[r#"Action::"read""#, r#"Action::"edit""#],
        )],
        vec![ent(r#"Action::"edit""#, &[r#"Action::"read""#])],
        vec![
            read.clone(),
            view.clone(),
            ent(
                r#"Action::"edit""#,
                &[r#"Action::"view""#, r#"Action::"read""#, r#"Doc::"d""#],
            ),
        ],
        vec![ent(r#"Action::"read""#, &[]).attr("a", cedarx::Value::Bool(true))],
    ] {
        let mut es = users();
        es.extend(bad.iter().cloned());
        let s = UncheckedStore::new(es).unwrap();
        // the entity named is one of `bad`, or an action whose ancestors the closure over `bad`
        // changed
        let names_bad = |r: Result<(), SchemaError>| match r {
            Err(SchemaError::Entity(u)) => {
                bad.iter().any(|b| b.uid == u) || all.iter().any(|b| b.uid == u)
            }
            _ => false,
        };
        assert!(names_bad(set.check_store(s.clone()).map(|_| ())), "{bad:?}");
        // as the check of the store with the other actions listed
        let mut es = users();
        es.extend(bad.iter().cloned());
        es.extend(
            all.iter()
                .filter(|a| !bad.iter().any(|b| b.uid == a.uid))
                .cloned(),
        );
        assert!(
            names_bad(
                set.compiled_schema()
                    .check_store(&UncheckedStore::new(es).unwrap())
            ),
            "{bad:?}"
        );
    }
}

/// On each fixture, with its action entities taken out of the store, or every
/// other one, `cedarx::PolicySet::check_store` accepts the store, gives the
/// store of the fixture's entities (which cedar-policy read with the schema),
/// and the checked policy sets answer as cedar-policy does on the fixture's
/// entities.
#[test]
fn check_store_without_actions_agrees_with_cedar_policy() {
    use cedarx::{Decision, PackedRequest, UncheckedStore, Vm, kind};
    let authorizer = cedar_policy::Authorizer::new();
    let (mut cases, mut stores) = (0, 0);
    for f in fixture::cases(20).into_iter().flatten() {
        let Ok(art) = compile_bytes::<kind::FullProgram>(&f.schema, &f.policies) else {
            continue;
        };
        let dart = compile_bytes::<kind::DecisionProgram>(&f.schema, &f.policies).unwrap();
        let cesc = compile_schema_bytes(&f.schema).unwrap();
        let set: cedarx::PolicySet =
            cedarx::PolicySet::from_bytes(&fixture::shared(&cesc), &art).unwrap();
        let dset =
            cedarx::PolicySet::<kind::DecisionProgram>::from_bytes(&fixture::shared(&cesc), &dart)
                .unwrap();
        let acts: HashSet<cedarx::EntityUid> = f.schema.actions().map(cedar::uid).collect();
        let ents: Vec<cedarx::Entity> = f
            .entities
            .iter()
            .map(|e| cedar::entity(e).unwrap())
            .collect();
        let full = set
            .check_store(UncheckedStore::new(ents.clone()).unwrap())
            .unwrap();
        let mut k = 0;
        for keep_some in [false, true] {
            let es: Vec<cedarx::Entity> = ents
                .iter()
                .filter(|e| {
                    !acts.contains(&e.uid) || {
                        k += 1;
                        keep_some && k % 2 == 0
                    }
                })
                .cloned()
                .collect();
            let store = set
                .check_store(UncheckedStore::new(es).unwrap())
                .unwrap_or_else(|e| panic!("{}: {e}", f.name));
            assert_eq!(
                store.store().canonical(),
                full.store().canonical(),
                "{}",
                f.name
            );
            let dstore = dset.check_store(store.clone().into_store()).unwrap();
            stores += 1;
            let mut vm = Vm::new();
            for r in &f.requests {
                let want = authorizer
                    .is_authorized(r, &f.policies, &f.entities)
                    .decision()
                    == cedar_policy::Decision::Allow;
                let p = PackedRequest::new(&cedar::request(r).unwrap()).unwrap();
                let got = set.is_authorized_packed(&mut vm, &store, &p).unwrap();
                assert_eq!(got.decision == Decision::Allow, want, "{}", f.name);
                assert_eq!(
                    Ok(got),
                    set.is_authorized_packed(&mut vm, &full, &p),
                    "{}",
                    f.name
                );
                let d = dset.decide_packed(&mut vm, &dstore, &p).unwrap();
                assert_eq!(d == Decision::Allow, want, "{}", f.name);
                cases += 1;
            }
        }
    }
    println!("{stores} stores without action entities, {cases} requests");
    assert!(cases > 0);
}

/// One `Arc<CompiledSchema>`, loaded once, is shared by many threads: each
/// loads policy sets of both kinds for it (`PolicySet::from_bytes`, which keeps
/// an `Arc::clone`, not a copy of the tables), builds a store and a session,
/// and authorizes. The sets, stores and the schema are `Send + Sync`.
#[test]
fn shared_compiled_schema_across_threads() {
    use cedarx::{
        Decision, EntityUid as Uid, MultiPolicySet, PolicySet as Checked, Session, Store, kind,
    };
    use std::collections::BTreeMap;
    use std::sync::Arc;
    fn send_sync<T: Send + Sync>() {}
    send_sync::<CompiledSchema>();
    send_sync::<Arc<CompiledSchema>>();
    send_sync::<Checked<kind::FullProgram>>();
    send_sync::<Checked<kind::DecisionProgram>>();
    send_sync::<Store>();
    send_sync::<MultiPolicySet<'static>>();
    fn send<T: Send>() {}
    send::<Session<'static, kind::FullProgram>>();

    let (schema, _) = Schema::from_cedarschema_str(
        "entity User; entity Doc;
         action view appliesTo { principal: User, resource: Doc };
         action edit appliesTo { principal: User, resource: Doc };",
    )
    .unwrap();
    let policies = PolicySet::from_str(
        r#"permit(principal, action == Action::"view", resource);
           permit(principal, action == Action::"edit", resource) when { principal == User::"alice" };"#,
    )
    .unwrap();
    let art = compile_bytes::<kind::FullProgram>(&schema, &policies).unwrap();
    let dart = compile_bytes::<kind::DecisionProgram>(&schema, &policies).unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let shared = CompiledSchema::from_bytes(&cesc).unwrap().into_shared();
    let entities = r#"[{"uid":{"type":"User","id":"alice"},"attrs":{},"parents":[]},
                       {"uid":{"type":"User","id":"bob"},"attrs":{},"parents":[]},
                       {"uid":{"type":"Doc","id":"d"},"attrs":{},"parents":[]}]"#;
    let req = |p: &str, a: &str| cedarx::Request {
        principal: Uid::parse_type("User", p),
        action: Uid::parse_type("Action", a),
        resource: Uid::parse_type("Doc", "d"),
        context: BTreeMap::new(),
    };
    // alice may view and edit, bob may only view
    let cases = [
        ("alice", "view", true),
        ("alice", "edit", true),
        ("bob", "view", true),
        ("bob", "edit", false),
    ];
    std::thread::scope(|s| {
        for t in 0..8 {
            let (shared, art, dart, entities, req) = (&shared, &art, &dart, entities, &req);
            s.spawn(move || {
                for _ in 0..20 {
                    let set: Checked = Checked::from_bytes(shared, art).unwrap();
                    let dset: Checked<kind::DecisionProgram> = Checked::from_bytes_with(
                        shared,
                        dart,
                        &cedarx::LoadOptions { optimize: true },
                    )
                    .unwrap();
                    assert!(Arc::ptr_eq(set.compiled_schema(), shared));
                    assert!(Arc::ptr_eq(dset.compiled_schema(), shared));
                    let store = Store::from_json(shared, entities).unwrap();
                    let mut session = Session::new(&set, &store);
                    let mut dsession = Session::new(&dset, &store);
                    for (p, a, allow) in cases {
                        let want = if allow {
                            Decision::Allow
                        } else {
                            Decision::Deny
                        };
                        assert_eq!(
                            session.is_authorized(&req(p, a)).unwrap().decision,
                            want,
                            "thread {t} {p} {a}"
                        );
                        assert_eq!(
                            dsession.decide(&req(p, a)).unwrap(),
                            want,
                            "thread {t} {p} {a}"
                        );
                    }
                }
            });
        }
    });
    // the schema is held by the main thread only again
    assert_eq!(Arc::strong_count(&shared), 1);
}

/// `Store::from_cedar` builds the store that `Store::from_json` loads from the same entities.
#[test]
fn store_from_cedar_equals_from_json() {
    use cedarx::Store;
    let (schema, _) = Schema::from_cedarschema_str(
        "entity User { name: String }; entity Doc;
         action view appliesTo { principal: User, resource: Doc };",
    )
    .unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let compiled = CompiledSchema::from_bytes(&cesc).unwrap();
    let json = r#"[{"uid":{"type":"User","id":"alice"},"attrs":{"name":"Alice"},"parents":[]},
                   {"uid":{"type":"Doc","id":"d"},"attrs":{},"parents":[]}]"#;
    let entities = Entities::from_json_str(json, Some(&schema)).unwrap();
    let from_cedar = Store::from_cedar(&compiled, &entities).unwrap();
    let from_json = Store::from_json(&compiled, json).unwrap();
    assert_eq!(
        from_cedar.store().canonical(),
        from_json.store().canonical()
    );
    assert_eq!(from_cedar.len(), from_json.len());

    let bad = Entities::from_json_str(
        r#"[{"uid":{"type":"User","id":"alice"},"attrs":{"name":"Alice"},"parents":[]},
            {"uid":{"type":"Doc","id":"d"},"attrs":{},"parents":[{"type":"User","id":"alice"}]}]"#,
        None,
    )
    .unwrap();
    assert!(matches!(
        Store::from_cedar(&compiled, &bad).unwrap_err(),
        cedarx::SchemaError::Entity(_)
    ));
}

/// `Response::determining_ids` and `erroring_ids` name the policies of the set, and
/// `PolicySet::get` is `None` out of range.
#[test]
fn response_ids_and_get() {
    use cedarx::{Decision, EntityUid as Uid, PolicySet as Checked, Session, Store};
    use std::collections::BTreeMap;
    let (schema, _) = Schema::from_cedarschema_str(
        "entity User; entity Doc;
         action view appliesTo { principal: User, resource: Doc };",
    )
    .unwrap();
    let policies = PolicySet::from_str(
        r#"permit(principal, action, resource);
           permit(principal, action, resource) when { principal == User::"alice" };
           permit(principal, action, resource) when { false };"#,
    )
    .unwrap();
    let art = compile_bytes::<cedarx::kind::FullProgram>(&schema, &policies).unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let shared = CompiledSchema::from_bytes(&cesc).unwrap().into_shared();
    let set: Checked = Checked::from_bytes(&shared, &art).unwrap();
    let store = Store::from_json(
        &shared,
        r#"[{"uid":{"type":"User","id":"alice"},"attrs":{},"parents":[]},
            {"uid":{"type":"Doc","id":"d"},"attrs":{},"parents":[]}]"#,
    )
    .unwrap();
    let req = cedarx::Request {
        principal: Uid::parse_type("User", "alice"),
        action: Uid::parse_type("Action", "view"),
        resource: Uid::parse_type("Doc", "d"),
        context: BTreeMap::new(),
    };
    let r = Session::new(&set, &store).is_authorized(&req).unwrap();
    assert_eq!(r.decision, Decision::Allow);
    let ids: Vec<&str> = r.determining_ids(&set).collect();
    assert_eq!(ids, ["policy0", "policy1"]);
    assert_eq!(r.erroring_ids(&set).count(), 0);
    assert_eq!(set.get(0).unwrap().id, "policy0");
    assert!(set.get(set.len() as u32).is_none());
}
