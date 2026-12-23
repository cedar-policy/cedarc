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

//! The protobuf request entry points of `Session` (`is_authorized_protobuf`,
//! `is_authorized_protobuf_into`, `decide_protobuf`), `MultiSession` and
//! `UncheckedSession`: on the encoding of a `cedar_policy::Request` they answer what the
//! methods that take a `Request` answer on the same request, with the same error when the
//! compiled schema refuses it; on malformed bytes they return `AuthzError::Protobuf`.

use cedarx_integration::{compile_bytes, compile_schema_bytes};
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{Context, EntityUid, PolicySet as CedarPolicySet, Request, Schema};
use cedarx::{
    AuthzError, CompiledSchema, Entity, MultiPolicySet, MultiSession, PolicySet, Response, Session,
    Store, UncheckedSession, UncheckedStore, Value, cedar, kind,
};
use serde_json::json;

const SCHEMA: &str = r#"
entity User { level: Long };
entity Doc { owner: User };
action read appliesTo {
  principal: User,
  resource: Doc,
  context: { n: Long, s?: Set<Long>, r?: { x: String }, ip?: ipaddr, d?: decimal },
};
"#;

const POLICIES: &str = r#"
@id("p0") permit(principal, action, resource) when { context.n > 3 };
@id("p1") forbid(principal, action, resource)
  when { context has s && context.s.contains(2) };
@id("p2") permit(principal, action, resource) when { context has r && context.r.x == "y" };
@id("p3") permit(principal, action, resource)
  when { context has ip && context.ip.isInRange(ip("10.0.0.0/8")) };
@id("p4") permit(principal, action, resource)
  when { context has d && context.d.lessThan(decimal("1.5")) };
@id("p5") permit(principal, action, resource) when { resource.owner == principal };
"#;

fn uid(s: &str) -> EntityUid {
    EntityUid::from_str(s).unwrap()
}

fn request(principal: &str, resource: &str, ctx: serde_json::Value) -> Request {
    Request::new(
        uid(principal),
        uid(r#"Action::"read""#),
        uid(resource),
        Context::from_json_value(ctx, None).unwrap(),
        None,
    )
    .unwrap()
}

fn requests() -> Vec<Request> {
    let u = r#"User::"u1""#;
    let d = r#"Doc::"d1""#;
    vec![
        request(u, d, json!({"n": 1})),
        request(u, d, json!({"n": 7})),
        request(u, d, json!({"n": 1, "s": [1, 2, 3]})),
        request(u, d, json!({"n": 1, "r": {"x": "y"}})),
        request(
            u,
            d,
            json!({"n": 1, "ip": {"__extn": {"fn": "ip", "arg": "10.1.2.3"}}}),
        ),
        request(
            u,
            d,
            json!({"n": 1, "d": {"__extn": {"fn": "decimal", "arg": "1.25"}}}),
        ),
        request(u, r#"Doc::"d2""#, json!({"n": 0})),
        request(r#"User::"é""#, d, json!({"n": 5, "s": [], "r": {"x": ""}})),
        // The schema refuses these: a context of the wrong type, a missing attribute, an
        // attribute that is not declared, an undeclared type, a UID of the wrong type.
        request(u, d, json!({"n": "one"})),
        request(u, d, json!({})),
        request(u, d, json!({"n": 1, "zz": 1})),
        request(r#"Zz::"q""#, d, json!({"n": 1})),
        request(d, u, json!({"n": 1})),
    ]
}

struct Env {
    full: PolicySet<kind::FullProgram>,
    dec: PolicySet<kind::DecisionProgram>,
    store: Store,
    /// The entities of `store` with the schema's action, for the unchecked runs.
    ustore: UncheckedStore,
}

fn env() -> Env {
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let ps = CedarPolicySet::from_str(POLICIES).unwrap();
    let cs = CompiledSchema::from_bytes(&compile_schema_bytes(&schema).unwrap())
        .unwrap()
        .into_shared();
    let full = PolicySet::from_bytes(
        &cs,
        &compile_bytes::<kind::FullProgram>(&schema, &ps).unwrap(),
    )
    .unwrap();
    let dec = PolicySet::from_bytes(
        &cs,
        &compile_bytes::<kind::DecisionProgram>(&schema, &ps).unwrap(),
    )
    .unwrap();
    let ents = vec![
        Entity::new(cedarx::EntityUid::parse_type("User", "u1")).attr("level", Value::Long(1)),
        Entity::new(cedarx::EntityUid::parse_type("User", "é")).attr("level", Value::Long(2)),
        Entity::new(cedarx::EntityUid::parse_type("Doc", "d1")).attr(
            "owner",
            Value::EntityUid(cedarx::EntityUid::parse_type("User", "u1")),
        ),
        Entity::new(cedarx::EntityUid::parse_type("Doc", "d2")).attr(
            "owner",
            Value::EntityUid(cedarx::EntityUid::parse_type("User", "é")),
        ),
    ];
    let store = Store::new(&cs, ents.clone()).unwrap();
    let mut all = ents;
    all.push(Entity::new(cedarx::EntityUid::parse_type("Action", "read")));
    let ustore = UncheckedStore::new(all).unwrap();
    Env {
        full,
        dec,
        store,
        ustore,
    }
}

#[test]
fn protobuf_requests_match_requests() {
    let e = env();
    let mut s = Session::new(&e.full, &e.store);
    let mut d = Session::new(&e.dec, &e.store);
    let mut out = Response::default();
    let mut refused = 0;
    for req in requests() {
        let bytes = req.encode().unwrap();
        let q = cedar::request(&req).unwrap();
        let want = s.is_authorized(&q);
        assert_eq!(s.is_authorized_protobuf(&bytes), want);
        match &want {
            Ok(r) => {
                s.is_authorized_protobuf_into(&bytes, &mut out).unwrap();
                assert_eq!(&out, r);
            }
            Err(AuthzError::Invalid(_)) => {
                refused += 1;
                assert_eq!(
                    s.is_authorized_protobuf_into(&bytes, &mut out),
                    Err(want.clone().unwrap_err())
                );
            }
            Err(x) => panic!("{x}"),
        }
        assert_eq!(d.decide_protobuf(&bytes), d.decide(&q));
    }
    assert!(refused >= 4, "the schema refused only {refused} requests");
}

#[test]
fn protobuf_requests_in_multi_and_unchecked_sessions() {
    let e = env();
    let multi = MultiPolicySet::new(&[&e.full]).unwrap();
    let mut m = MultiSession::new(&multi, &e.store);
    let mut u = UncheckedSession::new(e.full.inner(), &e.ustore);
    for req in requests() {
        let bytes = req.encode().unwrap();
        let q = cedar::request(&req).unwrap();
        assert_eq!(m.is_authorized_protobuf(&bytes), m.is_authorized(&q));
        assert_eq!(u.is_authorized_protobuf(&bytes), u.is_authorized(&q));
    }
}

#[test]
fn malformed_protobuf_requests_are_errors() {
    let e = env();
    let mut s = Session::new(&e.full, &e.store);
    let good = requests()[3].encode().unwrap();
    let want = s.is_authorized_protobuf(&good).unwrap();
    // The empty message has no principal; a cut inside a field is truncated.
    assert!(matches!(
        s.is_authorized_protobuf(&[]),
        Err(AuthzError::Protobuf { .. })
    ));
    for n in 0..good.len() {
        // A prefix may end between fields (a request without a context); it must not panic.
        let _ = s.is_authorized_protobuf(&good[..n]);
    }
    assert!(matches!(
        s.is_authorized_protobuf(&good[..3]),
        Err(AuthzError::Protobuf { .. })
    ));
    for bad in [&[0xffu8; 16][..], &[0x0a, 0x7f][..], &[0x08, 0x01][..]] {
        assert!(matches!(
            s.is_authorized_protobuf(bad),
            Err(AuthzError::Protobuf { .. })
        ));
    }
    // A failed call leaves the session usable, with the answer it gave before.
    assert_eq!(s.is_authorized_protobuf(&good).unwrap(), want);
    assert!(
        !s.is_authorized_protobuf(&[])
            .unwrap_err()
            .to_string()
            .is_empty()
    );
}
