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

//! Randomized differential test: random entity stores and contexts for the
//! `ops` fixture's schema (`benches/ops`), every (principal, action,
//! resource) combination, compared with cedar-policy's authorizer. The values
//! are drawn from small pools that include the edge cases (i64 bounds, the
//! datetime range ends, IPv4/IPv6, empty strings and sets, missing entities).
//! Seeds are fixed, so a failure reproduces; `RANDOM_STORES` sets the number of
//! stores.

use cedarx_integration::{compile_unchecked, fixture};

use fixture::Rng;

use std::collections::BTreeSet;
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{Authorizer, Context, Entities, EntityUid, PolicySet, Request, Schema};
use cedarx::{LoadedRequest, UncheckedStore, Vm, cedar};
use serde_json::{Value as J, json};

fn ext(f: &str, a: &str) -> J {
    json!({"__extn": {"fn": f, "arg": a}})
}

fn ent(ty: &str, id: &str) -> J {
    json!({"__entity": {"type": ty, "id": id}})
}

const AGES: &[i64] = &[
    0,
    1,
    17,
    18,
    21,
    30,
    40,
    65,
    66,
    101,
    -1,
    i64::MAX,
    i64::MIN,
    i64::MAX / 3,
];
const NAMES: &[&str] = &["alice", "ae", "bob", "boss", "", "a*e", "éé", "axe", "z"];
const DECIMALS: &[&str] = &[
    "0.0",
    "1.5",
    "1.5001",
    "1.0",
    "-1.25",
    "-1.2501",
    "100.0",
    "100.0001",
    "922337203685477.5807",
    "-922337203685477.5808",
];
const IPS: &[&str] = &[
    "10.0.0.1",
    "10.255.255.255/8",
    "11.0.0.0",
    "127.0.0.1",
    "127.255.0.0/16",
    "224.0.0.1",
    "239.1.1.1/8",
    "192.168.1.1",
    "192.168.0.0/16",
    "::1",
    "::1/64",
    "ff02::1",
    "fe80::1/10",
    "0.0.0.0/0",
    "::/0",
];
const DATETIMES: &[&str] = &[
    "1970-01-01",
    "1969-12-31T23:59:59.999Z",
    "2024-01-01",
    "2024-01-01T10:45:00Z",
    "2024-01-01T23:59:59.999Z",
    "2023-06-15T12:00:00Z",
    "2024-03-01T13:00:00+0100",
    "9999-12-31T23:59:59.999Z",
    "0000-01-01",
    "2025-01-01T00:00:00Z",
];
const DURATIONS: &[&str] = &[
    "0ms",
    "1ms",
    "-1ms",
    "1h",
    "30d",
    "1d2h3m4s5ms",
    "-30d",
    "9223372036854775807ms",
    "-9223372036854775808ms",
    "61s",
];
const STRS: &[&str] = &["adult", "x", "y", "a", "b", "c", "q", "z", ""];

fn store_json(r: &mut Rng, users: &[String], groups: &[String], docs: &[String]) -> J {
    let mut out = Vec::new();
    for (i, g) in groups.iter().enumerate() {
        // Parents among the later groups only, so there is no cycle.
        let ps: Vec<J> = r
            .subset(&groups[i + 1..])
            .iter()
            .map(|p| ent("App::Group", p))
            .collect();
        out.push(json!({"uid": {"type": "App::Group", "id": g}, "attrs": {}, "parents": ps}));
    }
    let all_users: Vec<String> = users.iter().cloned().chain(["ghost".to_string()]).collect();
    for u in users {
        let mut attrs = serde_json::Map::new();
        attrs.insert("name".into(), json!(r.pick(NAMES)));
        attrs.insert("age".into(), json!(r.pick(AGES)));
        attrs.insert("tags_".into(), json!(r.subset(&["a", "b", "c"])));
        attrs.insert("score".into(), ext("decimal", r.pick(DECIMALS)));
        attrs.insert("ip".into(), ext("ip", r.pick(IPS)));
        attrs.insert("joined".into(), ext("datetime", r.pick(DATETIMES)));
        attrs.insert("ttl".into(), ext("duration", r.pick(DURATIONS)));
        if r.coin() {
            attrs.insert("manager".into(), ent("App::User", &r.pick(&all_users)));
        }
        let mut profile = serde_json::Map::new();
        profile.insert("level".into(), json!(r.pick(&[0i64, 1, 2, 3, 30, -5])));
        if r.coin() {
            profile.insert("nick".into(), json!(r.pick(STRS)));
        }
        profile.insert("flags".into(), json!(r.subset(&[0i64, 1, 2, 3, 30])));
        attrs.insert("profile".into(), J::Object(profile));
        let mut tags = serde_json::Map::new();
        if r.coin() {
            tags.insert("role".into(), json!(r.pick(&["editor", "viewer", ""])));
        }
        if r.coin() {
            tags.insert("x".into(), json!(r.pick(STRS)));
        }
        let ps: Vec<J> = r
            .subset(groups)
            .iter()
            .map(|p| ent("App::Group", p))
            .collect();
        out.push(json!({"uid": {"type": "App::User", "id": u}, "attrs": attrs, "parents": ps, "tags": tags}));
    }
    for d in docs {
        let readers: Vec<J> = r
            .subset(&all_users)
            .iter()
            .map(|u| ent("App::User", u))
            .collect();
        let ps: Vec<J> = r
            .subset(groups)
            .iter()
            .map(|p| ent("App::Group", p))
            .collect();
        out.push(json!({
            "uid": {"type": "App::Doc", "id": d},
            "attrs": {
                "owner": ent("App::User", &r.pick(&all_users)),
                "readers": readers,
                "labels": r.subset(&["adult", "x", "y"]),
                "size": r.pick(&[0i64, 3, 4, 5, 10, 11, 20, i64::MAX]),
                "meta": {"kind": r.pick(&["doc", "secret", "img", ""]), "nested": {"x": r.pick(&[3i64, 4, -3])}},
            },
            "parents": ps,
        }));
    }
    J::Array(out)
}

fn context_json(r: &mut Rng) -> J {
    let mut c = serde_json::Map::new();
    c.insert("now".into(), ext("datetime", r.pick(DATETIMES)));
    c.insert("src".into(), ext("ip", r.pick(IPS)));
    c.insert("req".into(), json!(r.subset(STRS)));
    c.insert("n".into(), json!(r.pick(&[0i64, 1, 2, 3, 30, -1])));
    if r.coin() {
        c.insert("opt".into(), json!(r.pick(&["lazy", "", "z", "abc"])));
    }
    c.insert(
        "rec".into(),
        json!({"a": r.pick(&[1i64, 2]), "b": r.pick(&["q", "z", ""])}),
    );
    J::Object(c)
}

#[test]
fn random_stores() {
    let dir = fixture::repo_root().join("benches/ops");
    let (schema, _) = Schema::from_cedarschema_str(
        &std::fs::read_to_string(dir.join("schema.cedarschema")).unwrap(),
    )
    .unwrap();
    let policies =
        PolicySet::from_str(&std::fs::read_to_string(dir.join("policy.cedar")).unwrap()).unwrap();
    let set = compile_unchecked::<cedarx::kind::FullProgram>(&schema, &policies).unwrap();
    let stores: u64 = std::env::var("RANDOM_STORES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40);
    let authorizer = Authorizer::new();
    let mut vm = Vm::new();
    let (mut total, mut allow, mut errors) = (0usize, 0usize, 0usize);
    let read: EntityUid = r#"App::Action::"read""#.parse().unwrap();
    let write: EntityUid = r#"App::Action::"write""#.parse().unwrap();
    let list: EntityUid = r#"App::Action::"list""#.parse().unwrap();
    for seed in 1..=stores {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let users: Vec<String> = (0..2 + r.below(4)).map(|i| format!("u{i}")).collect();
        let groups: Vec<String> = ["admins", "g1", "g2", "g3"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let docs: Vec<String> = (0..1 + r.below(3)).map(|i| format!("d{i}")).collect();
        let ej = store_json(&mut r, &users, &groups, &docs);
        let entities = Entities::from_json_value(ej, Some(&schema)).expect("entities conform");
        let store = cedar::store(&entities).unwrap();
        // The direct loaders build the same store.
        let mut json = Vec::new();
        entities.write_to_json(&mut json).unwrap();
        let json = String::from_utf8(json).unwrap();
        assert!(
            UncheckedStore::from_json(&json).unwrap() == store,
            "seed {seed}: from_json"
        );
        let pb = entities.encode().unwrap();
        assert!(
            UncheckedStore::from_protobuf(&pb).unwrap() == store,
            "seed {seed}: from_protobuf"
        );
        let uid = |t: &str, id: &str| -> EntityUid { format!("{t}::\"{id}\"").parse().unwrap() };
        let mut principals: Vec<EntityUid> = users
            .iter()
            .chain(["ghost".to_string()].iter())
            .map(|u| uid("App::User", u))
            .collect();
        let user_principals = principals.len();
        principals.extend(groups.iter().map(|g| uid("App::Group", g)));
        let resources: Vec<EntityUid> = docs.iter().map(|d| uid("App::Doc", d)).collect();
        let group_resources: Vec<EntityUid> = groups.iter().map(|g| uid("App::Group", g)).collect();
        let mut reqs = Vec::new();
        for p in &principals[..user_principals] {
            for res in &resources {
                for a in [&read, &write] {
                    let c =
                        Context::from_json_value(context_json(&mut r), Some((&schema, a))).unwrap();
                    reqs.push(
                        Request::new(p.clone(), a.clone(), res.clone(), c, Some(&schema)).unwrap(),
                    );
                }
            }
        }
        for p in &principals {
            for res in resources.iter().chain(group_resources.iter()) {
                reqs.push(
                    Request::new(
                        p.clone(),
                        list.clone(),
                        res.clone(),
                        Context::empty(),
                        Some(&schema),
                    )
                    .unwrap(),
                );
            }
        }
        for req in &reqs {
            let exp = authorizer.is_authorized(req, &policies, &entities);
            let preq = LoadedRequest::new(&cedar::request(req).unwrap()).unwrap();
            let got = set
                .is_authorized(&mut vm, &store, &preq)
                .unwrap_or_else(|e| panic!("seed {seed}: {req}: {e}"));
            let dec = matches!(exp.decision(), cedar_policy::Decision::Allow);
            assert_eq!(
                got.decision == cedarx::Decision::Allow,
                dec,
                "seed {seed}: {req}"
            );
            let ed: BTreeSet<String> = exp.diagnostics().reason().map(|p| p.to_string()).collect();
            let gd: BTreeSet<String> = got
                .determining
                .iter()
                .map(|&i| set.policy(i).id.clone())
                .collect();
            assert_eq!(gd, ed, "seed {seed}: determining, {req}");
            let ee: BTreeSet<String> = exp
                .diagnostics()
                .errors()
                .map(|e| match e {
                    cedar_policy::AuthorizationError::PolicyEvaluationError(e) => {
                        e.policy_id().to_string()
                    }
                })
                .collect();
            let ge: BTreeSet<String> = got
                .erroring
                .iter()
                .map(|&(i, _)| set.policy(i).id.clone())
                .collect();
            assert_eq!(ge, ee, "seed {seed}: erroring, {req}");
            allow += dec as usize;
            errors += ge.len();
        }
        total += reqs.len();
    }
    eprintln!("random: {stores} stores, {total} requests, {allow} allow, {errors} policy errors");
}
