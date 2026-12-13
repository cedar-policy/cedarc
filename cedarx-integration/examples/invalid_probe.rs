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

//! Probe: what the compiled programs do on requests and entities that do not
//! conform to the schema they were compiled for.
//!
//!     cargo run --release --example invalid_probe [OUT_DIR]
//!
//! Each probe policy is compiled alone, so that a VM failure on one policy
//! does not hide the others. For each policy and each input case it prints
//! the outcome of the policy under cedar-policy's authorizer (no schema), and
//! under cedarx: `is_authorized` (the full program) and `decide` (the decision
//! program). Outcomes: `T` satisfied, `F` not satisfied, `E:<error>` an
//! erroring policy, `VM:<failure>` a VM failure (no response). It also writes,
//! under OUT_DIR (default `/tmp/invalid-probe`), one directory per policy with
//! `full.cepa`, `decision.cepa` and `requests/NN-case.pb`, for `cedarx-spec`.

use cedarx_integration::{compile_bytes, compile_schema, fixture};

use std::path::PathBuf;
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{Authorizer, Context, Entities, EntityUid, PolicySet, Request, Schema};
use cedarx::{Decision, PackedRequest, Vm, cedar, kind};
use serde_json::{Value as J, json};

const SCHEMA: &str = r#"
entity Group;
entity User { level: Long, name: String };
entity Admin;
entity Doc;
action readers;
action view in [readers] appliesTo {
  principal: [User], resource: [Doc],
  context: { n: Long, s: String, b: Bool, ip: ipaddr, dec: decimal, tags: Set<String> }
};
action edit appliesTo { principal: [Admin], resource: [Doc] };
"#;

const POLICIES: &[(&str, &str)] = &[
    (
        "lt",
        r#"permit(principal, action == Action::"view", resource) when { context.n < 5 };"#,
    ),
    (
        "bool",
        r#"permit(principal, action == Action::"view", resource) when { context.b };"#,
    ),
    (
        "like",
        r#"permit(principal, action == Action::"view", resource) when { context.s like "a*" };"#,
    ),
    (
        "dec",
        r#"permit(principal, action == Action::"view", resource) when { context.dec.lessThan(decimal("1.0")) };"#,
    ),
    (
        "ip",
        r#"permit(principal, action == Action::"view", resource) when { context.ip.isLoopback() };"#,
    ),
    (
        "contains",
        r#"permit(principal, action == Action::"view", resource) when { context.tags.contains("a") };"#,
    ),
    (
        "attr_gt",
        r#"permit(principal, action == Action::"view", resource) when { principal.level > 3 };"#,
    ),
    (
        "has_req",
        r#"permit(principal, action == Action::"view", resource) when { context has n };"#,
    ),
    (
        "has_undecl",
        r#"permit(principal, action == Action::"view", resource) when { principal has secret || context.n == 42 };"#,
    ),
    (
        "in_group",
        r#"permit(principal, action == Action::"view", resource) when { principal in Group::"g" || context.n == 42 };"#,
    ),
    (
        "is_user",
        r#"permit(principal is User, action == Action::"view", resource);"#,
    ),
    (
        "in_act",
        r#"permit(principal, action in Action::"readers", resource);"#,
    ),
    (
        "forbid_lt",
        r#"forbid(principal, action == Action::"view", resource) when { context.n < 5 };"#,
    ),
];

fn base_ctx() -> J {
    json!({
        "n": 1, "s": "abc", "b": true,
        "ip": {"__extn": {"fn": "ip", "arg": "127.0.0.1"}},
        "dec": {"__extn": {"fn": "decimal", "arg": "0.5"}},
        "tags": ["a"]
    })
}

fn base_entities() -> Vec<J> {
    vec![
        json!({"uid": {"type": "User", "id": "u"}, "attrs": {"level": 5, "name": "ann"}, "parents": []}),
        json!({"uid": {"type": "Doc", "id": "d"}, "attrs": {}, "parents": []}),
        json!({"uid": {"type": "Action", "id": "view"}, "attrs": {}, "parents": [{"type": "Action", "id": "readers"}]}),
        json!({"uid": {"type": "Action", "id": "readers"}, "attrs": {}, "parents": []}),
        json!({"uid": {"type": "Action", "id": "edit"}, "attrs": {}, "parents": []}),
    ]
}

struct Case {
    name: &'static str,
    principal: &'static str,
    action: &'static str,
    resource: &'static str,
    context: J,
    entities: Vec<J>,
}

fn cases() -> Vec<Case> {
    let c = |name, principal, action, ctx: J, ents: Vec<J>| Case {
        name,
        principal,
        action,
        resource: r#"Doc::"d""#,
        context: ctx,
        entities: ents,
    };
    let ctx_with = |k: &str, v: J| {
        let mut x = base_ctx();
        x[k] = v;
        x
    };
    let ctx_without = |k: &str| {
        let mut x = base_ctx();
        x.as_object_mut().unwrap().remove(k);
        x
    };
    let with_user = |u: J| {
        let mut e = base_entities();
        e.push(u);
        e
    };
    let u = r#"User::"u""#;
    let v = r#"Action::"view""#;
    vec![
        c("valid", u, v, base_ctx(), base_entities()),
        c(
            "ctx_n_string",
            u,
            v,
            ctx_with("n", json!("x")),
            base_entities(),
        ),
        c(
            "ctx_n_decimal",
            u,
            v,
            ctx_with("n", json!({"__extn": {"fn": "decimal", "arg": "0.0003"}})),
            base_entities(),
        ),
        c(
            "ctx_n_datetime",
            u,
            v,
            ctx_with(
                "n",
                json!({"__extn": {"fn": "datetime", "arg": "1970-01-01"}}),
            ),
            base_entities(),
        ),
        c("ctx_b_long", u, v, ctx_with("b", json!(1)), base_entities()),
        c("ctx_s_long", u, v, ctx_with("s", json!(7)), base_entities()),
        c(
            "ctx_dec_long",
            u,
            v,
            ctx_with("dec", json!(5)),
            base_entities(),
        ),
        c(
            "ctx_ip_string",
            u,
            v,
            ctx_with("ip", json!("127.0.0.1")),
            base_entities(),
        ),
        c(
            "ctx_tags_string",
            u,
            v,
            ctx_with("tags", json!("a")),
            base_entities(),
        ),
        c(
            "ctx_tags_long_set",
            u,
            v,
            ctx_with("tags", json!([1, 2])),
            base_entities(),
        ),
        c("ctx_missing_n", u, v, ctx_without("n"), base_entities()),
        c(
            "ctx_extra_attr",
            u,
            v,
            ctx_with("extra", json!(1)),
            base_entities(),
        ),
        c(
            "attr_level_string",
            r#"User::"u2""#,
            v,
            base_ctx(),
            with_user(
                json!({"uid": {"type": "User", "id": "u2"}, "attrs": {"level": "high", "name": "bo"}, "parents": []}),
            ),
        ),
        c(
            "attr_level_missing",
            r#"User::"u3""#,
            v,
            base_ctx(),
            with_user(
                json!({"uid": {"type": "User", "id": "u3"}, "attrs": {"name": "cy"}, "parents": []}),
            ),
        ),
        c(
            "attr_undeclared",
            r#"User::"u4""#,
            v,
            base_ctx(),
            with_user(
                json!({"uid": {"type": "User", "id": "u4"}, "attrs": {"level": 5, "name": "di", "secret": true}, "parents": []}),
            ),
        ),
        c(
            "parent_undeclared",
            r#"User::"u5""#,
            v,
            base_ctx(),
            with_user(
                json!({"uid": {"type": "User", "id": "u5"}, "attrs": {"level": 5, "name": "ed"}, "parents": [{"type": "Group", "id": "g"}]}),
            ),
        ),
        c(
            "principal_admin",
            r#"Admin::"a""#,
            v,
            base_ctx(),
            base_entities(),
        ),
        c(
            "principal_unknown_type",
            r#"Robot::"r""#,
            v,
            base_ctx(),
            base_entities(),
        ),
        c(
            "principal_absent",
            r#"User::"nobody""#,
            v,
            base_ctx(),
            base_entities(),
        ),
        c(
            "action_unknown",
            u,
            r#"Action::"delete""#,
            base_ctx(),
            base_entities(),
        ),
        c(
            "action_edit_by_user",
            u,
            r#"Action::"edit""#,
            base_ctx(),
            base_entities(),
        ),
        c(
            "action_entities_absent",
            u,
            v,
            base_ctx(),
            base_entities().into_iter().take(2).collect(),
        ),
        c("action_parent_absent", u, v, base_ctx(), {
            let mut e = base_entities();
            e[2] = json!({"uid": {"type": "Action", "id": "view"}, "attrs": {}, "parents": []});
            e
        }),
    ]
}

/// Why the case is not valid for the schema, as cedar-policy says ("-" if it is).
fn invalid_reason(schema: &Schema, k: &Case) -> String {
    let ents = J::Array(k.entities.clone());
    if let Err(e) = Entities::from_json_value(ents, Some(schema)) {
        return format!("entities: {}", short(&e.to_string()));
    }
    let a = EntityUid::from_str(k.action).unwrap();
    let ctx = match Context::from_json_value(k.context.clone(), Some((schema, &a))) {
        Ok(c) => c,
        Err(e) => return format!("context: {}", short(&e.to_string())),
    };
    match Request::new(
        EntityUid::from_str(k.principal).unwrap(),
        a,
        EntityUid::from_str(k.resource).unwrap(),
        ctx,
        Some(schema),
    ) {
        Ok(_) => "-".into(),
        Err(e) => format!("request: {}", short(&e.to_string())),
    }
}

fn short(s: &str) -> String {
    let s = s.replace('\n', " ");
    if s.len() > 70 {
        format!("{}…", &s[..70])
    } else {
        s
    }
}

fn main() {
    let out: PathBuf = std::env::args()
        .nth(1)
        .unwrap_or("/tmp/invalid-probe".into())
        .into();
    let _ = std::fs::remove_dir_all(&out);
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let ks = cases();

    // The compiled schema (`cedarc --schema`), on the same inputs built with no
    // schema.
    let compiled_schema = compile_schema(&schema).unwrap();
    println!("{:<24} {:<44} not valid because", "case", "compiled schema");
    for k in &ks {
        let ents = Entities::from_json_value(J::Array(k.entities.clone()), None).unwrap();
        let ctx = Context::from_json_value(k.context.clone(), None).unwrap();
        let req = Request::new(
            EntityUid::from_str(k.principal).unwrap(),
            EntityUid::from_str(k.action).unwrap(),
            EntityUid::from_str(k.resource).unwrap(),
            ctx,
            None,
        )
        .unwrap();
        let es: Vec<cedarx::Entity> = ents.iter().map(|e| cedar::entity(e).unwrap()).collect();
        // As `PolicySet::check_store`: add the missing actions, then check.
        let verdict = match compiled_schema
            .check_request(&cedar::request(&req).unwrap())
            .and_then(|()| {
                let store = cedarx::UncheckedStore::new(es).map_err(cedarx::SchemaError::Pack)?;
                compiled_schema.check_store(&compiled_schema.add_actions(store)?)
            }) {
            Ok(()) => "accepts".to_string(),
            Err(e) => short(&e.to_string()),
        };
        println!(
            "{:<24} {:<44} {}",
            k.name,
            verdict,
            invalid_reason(&schema, k)
        );
    }
    println!();
    println!("cell: cedar-policy | cedarx full | cedarx decision; * marks a disagreement");

    let mut disagree = 0;
    for (id, src) in POLICIES {
        let ps = PolicySet::from_str(&format!("@id(\"{id}\")\n{src}")).unwrap();
        let compiled = compile_bytes::<kind::FullProgram>(&schema, &ps)
            .and_then(|b| Ok((b, compile_bytes::<kind::DecisionProgram>(&schema, &ps)?)));
        let (bytes, dbytes) = match compiled {
            Ok(b) => b,
            Err(e) => {
                println!("{id}: cedarc: {e}");
                continue;
            }
        };
        let set = cedarx::UncheckedPolicySet::<kind::FullProgram>::from_bytes(&bytes).unwrap();
        let dset =
            cedarx::UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dbytes).unwrap();
        let dir = out.join(id);
        std::fs::create_dir_all(dir.join("requests")).unwrap();
        std::fs::write(dir.join("full.cepa"), &bytes).unwrap();
        std::fs::write(dir.join("decision.cepa"), &dbytes).unwrap();
        let pols = ps.encode().unwrap();
        println!("\n== {id}: {src}");
        for (i, k) in ks.iter().enumerate() {
            let ents = Entities::from_json_value(J::Array(k.entities.clone()), None).unwrap();
            let ctx = Context::from_json_value(k.context.clone(), None).unwrap();
            let req = Request::new(
                EntityUid::from_str(k.principal).unwrap(),
                EntityUid::from_str(k.action).unwrap(),
                EntityUid::from_str(k.resource).unwrap(),
                ctx,
                None,
            )
            .unwrap();
            let m = fixture::authorization_request(
                &req.encode().unwrap(),
                &pols,
                &ents.encode().unwrap(),
            );
            std::fs::write(
                dir.join("requests").join(format!("{:02}-{}.pb", i, k.name)),
                &m,
            )
            .unwrap();

            // cedar-policy, no schema
            let r = Authorizer::new().is_authorized(&req, &ps, &ents);
            let spec_dec = r.decision() == cedar_policy::Decision::Allow;
            let spec = if let Some(e) = r.diagnostics().errors().next() {
                format!("E:{}", short_err(&e.to_string()))
            } else if r.diagnostics().reason().next().is_some() {
                "T".into()
            } else {
                "F".into()
            };

            // cedarx
            let store = cedar::store(&ents).unwrap();
            let preq = PackedRequest::new(&cedar::request(&req).unwrap()).unwrap();
            let mut vm = Vm::new();
            let (full, full_dec) = match set.is_authorized(&mut vm, &store, &preq) {
                Ok(resp) => {
                    let s = if let Some((_, e)) = resp.erroring.first() {
                        format!("E:{e:?}")
                    } else if !resp.determining.is_empty() {
                        "T".into()
                    } else {
                        "F".into()
                    };
                    (s, Some(resp.decision == Decision::Allow))
                }
                Err(e) => (format!("VM:{e}"), None),
            };
            let dec = match dset.decide(&mut vm, &store, &preq) {
                Ok(d) => (d == Decision::Allow).to_string(),
                Err(e) => format!("VM:{e}"),
            };
            let agree = norm(&spec) == norm(&full)
                && full_dec == Some(spec_dec)
                && dec == spec_dec.to_string();
            if !agree {
                disagree += 1;
            }
            println!(
                "{} {:<24} {:<26} | {:<20} | {:<12} (spec decision {})",
                if agree { " " } else { "*" },
                k.name,
                spec,
                full,
                dec,
                if spec_dec { "allow" } else { "deny" }
            );
        }
    }
    println!(
        "\n{disagree} disagreements; artifacts and requests in {}",
        out.display()
    );
}

/// The kind of a cedar-policy evaluation error, in the VM's names.
fn short_err(s: &str) -> String {
    let s = s.to_lowercase();
    for (k, v) in [
        ("type error", "TypeError"),
        ("does not have the attribute", "AttrDoesNotExist"),
        ("does not have the required attribute", "AttrDoesNotExist"),
        ("does not exist", "EntityDoesNotExist"),
        ("overflow", "ArithBoundsError"),
        ("extension", "ExtensionError"),
    ] {
        if s.contains(k) {
            return v.into();
        }
    }
    short(&s)
}

fn norm(s: &str) -> String {
    s.to_lowercase().replace('_', "")
}
