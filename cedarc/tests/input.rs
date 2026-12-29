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

//! The two entry points (`from_ast`, `from_pb`) on one schema and policy set give equal
//! kernel values, and the conversion sorts names, ancestors and records as the Lean
//! decoding does.

use std::collections::HashMap;
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{EntityUid, PolicyId, PolicySet, Schema as CSchema, SlotId};
use cedarc::{Input, compile_policy_set_encoded, from_ast, from_pb, metadata};
use cedarc_kernel::bytecode::Kind;
use cedarc_kernel::eq::*;
use cedarc_kernel::err::{Err, LinkErr, SetTErr};
use cedarc_kernel::tinput::{ScopeTemplate, UidOrSlot};
use cedarc_kernel::types::*;
use cedarc_kernel::typing::type_policies;

#[path = "support/tinput_eq.rs"]
mod tinput_eq;
use tinput_eq::tinput_eq;

const SCHEMA: &str = r#"
entity Org;
entity Group in [Org];
entity User in [Group] { name: String, age?: Long, addr: { zip: String, city?: String } };
entity Doc { owner: User, tags: Set<String>, ip: ipaddr, amount: decimal,
             at: datetime, ttl: duration } tags String;
entity Color enum ["red", "blue", "green"];
namespace NS {
  entity B in [A];
  entity A;
  action "read", "write";
  action "all" appliesTo { principal: [B, A], resource: A };
}
action "view", "edit" in ["any"] appliesTo {
  principal: User, resource: Doc, context: { n: Long, flag?: Bool }
};
action "any";
"#;

const POLICIES: &str = r#"
permit(principal == User::"alice", action in [Action::"view", Action::"edit"], resource is Doc)
when { principal.name like "a*b\*" && resource has owner && resource.owner == principal }
unless { context.n > 3 };
forbid(principal in Group::"g", action == Action::"edit", resource is Doc in Org::"o")
when { if resource.hasTag("k") then resource.getTag("k") == "v" else false };
permit(principal is NS::B, action, resource)
when { {b: 1, a: [1, 2], c: principal}.a.contains(1) && decimal("1.5").lessThan(decimal("2.0"))
       && ip("10.0.0.1").isInRange(ip("10.0.0.0/8")) && -(1 + 2 * 3 - 4) < 0
       && !([1].isEmpty()) && [1, 2].containsAll([1]) && [1].containsAny([2])
       && datetime("2024-01-01").offset(duration("1h")) > datetime("2024-01-01")
       && principal has x.y };
permit(principal == ?principal, action, resource in ?resource);
"#;

fn inputs() -> (PolicySet, CSchema) {
    let (s, _) = CSchema::from_cedarschema_str(SCHEMA).expect("schema");
    let mut ps = PolicySet::from_str(POLICIES).expect("policies");
    ps.link(
        PolicyId::new("policy3"),
        PolicyId::new("l0"),
        HashMap::from([
            (
                SlotId::principal(),
                EntityUid::from_str(r#"User::"bob""#).unwrap(),
            ),
            (
                SlotId::resource(),
                EntityUid::from_str(r#"Doc::"d""#).unwrap(),
            ),
        ]),
    )
    .expect("link");
    (ps, s)
}

fn varint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push((n as u8) | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

fn field(out: &mut Vec<u8>, num: u64, b: &[u8]) {
    varint(out, (num << 3) | 2);
    varint(out, b.len() as u64);
    out.extend_from_slice(b);
}

/// The `ValidationRequest` `cedarx::cedar::validation_request` writes.
fn validation_request(ps: &PolicySet, s: &CSchema) -> Vec<u8> {
    let mut out = Vec::new();
    field(&mut out, 1, &s.encode().unwrap());
    field(&mut out, 2, &ps.encode().unwrap());
    out
}

fn names_eq(a: &[Name], b: &[Name]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| name_eq(x, y))
}

fn uids_eq(a: &[Uid], b: &[Uid]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| uid_eq(x, y))
}

fn schema_eq(a: &Schema, b: &Schema) -> bool {
    let ets = a.ets.len() == b.ets.len()
        && a.ets.iter().zip(&b.ets).all(|(x, y)| {
            name_eq(&x.ty, &y.ty)
                && match (&x.entry, &y.entry) {
                    (Entry::Standard(s), Entry::Standard(t)) => {
                        names_eq(&s.ancestors, &t.ancestors)
                            && fields_eq(&s.attrs, &t.attrs)
                            && match (&s.tags, &t.tags) {
                                (Some(u), Some(v)) => cty_eq(u, v),
                                (None, None) => true,
                                _ => false,
                            }
                    }
                    (Entry::Enum(s), Entry::Enum(t)) => path_eq(s, t),
                    _ => false,
                }
        });
    let acts = a.acts.len() == b.acts.len()
        && a.acts.iter().zip(&b.acts).all(|(x, y)| {
            uid_eq(&x.uid, &y.uid)
                && names_eq(&x.entry.applies_to_principal, &y.entry.applies_to_principal)
                && names_eq(&x.entry.applies_to_resource, &y.entry.applies_to_resource)
                && uids_eq(&x.entry.ancestors, &y.entry.ancestors)
                && fields_eq(&x.entry.context, &y.entry.context)
        });
    ets && acts
}

fn s(b: &[u8]) -> &str {
    std::str::from_utf8(b).unwrap()
}

fn show(n: &Name) -> String {
    cedarc::error::name(n)
}

#[test]
fn both_entry_points_agree() {
    let (ps, sc) = inputs();
    let a: Input = from_ast(&ps, &sc).expect("from_ast");
    let b: Input = from_pb(&validation_request(&ps, &sc)).expect("from_pb");
    assert!(schema_eq(&a.schema, &b.schema));
    assert!(tinput_eq(&a.tinput, &b.tinput));
    let ids = |i: &Input| {
        i.tinput
            .statics
            .iter()
            .map(|p| s(&p.id).to_string())
            .collect::<Vec<_>>()
    };
    assert_eq!(ids(&a), ["policy0", "policy1", "policy2"]);
    assert_eq!(ids(&a), ids(&b));
    for i in [&a, &b] {
        let ts: Vec<&str> = i.tinput.templates.iter().map(|t| s(&t.0)).collect();
        let ls: Vec<&str> = i.tinput.links.iter().map(|l| s(&l.id)).collect();
        assert_eq!(ts, ["policy3"]);
        assert_eq!(ls, ["l0"]);
    }
    let ra = type_policies(&a.tinput.statics, &a.schema);
    let rb = type_policies(&b.tinput.statics, &b.schema);
    match (ra, rb) {
        (Ok(x), Ok(y)) => assert_eq!(x.len(), y.len()),
        _ => panic!("type_policies rejected the set"),
    }
}

#[test]
fn template_shapes() {
    let (ps, sc) = inputs();
    let i = from_ast(&ps, &sc).unwrap();
    let (_, t) = &i.tinput.templates[0];
    assert!(
        matches!(&t.principal_scope, ScopeTemplate::Eq(UidOrSlot::Slot(x)) if s(x) == "?principal")
    );
    assert!(
        matches!(&t.resource_scope, ScopeTemplate::Mem(UidOrSlot::Slot(x)) if s(x) == "?resource")
    );
    assert!(t.condition.is_empty());
    let l = &i.tinput.links[0];
    assert_eq!(s(&l.template_id), "policy3");
    let env: Vec<(&str, String)> = l
        .slot_env
        .iter()
        .map(|(k, u)| (s(k), cedarc::error::uid(u)))
        .collect();
    assert_eq!(
        env,
        [
            ("?principal", r#"User::"bob""#.to_string()),
            ("?resource", r#"Doc::"d""#.to_string())
        ]
    );
    // Both entry points give the same compiled policy set, of both kinds.
    let pb = validation_request(&ps, &sc);
    let j = from_pb(&pb).unwrap();
    for full in [true, false] {
        let kind = || if full { Kind::Full } else { Kind::Decision };
        let md = metadata(&pb, &j.schema, Vec::new());
        let x = compile_policy_set_encoded(&i, kind(), &md).expect("compile_policy_set_encoded");
        let y = compile_policy_set_encoded(&j, kind(), &md).expect("compile_policy_set_encoded");
        assert_eq!(x, y);
        assert_eq!(&x[..4], b"CEPA");
    }
}

#[test]
fn template_errors() {
    let (ps, sc) = inputs();
    let i = from_ast(&ps, &sc).unwrap();
    let msg = |e: SetTErr| cedarc::error::set_t(&e, &i.tinput, &i.schema);
    assert_eq!(msg(SetTErr::NoSlot(0)), "template policy3 has no slot");
    assert_eq!(
        msg(SetTErr::NoValidLink(0)),
        "template policy3 has no valid link"
    );
    assert_eq!(
        msg(SetTErr::TooManyCandidates(0, 65536)),
        "template policy3 has two slots and the schema has 65536 slot candidates, above the limit of 65535"
    );
    assert_eq!(
        msg(SetTErr::InputTooLarge),
        "the size of the policies, templates and schema is above the limit of 1073741824"
    );
    assert_eq!(
        msg(SetTErr::TooManyEnvironments),
        "the number of request environments of the schema is above the limit of 1048576"
    );
    assert_eq!(
        msg(SetTErr::SectionOrder),
        "the section ids of the metadata are not increasing from 1"
    );
    assert_eq!(
        msg(SetTErr::SectionLinkTypes),
        "a section of the metadata has the id 2 of the link types section"
    );
    assert_eq!(msg(SetTErr::LinkNotValid(0)), "link l0 is not valid");
    assert_eq!(
        msg(SetTErr::TemplateNotFound(b"t".to_vec())),
        "templateId t not found"
    );
    assert_eq!(
        msg(SetTErr::MissingSlot(0, b"?resource".to_vec())),
        "link l0: missing binding for slot ?resource"
    );
    assert_eq!(
        msg(SetTErr::Link(LinkErr::MissingSlot(b"?principal".to_vec()))),
        "missing binding for slot ?principal"
    );
    // The environment of a template block's typing error is a position in `envsLive`.
    let envs = cedarc_kernel::authorizer::envs_live(&i.tinput.templates[0].1, &i.schema);
    let env = &envs[0];
    assert_eq!(
        msg(SetTErr::TemplateTyping(Err::NotBoolean(0, 0))),
        format!(
            "policy policy3 is not boolean under ({}, {}, {})",
            show(&env.reqty.principal),
            cedarc::error::uid(&env.reqty.action),
            show(&env.reqty.resource)
        )
    );
}

#[test]
fn schema_order() {
    let (ps, sc) = inputs();
    let i = from_ast(&ps, &sc).unwrap();
    // `Name.lt` compares the id before the path.
    let ets: Vec<String> = i.schema.ets.iter().map(|e| show(&e.ty)).collect();
    assert_eq!(
        ets,
        ["NS::A", "NS::B", "Color", "Doc", "Group", "Org", "User"]
    );
    let acts: Vec<String> = i
        .schema
        .acts
        .iter()
        .map(|a| cedarc::error::uid(&a.uid))
        .collect();
    assert_eq!(
        acts,
        [
            r#"Action::"any""#,
            r#"Action::"edit""#,
            r#"Action::"view""#,
            r#"NS::Action::"all""#,
            r#"NS::Action::"read""#,
            r#"NS::Action::"write""#,
        ]
    );
    let user = i.schema.ets.iter().find(|e| show(&e.ty) == "User").unwrap();
    let Entry::Standard(u) = &user.entry else {
        panic!()
    };
    let anc: Vec<String> = u.ancestors.iter().map(show).collect();
    assert_eq!(anc, ["Group", "Org"]);
    let attrs: Vec<(&str, bool)> = u.attrs.iter().map(|f| (s(&f.attr), f.required)).collect();
    assert_eq!(attrs, [("addr", true), ("age", false), ("name", true)]);
    let color = i
        .schema
        .ets
        .iter()
        .find(|e| show(&e.ty) == "Color")
        .unwrap();
    let Entry::Enum(cs) = &color.entry else {
        panic!()
    };
    let cs: Vec<&str> = cs.iter().map(|c| s(c)).collect();
    assert_eq!(cs, ["blue", "green", "red"]);
    let all = &i.schema.acts[3].entry;
    let ps: Vec<String> = all.applies_to_principal.iter().map(show).collect();
    assert_eq!(ps, ["NS::A", "NS::B"]);
    let view = &i.schema.acts[2].entry;
    assert_eq!(view.ancestors.len(), 1);
    assert_eq!(cedarc::error::uid(&view.ancestors[0]), r#"Action::"any""#);
    let ctx: Vec<&str> = view.context.iter().map(|f| s(&f.attr)).collect();
    assert_eq!(ctx, ["flag", "n"]);
}

#[test]
fn policy_shapes() {
    let (ps, sc) = inputs();
    let i = from_ast(&ps, &sc).unwrap();
    let p0 = &i.tinput.statics[0];
    assert!(matches!(p0.principal_scope, Scope::Eq(_)));
    assert!(matches!(&p0.action_scope, ActionScope::ActionInAny(us) if us.len() == 2));
    assert!(matches!(p0.resource_scope, Scope::Is(_)));
    // `when` and `unless` arrive as one non-scope constraint.
    assert_eq!(p0.condition.len(), 1);
    let p1 = &i.tinput.statics[1];
    assert!(matches!(p1.effect, Effect::Forbid));
    assert!(matches!(p1.principal_scope, Scope::Mem(_)));
    assert!(matches!(
        p1.action_scope,
        ActionScope::ActionScope(Scope::Eq(_))
    ));
    assert!(matches!(p1.resource_scope, Scope::IsMem(_, _)));
    let p2 = &i.tinput.statics[2];
    assert!(matches!(
        p2.action_scope,
        ActionScope::ActionScope(Scope::Any)
    ));
}

#[test]
fn errors() {
    let (_, sc) = inputs();
    // `context.n` types in the environments of `view` and `edit`, which come first, and not
    // in the first one of `NS::Action::"all"`, whose context is empty.
    let ps = PolicySet::from_str(r#"permit(principal, action, resource) when { context.n < 1 };"#)
        .unwrap();
    let i = from_ast(&ps, &sc).unwrap();
    let e = type_policies(&i.tinput.statics, &i.schema)
        .err()
        .expect("rejected");
    assert_eq!(
        cedarc::error::type_policies(&e, &i.tinput.statics, &i.schema),
        r#"policy policy0 does not typecheck under (NS::A, NS::Action::"all", NS::A)"#
    );
    let ps = PolicySet::from_str(r#"permit(principal == Foo::"x", action, resource);"#).unwrap();
    let i = from_ast(&ps, &sc).unwrap();
    let e = type_policies(&i.tinput.statics, &i.schema)
        .err()
        .expect("rejected");
    assert_eq!(
        cedarc::error::type_policies(&e, &i.tinput.statics, &i.schema),
        r#"policy policy0 names an undeclared entity type or action: Cedar.Validation.TypeError.unknownEntity { id := "Foo", path := [] }"#
    );
    let mut b = validation_request(&ps, &sc);
    b.truncate(b.len() - 1);
    assert!(from_pb(&b).is_err());
}
