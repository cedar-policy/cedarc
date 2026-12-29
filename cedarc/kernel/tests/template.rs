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

//! `tinput_of_lists`, `tinput_linked` and the slot typing of `template.rs`, on the
//! schema of `typing.rs`: entity type `User`, actions `edit` (no context attributes) and
//! `view` (context `n: Long`), both on `User`; environments `edit` (0) and `view` (1).

use cedarc_kernel::authorizer::*;
use cedarc_kernel::bytecode::*;
use cedarc_kernel::err::*;
use cedarc_kernel::full_path::Mode;
use cedarc_kernel::template::*;
use cedarc_kernel::tinput::*;
use cedarc_kernel::types::*;
use cedarc_kernel::validate::*;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn name(id: &str) -> Name {
    Name {
        id: Rc::new(s(id)),
        path: Rc::new(Vec::new()),
    }
}

fn uid(ty: &str, eid: &str) -> Uid {
    Uid {
        ty: name(ty),
        eid: Rc::new(s(eid)),
    }
}

fn b(x: Expr) -> std::rc::Rc<Expr> {
    std::rc::Rc::new(x)
}

fn act(eid: &str, context: Vec<Field>) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: vec![name("User")],
            applies_to_resource: vec![name("User")],
            ancestors: Vec::new(),
            context,
        },
    }
}

fn schema() -> Schema {
    let user = StdEntry {
        ancestors: Vec::new(),
        attrs: Vec::new(),
        tags: None,
    };
    Schema {
        ets: vec![EtsEntry {
            ty: name("User"),
            entry: Entry::Standard(user),
        }],
        acts: vec![
            act("edit", Vec::new()),
            act(
                "view",
                vec![Field {
                    attr: s("n"),
                    required: true,
                    ty: CedarType::Int,
                }],
            ),
        ],
    }
}

/// `permit (principal == ?principal, action, resource) when { cond }`.
fn template(cond: Expr) -> Template {
    Template {
        effect: Effect::Permit,
        principal_scope: ScopeTemplate::Eq(UidOrSlot::Slot(s("?principal"))),
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: ScopeTemplate::Any,
        condition: vec![Condition {
            kind: ConditionKind::When,
            body: cond,
        }],
    }
}

fn static_t() -> Template {
    Template {
        effect: Effect::Forbid,
        principal_scope: ScopeTemplate::Any,
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: ScopeTemplate::Any,
        condition: Vec::new(),
    }
}

fn link(id: &str, tid: &str, env: Vec<(Vec<u8>, Uid)>) -> TemplateLinkedPolicy {
    TemplateLinkedPolicy {
        id: s(id),
        template_id: s(tid),
        slot_env: env,
    }
}

fn n_lt_1() -> Expr {
    let n = Expr::GetAttr(b(Expr::Var(RequestVar::Context)), s("n"));
    Expr::BinaryApp(BinaryOp::Less, b(n), b(Expr::Lit(Prim::Int(1))))
}

fn link_err(r: Result<Vec<Policy>, LinkErr>) -> String {
    match r {
        Ok(ps) => format!("ok {}", ps.len()),
        Err(LinkErr::TemplateNotFound(id)) => {
            format!("no template {}", String::from_utf8_lossy(&id))
        }
        Err(LinkErr::MissingSlot(id)) => format!("no slot {}", String::from_utf8_lossy(&id)),
    }
}

#[test]
fn of_lists_splits_and_links() {
    let ts = vec![
        (s("t1"), static_t()),
        (s("t2"), template(Expr::Lit(Prim::Bool(true)))),
    ];
    let alice = vec![(s("?principal"), uid("User", "alice"))];
    let ls = vec![link("l1", "t2", alice), link("t1", "t1", Vec::new())];
    let inp = match tinput_of_lists(&ts, &ls) {
        Ok(inp) => inp,
        Err(_) => panic!("ofLists failed"),
    };
    assert_eq!(inp.statics.len(), 1);
    assert_eq!(*inp.statics[0].id, s("t1"));
    assert_eq!(inp.templates.len(), 1);
    assert_eq!(inp.templates[0].0, s("t2"));
    assert_eq!(inp.links.len(), 1);
    assert_eq!(*inp.links[0].id, s("l1"));
    let ps = match tinput_linked(&inp) {
        Ok(ps) => ps,
        Err(_) => panic!("linked failed"),
    };
    assert_eq!(*ps[0].id, s("l1"));
    match &ps[0].principal_scope {
        Scope::Eq(u) => assert_eq!(*u.eid, s("alice")),
        _ => panic!("principal scope"),
    }
}

#[test]
fn link_errors() {
    let ts = vec![(s("t2"), template(Expr::Lit(Prim::Bool(true))))];
    let unbound = TInput {
        statics: Vec::new(),
        templates: ts,
        links: vec![link("l1", "t2", Vec::new())],
    };
    assert_eq!(link_err(tinput_linked(&unbound)), "no slot ?principal");
    let ts = vec![(s("t2"), template(Expr::Lit(Prim::Bool(true))))];
    let missing = TInput {
        statics: Vec::new(),
        templates: ts,
        links: vec![link("l1", "t3", Vec::new())],
    };
    assert_eq!(link_err(tinput_linked(&missing)), "no template t3");
}

#[test]
fn slot_typing() {
    let sc = schema();
    let t = template(n_lt_1());
    let fe = fail_envs(&t, &sc);
    assert_eq!(fe.len(), 1);
    assert_eq!(*fe[0].reqty.action.eid, s("edit"));
    let edit = vec![(s("?principal"), uid("Action", "edit"))];
    let alice = vec![(s("?principal"), uid("User", "alice"))];
    let other = vec![(s("?principal"), uid("Other", "x"))];
    assert!(slots_valid(&t, &edit, &sc));
    assert!(slots_valid(&t, &alice, &sc));
    assert!(!slots_valid(&t, &other, &sc));
    assert!(!slots_valid(&t, &Vec::new(), &sc));
    let envs = environments(&sc);
    assert!(slot_ff(&envs[0], &t, &edit));
    assert!(!slot_ff(&envs[0], &t, &alice));
    match trueified(&Vec::new(), &t).principal_scope {
        Scope::Any => {}
        _ => panic!("trueified principal scope"),
    }
}

/// `permit (principal == ?p, action, resource in ?r)`, with the slot names given.
fn two_slots(p: &str, r: &str) -> Template {
    Template {
        effect: Effect::Permit,
        principal_scope: ScopeTemplate::Eq(UidOrSlot::Slot(s(p))),
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: ScopeTemplate::Mem(UidOrSlot::Slot(s(r))),
        condition: Vec::new(),
    }
}

#[test]
fn link_validity_and_types() {
    let sc = schema();
    let t = template(n_lt_1());
    let edit = vec![(s("?principal"), uid("Action", "edit"))];
    let view = vec![(s("?principal"), uid("Action", "view"))];
    let alice = vec![(s("?principal"), uid("User", "alice"))];
    let info = template_info_live(&t, &sc).0;
    assert!(info.entities_ok);
    assert_eq!(info.fail_envs.len(), 1);
    assert!(link_valid_with(&info, &t, &edit, &sc));
    assert!(link_valid_with(&info, &t, &view, &sc));
    assert!(!link_valid_with(&info, &t, &alice, &sc));
    assert_eq!(fresh_eid(&sc), s("xxxxx"));
    let cs = slot_candidates(&sc);
    assert_eq!(cs.len(), 3);
    assert_eq!(*cs[0].ty.id, s("User"));
    assert_eq!(*cs[0].eid, s("xxxxx"));
    assert_eq!(*cs[2].eid, s("view"));
    let tc = type_candidates(&sc);
    assert_eq!(tc.len(), 2);
    assert_eq!(*tc[1].eid, s("edit"));
    assert!(has_valid_link_with(&info, &t, &sc));
    assert!(has_valid_link_with(
        &template_info_live(&static_t(), &sc).0,
        &static_t(),
        &sc
    ));
    let tys = link_types_with(&info, &t, &sc);
    assert_eq!(tys.len(), 1);
    assert_eq!(tys[0].len(), 1);
    assert_eq!(*tys[0][0].id, s("Action"));
    match slot_types(&t, &Vec::new()) {
        None => {}
        Some(_) => panic!("slot types of an unbound slot"),
    }
}

#[test]
fn fresh_eid_counts_chars() {
    let mut sc = schema();
    sc.ets.push(EtsEntry {
        ty: name("Color"),
        entry: Entry::Enum(vec![s("ééééé"), s("red")]),
    });
    assert_eq!(fresh_eid(&sc), s("xxxxxx"));
    let cs = slot_candidates(&sc);
    assert_eq!(cs.len(), 5);
    assert_eq!(*cs[1].eid, s("ééééé"));
    assert_eq!(*cs[2].eid, s("red"));
}

#[test]
fn candidate_envs_order() {
    let cs = vec![uid("User", "a"), uid("User", "b")];
    assert_eq!(candidate_envs(&static_t(), &cs).len(), 1);
    assert_eq!(candidate_envs(&static_t(), &cs)[0].len(), 0);
    assert_eq!(
        candidate_envs(&template(Expr::Lit(Prim::Bool(true))), &cs).len(),
        2
    );
    let envs = candidate_envs(&two_slots("?principal", "?resource"), &cs);
    assert_eq!(envs.len(), 4);
    assert_eq!(envs[1][0].0, s("?principal"));
    assert_eq!(*envs[1][0].1.eid, s("a"));
    assert_eq!(*envs[1][1].1.eid, s("b"));
    let swapped = candidate_envs(&two_slots("?resource", "?principal"), &cs);
    assert_eq!(swapped[1][0].0, s("?principal"));
    assert_eq!(*swapped[1][0].1.eid, s("b"));
    let same = candidate_envs(&two_slots("?s", "?s"), &cs);
    assert_eq!(same[1].len(), 1);
    assert_eq!(*same[1][0].1.eid, s("a"));
    assert_eq!(slot_ids(&two_slots("?principal", "?resource")).len(), 2);
}

fn set_t_err(r: Result<PCompiledPolicySet, SetTErr>) -> String {
    match r {
        Ok(cps) => format!(
            "ok {} {} {}",
            cps.policies.len(),
            cps.templates.len(),
            cps.links.len()
        ),
        Err(SetTErr::Typing(_)) => "typing".to_string(),
        Err(SetTErr::Compile(_)) => "compile".to_string(),
        Err(SetTErr::NoSlot(i)) => format!("no slot {i}"),
        Err(SetTErr::TooManyCandidates(i, n)) => format!("too many candidates {i} {n}"),
        Err(SetTErr::NoValidLink(i)) => format!("no valid link {i}"),
        Err(SetTErr::Link(LinkErr::TemplateNotFound(id))) => {
            format!("link: no template {}", String::from_utf8_lossy(&id))
        }
        Err(SetTErr::Link(LinkErr::MissingSlot(id))) => {
            format!("link: no slot {}", String::from_utf8_lossy(&id))
        }
        Err(SetTErr::LinkNotValid(j)) => format!("link {j} not valid"),
        Err(SetTErr::TemplateNotFound(_)) => "template not found".to_string(),
        Err(SetTErr::MissingSlot(j, _)) => format!("missing slot {j}"),
        Err(SetTErr::TemplateTyping(_)) => "template typing".to_string(),
        Err(SetTErr::Wire(_)) => "wire".to_string(),
        Err(SetTErr::InputTooLarge) => "input too large".to_string(),
        Err(SetTErr::TooManyEnvironments) => "too many environments".to_string(),
        Err(SetTErr::SectionOrder) => "section order".to_string(),
        Err(SetTErr::SectionLinkTypes) => "section link types".to_string(),
    }
}

fn compile_set_t(
    inp: &TInput,
    sc: &Schema,
    kind: Kind,
    mode: &Mode,
) -> Result<PCompiledPolicySet, SetTErr> {
    compile_set_t_i(inp, sc, kind, mode).map(|r| r.0)
}

fn md() -> Metadata {
    Metadata {
        hash: vec![7; 32],
        schema_id: vec![0; 32],
        payload: Vec::new(),
        sections: Vec::new(),
    }
}

#[test]
fn compiled_set_with_templates() {
    let sc = schema();
    let f1 = trueified(&s("f1"), &static_t());
    let t1 = template(n_lt_1());
    assert!(has_slot(&t1));
    assert!(!has_slot(&static_t()));
    match slot_test_of(&t1.principal_scope) {
        SlotTest::Eq => {}
        _ => panic!("slot test"),
    }
    let live = envs_live(&t1, &sc);
    assert_eq!(live.len(), 1);
    assert_eq!(*live[0].reqty.action.eid, s("view"));
    let edit = vec![(s("?principal"), uid("Action", "edit"))];
    let inp = TInput {
        statics: vec![f1],
        templates: vec![(s("t1"), t1)],
        links: vec![link("l1", "t1", edit)],
    };
    let full = match compile_set_t(&inp, &sc, Kind::Full, &Mode::Dispatch) {
        Ok(cps) => cps,
        Err(_) => panic!("compileSetT full"),
    };
    assert_eq!(full.policies.len(), 2);
    assert_eq!(full.policies[1].0, s("l1"));
    match full.policies[1].1 {
        Effect::Permit => {}
        Effect::Forbid => panic!("link effect"),
    }
    assert_eq!(full.templates.len(), 1);
    assert_eq!(full.templates[0].prog.nres, 1);
    assert_eq!(full.links.len(), 1);
    assert_eq!(full.links[0].tpl, 0);
    assert_eq!(*full.links[0].uids[0].eid, s("edit"));
    assert!(full.forbids.is_none());
    let dec = match compile_set_t(&inp, &sc, Kind::Decision, &Mode::Dispatch) {
        Ok(cps) => cps,
        Err(_) => panic!("compileSetT decision"),
    };
    assert_eq!(dec.prog.nres, 1);
    assert!(dec.forbids.is_some());
    for kind in [Kind::Full, Kind::Decision] {
        let k2 = copy_kind(&kind);
        let k3 = copy_kind(&kind);
        let (cps, md2, di) = match compile_policy_set_encoded_h_1(&inp, &sc, kind, md()) {
            Ok(r) => r,
            Err(_) => panic!("compile_policy_set_encoded_h_1"),
        };
        assert_eq!(md2.sections.len(), 1);
        assert_eq!(md2.sections[0].0, 2);
        let mut head = vec![1, 0, 0, 0, 10, 0, 0, 0];
        head.extend(s("?principal"));
        assert!(md2.sections[0].1.starts_with(&head));
        let infos = match compile_set_t_i(&inp, &sc, k2, &Mode::Dispatch) {
            Ok(r) => r.1,
            Err(_) => panic!("compile_set_t_i"),
        };
        assert!(
            matches!(link_types_section_with(&inp, &infos, &sc), Ok(lt) if lt.len() == 1 && lt[0].1 == md2.sections[0].1)
        );
        assert!(matches!(cedarc_kernel::wire::links_digest_input(&cps), Ok(x) if x == di));
        let a = match compile_policy_set_encoded_h_2(cps, &md2, &vec![1; 32]) {
            Ok(b) => b,
            Err(_) => panic!("compile_policy_set_encoded_h_2"),
        };
        let (cps2, md3, _) = match compile_policy_set_encoded_h_1(&inp, &sc, k3, md()) {
            Ok(r) => r,
            Err(_) => panic!("compile_policy_set_encoded_h_1"),
        };
        assert_eq!(md2.sections, md3.sections);
        let c = match compile_policy_set_encoded_h_2(cps2, &md3, &vec![2; 32]) {
            Ok(b) => b,
            Err(_) => panic!("compile_policy_set_encoded_h_2"),
        };
        assert_ne!(a, c);
    }
    let statics = TInput {
        statics: inp.statics,
        templates: Vec::new(),
        links: Vec::new(),
    };
    let a = match compile_policy_set_encoded(&statics.statics, &sc, Kind::Full, &md()) {
        Ok(b) => b,
        Err(_) => panic!("compilePolicySetEncoded"),
    };
    let (cps, md2, di) = match compile_policy_set_encoded_h_1(&statics, &sc, Kind::Full, md()) {
        Ok(r) => r,
        Err(_) => panic!("compile_policy_set_encoded_h_1 without templates"),
    };
    assert!(md2.sections.is_empty() && di.is_empty());
    assert!(matches!(compile_policy_set_encoded_h_2(cps, &md2, &Vec::new()), Ok(x) if x == a));
}

#[test]
fn metadata_sections() {
    let sc = schema();
    let edit = vec![(s("?principal"), uid("Action", "edit"))];
    let inp = TInput {
        statics: Vec::new(),
        templates: vec![(s("t1"), template(n_lt_1()))],
        links: vec![link("l1", "t1", edit)],
    };
    let with = |ids: &[u32]| Metadata {
        sections: ids.iter().map(|i| (*i, vec![9])).collect(),
        ..md()
    };
    let h1 = |m: Metadata| {
        set_t_err(compile_policy_set_encoded_h_1(&inp, &sc, Kind::Full, m).map(|r| r.0))
    };
    assert_eq!(h1(with(&[3, 1])), "section order");
    assert_eq!(h1(with(&[0])), "section order");
    assert_eq!(h1(with(&[1, 1])), "section order");
    assert_eq!(h1(with(&[2])), "section link types");
    assert_eq!(h1(with(&[1, 2, 5])), "section link types");
    let (_, md2, _) = match compile_policy_set_encoded_h_1(&inp, &sc, Kind::Full, with(&[1, 5])) {
        Ok(r) => r,
        Err(_) => panic!("compile_policy_set_encoded_h_1 with sections 1 and 5"),
    };
    let ids: Vec<u32> = md2.sections.iter().map(|x| x.0).collect();
    assert_eq!(ids, vec![1, 2, 5]);
    let statics = TInput {
        statics: vec![trueified(&s("p0"), &static_t())],
        templates: Vec::new(),
        links: Vec::new(),
    };
    let (_, md3, _) = match compile_policy_set_encoded_h_1(&statics, &sc, Kind::Full, with(&[1, 5]))
    {
        Ok(r) => r,
        Err(_) => panic!("compile_policy_set_encoded_h_1 without templates, sections 1 and 5"),
    };
    assert_eq!(md3.sections, with(&[1, 5]).sections);
}

#[test]
fn too_many_environments() {
    // One action over 1025 principal types and 1025 resource types: 1050625 request
    // environments, above the limit of 1048576.
    let ps: Vec<Name> = (0..1025).map(|i| name(&format!("P{i}"))).collect();
    let rs: Vec<Name> = (0..1025).map(|i| name(&format!("R{i}"))).collect();
    let sc = Schema {
        ets: Vec::new(),
        acts: vec![ActsEntry {
            uid: uid("Action", "view"),
            entry: ActEntry {
                applies_to_principal: ps,
                applies_to_resource: rs,
                ancestors: Vec::new(),
                context: Vec::new(),
            },
        }],
    };
    let inp = TInput {
        statics: Vec::new(),
        templates: Vec::new(),
        links: Vec::new(),
    };
    let r = compile_policy_set_encoded_h_1(&inp, &sc, Kind::Full, md()).map(|r| r.0);
    assert_eq!(set_t_err(r), "too many environments");
}

#[test]
fn compiled_set_errors() {
    let sc = schema();
    let alice = vec![(s("?principal"), uid("User", "alice"))];
    let edit = vec![(s("?principal"), uid("Action", "edit"))];
    let one = |t: Template, ls: Vec<TemplateLinkedPolicy>| TInput {
        statics: Vec::new(),
        templates: vec![(s("t1"), t)],
        links: ls,
    };
    let no_slot = one(static_t(), Vec::new());
    assert_eq!(
        set_t_err(compile_set_t(&no_slot, &sc, Kind::Full, &Mode::Dispatch)),
        "no slot 0"
    );
    let invalid = one(
        template(n_lt_1()),
        vec![link("l1", "t1", edit), link("l2", "t1", alice)],
    );
    assert_eq!(
        set_t_err(compile_set_t(&invalid, &sc, Kind::Full, &Mode::Dispatch)),
        "link 1 not valid"
    );
    let missing = one(template(n_lt_1()), vec![link("l1", "t2", Vec::new())]);
    assert_eq!(
        set_t_err(compile_set_t(&missing, &sc, Kind::Full, &Mode::Dispatch)),
        "link: no template t2"
    );
    let unbound = one(template(n_lt_1()), vec![link("l1", "t1", Vec::new())]);
    assert_eq!(
        set_t_err(compile_set_t(
            &unbound,
            &sc,
            Kind::Decision,
            &Mode::Dispatch
        )),
        "link: no slot ?principal"
    );
    let unused = one(template(n_lt_1()), Vec::new());
    assert_eq!(
        set_t_err(compile_set_t(&unused, &sc, Kind::Decision, &Mode::Dispatch)),
        "ok 0 1 0"
    );
}

/// Returns a copy of `k`; `Kind` does not implement `Clone`.
fn copy_kind(k: &Kind) -> Kind {
    match k {
        Kind::Full => Kind::Full,
        Kind::Decision => Kind::Decision,
    }
}
