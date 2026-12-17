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

//! The decision program: restriction of items, profiles, conjuncts, the savings estimate
//! and the sort by cost; the classes of actions, the hoisted items and `codeOf`
//!, on hand-built items and environments.

use cedarc_kernel::decision_path::*;
use cedarc_kernel::ir::Code;
use cedarc_kernel::tree::Item;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn policy(effect: Effect) -> Policy {
    Policy {
        id: s("p"),
        effect,
        principal_scope: Scope::Any,
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: Scope::Any,
        condition: Vec::new(),
    }
}

fn b(ty: BoolType) -> Ann {
    Ann::Typed(std::rc::Rc::new(Slim {
        ty: CedarType::Bool(ty),
        safe: true,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    }))
}

fn tt() -> Ann {
    b(BoolType::TT)
}

fn ff() -> Ann {
    b(BoolType::FF)
}

fn any() -> Ann {
    b(BoolType::AnyBool)
}

fn var(a: Vec<Ann>) -> MTypedExpr {
    MTypedExpr::Var(Var::Context, a)
}

fn and(x: MTypedExpr, y: MTypedExpr, a: Vec<Ann>) -> MTypedExpr {
    MTypedExpr::And(Box::new(x), Box::new(y), a)
}

fn item(pos: usize, effect: Effect, typing: MTypedExpr) -> Item {
    Item {
        pos,
        policy: Rc::new(policy(effect)),
        typing: Rc::new(typing),
    }
}

#[test]
fn restrict_items() {
    let it = item(0, Effect::Permit, var(vec![ff(), tt()]));
    assert!(restrict_item(&vec![true, false], &it).is_none());
    let r = restrict_item(&vec![false, true], &it).unwrap();
    assert_eq!(r.pos, 0);
    match &*r.typing {
        MTypedExpr::Var(_, a) => assert_eq!(a.len(), 1),
        _ => panic!(),
    }
    assert!(refine_item(&vec![true, true], &Vec::new(), &it).is_some());
}

#[test]
fn profiles() {
    let m = and(
        var(vec![tt()]),
        MTypedExpr::Lit(Prim::Bool(false), vec![Ann::Dead]),
        vec![any()],
    );
    assert_eq!(
        profile(&m),
        vec![
            (false, false, false),
            (false, true, false),
            (true, true, true)
        ]
    );
    let it = item(4, Effect::Permit, m);
    let k = class_key(&vec![it]);
    assert_eq!(k.len(), 1);
    assert_eq!(k[0].0, 4);
    assert!(k[0].1);
    assert_eq!(k[0].2.len(), 3);
}

/// `p && (a && (r && (c1 && c2)))`, with `p` and `r` decided `true`.
fn policy_typing() -> MTypedExpr {
    let c = and(var(vec![any()]), var(vec![tt()]), vec![any()]);
    let rc = and(var(vec![tt()]), c, vec![any()]);
    let arc = and(var(vec![any()]), rc, vec![any()]);
    and(var(vec![tt()]), arc, vec![any()])
}

#[test]
fn conjuncts_and_savings() {
    assert_eq!(conjuncts_m(&policy_typing()).len(), 5);
    assert_eq!(conjuncts_m(&var(vec![tt()])).len(), 0);
    assert_eq!(mflat(&var(vec![])).len(), 1);
    let o = item(0, Effect::Permit, policy_typing());
    assert_eq!(kept_conj(&o), vec![false, true, false, true, false]);
    assert_eq!(
        saved(
            &vec![true, true, false, true],
            &vec![false, false, false, true]
        ),
        2
    );
    assert_eq!(saved(&vec![true], &vec![false, false]), 1);
    let none: Option<Item> = None;
    assert_eq!(saving(&none, &none).ok(), Some(0));
    assert_eq!(saving(&Some(o.clone_for_test()), &none).ok(), Some(3));
    // The group's item keeps nothing: it saves the two conjuncts `o` keeps.
    let s = item(
        0,
        Effect::Permit,
        and(
            var(vec![tt()]),
            and(
                var(vec![tt()]),
                and(var(vec![tt()]), var(vec![tt()]), vec![tt()]),
                vec![tt()],
            ),
            vec![tt()],
        ),
    );
    assert_eq!(saving(&Some(o.clone_for_test()), &Some(s)).ok(), Some(6));
}

trait CloneForTest {
    fn clone_for_test(&self) -> Self;
}

impl CloneForTest for Item {
    fn clone_for_test(&self) -> Item {
        cedarc_kernel::tree::clone_item(self)
    }
}

#[test]
fn exec_order_and_pays() {
    let l = vec![
        item(0, Effect::Permit, var(vec![any()])),
        item(1, Effect::Forbid, var(vec![any()])),
        item(2, Effect::Permit, var(vec![any()])),
    ];
    let g: Vec<Option<Item>> = vec![None, Some(l[1].clone_for_test()), None];
    let z = exec_order(&l, &g);
    let order: Vec<usize> = z.iter().map(|x| x.0.as_ref().unwrap().pos).collect();
    assert_eq!(order, vec![1, 0, 2]);
    // Running savings 0, 3, 6 against a test of cost 3: the first point (the forbid,
    // which saves nothing) fails.
    assert_eq!(covers(3, &z, 0).ok(), Some(false));
    assert_eq!(covers(0, &z, 0).ok(), Some(true));
    let name = Name {
        id: Rc::new(s("User")),
        path: Rc::new(Vec::new()),
    };
    let grp = vec![((name, Vec::new()), g)];
    // One group: the test costs 0 (`testCost 0 1`).
    assert_eq!(pays(&l, &grp).ok(), Some(true));
}

#[test]
fn sort_by_block_cost() {
    let l = vec![
        item(0, Effect::Permit, var(vec![any()])),
        item(1, Effect::Permit, var(vec![tt()])),
        item(2, Effect::Permit, var(vec![any()])),
        item(3, Effect::Permit, var(vec![tt()])),
    ];
    assert!(block_cost(&l[1]).ok() < block_cost(&l[0]).ok());
    let order: Vec<usize> = sort_by_cost(&l)
        .ok()
        .unwrap()
        .iter()
        .map(|it| it.pos)
        .collect();
    assert_eq!(order, vec![1, 3, 0, 2]);
}

fn name(x: &str) -> Name {
    Name {
        id: Rc::new(s(x)),
        path: Rc::new(Vec::new()),
    }
}

fn uid(ty: &str, eid: &str) -> Uid {
    Uid {
        ty: name(ty),
        eid: Rc::new(s(eid)),
    }
}

fn env(a: &str) -> Env {
    Env {
        ets: Rc::new(Vec::new()),
        acts: Rc::new(Vec::new()),
        reqty: Rc::new(RequestType {
            principal: name("User"),
            action: uid("Action", a),
            resource: name("Doc"),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn scoped(effect: Effect, a: Option<&str>) -> Policy {
    let mut p = policy(effect);
    if let Some(a) = a {
        p.action_scope = ActionScope::ActionScope(Scope::Eq(uid("Action", a)));
    }
    p
}

fn eid(u: &Uid) -> String {
    String::from_utf8(u.eid.to_vec()).unwrap()
}

fn show(c: &Code) -> String {
    match c {
        Code::Expr(_) => "e".into(),
        Code::Cond(_, _) => "cond".into(),
        Code::UidIn(_, u, t, e) => {
            let us: Vec<String> = u.iter().map(eid).collect();
            format!("uidIn [{}] ({}) ({})", us.join(","), show(t), show(e))
        }
        Code::Seq(a, b) => format!("seq ({}) ({})", show(a), show(b)),
        Code::Halt => "halt".into(),
        Code::Skip => "skip".into(),
        _ => "other".into(),
    }
}

/// Actions `a`, `b`: a forbid on every action, a permit on each, typed `false` in the other
/// action's environment.
fn two_actions() -> (Vec<Env>, Vec<(Policy, MTypedExpr)>) {
    let envs = vec![env("a"), env("b")];
    let pm = vec![
        (scoped(Effect::Forbid, None), var(vec![any(), any()])),
        (scoped(Effect::Permit, Some("a")), var(vec![any(), ff()])),
        (scoped(Effect::Permit, Some("b")), var(vec![ff(), any()])),
    ];
    (envs, pm)
}

fn all_items(pm: Vec<(Policy, MTypedExpr)>) -> Vec<Item> {
    cedarc_kernel::tree::index(0, pm).ok().unwrap()
}

#[test]
fn classes_of_actions() {
    let (envs, pm) = two_actions();
    let all = all_items(pm);
    let pa = per_action(&envs, &all);
    let shown: Vec<(String, Vec<usize>)> = pa
        .iter()
        .map(|(a, l)| (eid(a), l.iter().map(|it| it.pos).collect()))
        .collect();
    assert_eq!(
        shown,
        vec![("a".into(), vec![0, 1]), ("b".into(), vec![0, 2])]
    );
    let cs = class_list(&envs, &all);
    let shown: Vec<Vec<String>> = cs
        .iter()
        .map(|g| g.iter().map(|x| eid(&x.0)).collect())
        .collect();
    assert_eq!(shown, vec![vec!["a"], vec!["b"]]);
    // A class of two actions is restricted to the environments of both: each permit is typed
    // other than `false` in one of them and is kept.
    let both = vec![
        (uid("Action", "a"), Vec::new()),
        (uid("Action", "b"), Vec::new()),
    ];
    let its: Vec<usize> = class_items(&envs, &all, &both)
        .iter()
        .map(|it| it.pos)
        .collect();
    assert_eq!(its, vec![0, 1, 2]);
    let only_a = vec![
        (uid("Action", "a"), Vec::new()),
        (uid("Action", "c"), Vec::new()),
    ];
    let its: Vec<usize> = class_items(&envs, &all, &only_a)
        .iter()
        .map(|it| it.pos)
        .collect();
    assert_eq!(its, vec![0, 1]);
    // A class of one action reuses its items.
    assert_eq!(
        class_items(&envs, &all, &vec![(uid("Action", "a"), Vec::new())]).len(),
        0
    );
    // The forbid is in every leaf with the same code key; the permits are typed `false`
    // somewhere.
    assert_eq!(shared_positions(&envs, &all, &cs).ok(), Some(vec![0]));
    assert_eq!(
        shared_positions(&envs, &all, &vec![cs[0].clone_for_test()]).ok(),
        Some(Vec::new())
    );
}

impl CloneForTest for Vec<(Uid, Vec<Item>)> {
    fn clone_for_test(&self) -> Self {
        clone_action_class(self)
    }
}

#[test]
fn hoisting() {
    assert!(hoistable(&item(0, Effect::Forbid, var(vec![any(), any()]))));
    assert!(!hoistable(&item(0, Effect::Permit, var(vec![any()]))));
    assert!(!hoistable(&item(0, Effect::Forbid, var(vec![tt()]))));
    assert!(!hoistable(&item(0, Effect::Forbid, var(vec![any(), ff()]))));
    let leaves = vec![vec![
        item(3, Effect::Permit, var(vec![any()])),
        item(7, Effect::Forbid, var(vec![any()])),
    ]];
    assert!(hoistable_last(
        &leaves,
        &item(5, Effect::Permit, var(vec![any()]))
    ));
    assert!(!hoistable_last(
        &leaves,
        &item(2, Effect::Permit, var(vec![any()]))
    ));
    assert!(!hoistable_last(
        &leaves,
        &item(5, Effect::Forbid, var(vec![any()]))
    ));
}

/// One action, one safe permit: one class (no dispatch), no forbid, the permit's block, `deny`.
#[test]
fn code_one_class() {
    let envs = vec![env("a")];
    let pm = vec![(scoped(Effect::Permit, None), var(vec![any()]))];
    let c = code_of(&envs, pm).ok().unwrap();
    assert_eq!(
        show(&c),
        "seq (skip) (seq (seq (seq (e) (cond)) (skip)) (halt))"
    );
}

/// `two_actions`: the forbid is hoisted before the dispatch, each class falls through to the
/// shared permits (none) and `deny`.
#[test]
fn code_factored() {
    let (envs, pm) = two_actions();
    let c = code_of(&envs, pm).ok().unwrap();
    assert_eq!(
        show(&c),
        "seq (seq (seq (e) (cond)) (skip)) (seq (uidIn [a] (seq (skip) (seq (seq (e) (cond)) (skip))) \
         (seq (skip) (seq (seq (e) (cond)) (skip)))) (seq (skip) (halt)))"
    );
}
