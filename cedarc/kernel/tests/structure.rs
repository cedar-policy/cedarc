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

//! The blocks of the full and decision programs and the cost model of the full path,
//! on hand-built items and environments.

use cedarc_kernel::compiler::untyped;
use cedarc_kernel::cost::*;
use cedarc_kernel::ir::Code;
use cedarc_kernel::structure::*;
use cedarc_kernel::tree::{Group, Item};
use cedarc_kernel::types::*;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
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

fn env(p: &str, a: &str) -> Env {
    Env {
        ets: Rc::new(Vec::new()),
        acts: Rc::new(Vec::new()),
        reqty: Rc::new(RequestType {
            principal: name(p),
            action: uid("Action", a),
            resource: name("Doc"),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn policy(e: Effect, ps: Scope, act: ActionScope, cond: bool) -> Policy {
    let mut condition = Vec::new();
    if cond {
        condition.push(Condition {
            kind: ConditionKind::When,
            body: Expr::Lit(Prim::Bool(true)),
        });
    }
    Policy {
        id: s("p"),
        effect: e,
        principal_scope: ps,
        action_scope: act,
        resource_scope: Scope::Any,
        condition,
    }
}

fn any_action() -> ActionScope {
    ActionScope::ActionScope(Scope::Any)
}

fn slim(ty: BoolType, safe: bool, reads: Option<Vec<Read>>) -> Ann {
    Ann::Typed(std::rc::Rc::new(Slim {
        ty: CedarType::Bool(ty),
        safe,
        reads,
        guards: Vec::new(),
    }))
}

fn safe_any() -> Ann {
    slim(BoolType::AnyBool, true, Some(Vec::new()))
}

fn tt() -> Ann {
    slim(BoolType::TT, true, Some(Vec::new()))
}

fn ff() -> Ann {
    slim(BoolType::FF, true, Some(Vec::new()))
}

fn leaf(anns: Vec<Ann>) -> MTypedExpr {
    MTypedExpr::Var(RequestVar::Context, anns)
}

fn and(l: MTypedExpr, r: MTypedExpr, anns: Vec<Ann>) -> MTypedExpr {
    MTypedExpr::And(Box::new(l), Box::new(r), anns)
}

/// A typing of the shape of `Policy.toExpr` with one condition: the principal scope `true`,
/// the action scope safe, the resource scope `r`, the condition `c`, the root `root`.
fn typing(r: Vec<Ann>, c: Vec<Ann>, root: Vec<Ann>) -> MTypedExpr {
    and(
        MTypedExpr::Lit(Prim::Bool(true), Vec::new()),
        and(
            leaf(vec![safe_any()]),
            and(leaf(r), leaf(c), Vec::new()),
            Vec::new(),
        ),
        root,
    )
}

fn item(pos: usize, policy: Policy, typing: MTypedExpr) -> Item {
    Item {
        pos,
        policy: Rc::new(policy),
        typing: Rc::new(typing),
    }
}

/// The number of conjuncts of the right spine of `x`.
fn conjuncts(x: &Expr) -> usize {
    match x {
        Expr::And(_, r) => 1 + conjuncts(r),
        _ => 1,
    }
}

/// A rendering of a code, to compare codes in tests; an expression is shown by the number of
/// its conjuncts.
fn show(c: &Code) -> String {
    match c {
        Code::Expr(m) => format!("expr{}", conjuncts(&untyped(m))),
        Code::Guard(m, k) => format!("guard{} ({})", conjuncts(&untyped(m)), show(k)),
        Code::Lit(b) => format!("lit {b}"),
        Code::SetRes(k) => format!("setRes {k}"),
        Code::SetErr(k) => format!("setErr {k}"),
        Code::Seq(a, b) => format!("seq ({}) ({})", show(a), show(b)),
        Code::Cond(a, b) => format!("cond ({}) ({})", show(a), show(b)),
        Code::Handle(a, b) => format!("handle ({}) ({})", show(a), show(b)),
        Code::Halt => "halt".into(),
        Code::Skip => "skip".into(),
        _ => "other".into(),
    }
}

#[test]
fn scope_only_and_handler() {
    let a = uid("Action", "a");
    let p = policy(Effect::Permit, Scope::Any, any_action(), false);
    assert!(scope_only(&p));
    assert!(!needs_handler(false, &p));
    let q = policy(
        Effect::Permit,
        Scope::Any,
        ActionScope::ActionInAny(vec![a]),
        false,
    );
    assert!(!scope_only(&q));
    assert!(needs_handler(false, &q));
    assert!(!needs_handler(true, &q));
    match &drop_action(&q).action_scope {
        ActionScope::ActionScope(Scope::Any) => {}
        _ => panic!("dropAction keeps the action scope"),
    }
    let r = policy(Effect::Permit, Scope::Any, any_action(), true);
    assert!(needs_handler(true, &r));
}

#[test]
fn full_blocks() {
    // Safe typing: no handler.
    let p = policy(Effect::Permit, Scope::Any, any_action(), true);
    let it = item(
        3,
        p,
        typing(vec![safe_any()], vec![safe_any()], vec![safe_any()]),
    );
    assert_eq!(show(&full_block(&it)), "seq (expr4) (setRes 3)");
    // The resource scope raises an error: the principal scope is `true` and dropped, the
    // action scope is safe and a guard, the rest is under the handler.
    let p = policy(Effect::Permit, Scope::Any, any_action(), true);
    let it = item(
        3,
        p,
        typing(vec![Ann::Error], vec![safe_any()], vec![Ann::Error]),
    );
    assert_eq!(
        show(&full_block(&it)),
        "guard1 (handle (seq (expr2) (setRes 3)) (setErr 3))"
    );
    // A policy that is its scope: no handler even if the typing is not safe.
    let p = policy(Effect::Permit, Scope::Any, any_action(), false);
    let m = and(
        leaf(Vec::new()),
        and(
            leaf(Vec::new()),
            and(
                leaf(Vec::new()),
                MTypedExpr::Lit(Prim::Bool(true), Vec::new()),
                Vec::new(),
            ),
            Vec::new(),
        ),
        vec![Ann::Error],
    );
    let it = item(1, p, m);
    assert_eq!(show(&full_block(&it)), "seq (expr4) (setRes 1)");
}

#[test]
fn class_blocks() {
    let envs = vec![env("User", "a"), env("User", "b")];
    // Safe in the environment of `a`, an error in that of `b`.
    let p = policy(
        Effect::Permit,
        Scope::Any,
        ActionScope::ActionScope(Scope::Eq(uid("Action", "a"))),
        true,
    );
    let m = typing(
        vec![safe_any(), safe_any()],
        vec![safe_any(), safe_any()],
        vec![safe_any(), Ann::Error],
    );
    let it = item(0, p, m);
    assert_eq!(
        show(&full_block(&it)),
        "guard1 (guard1 (handle (seq (expr1) (setRes 0)) (setErr 0)))"
    );
    let ct = class_typing(&envs, &vec![uid("Action", "a")], &it.typing);
    match &ct {
        MTypedExpr::And(_, _, anns) => assert_eq!(anns.len(), 1),
        _ => panic!("classTyping keeps the shape"),
    }
    assert_eq!(
        show(&class_block(&envs, &vec![uid("Action", "a")], &it)),
        "seq (expr4) (setRes 0)"
    );
    // The scope does not hold for `b`: the full block.
    let b = uid("Action", "b");
    assert_eq!(
        show(&class_block(&envs, &vec![b], &it)),
        show(&full_block(&it))
    );
}

#[test]
fn decision_blocks() {
    let permit = policy(Effect::Permit, Scope::Any, any_action(), true);
    let forbid = policy(Effect::Forbid, Scope::Any, any_action(), true);
    let it = item(
        0,
        permit,
        typing(vec![tt()], vec![tt()], vec![tt(), Ann::Dead]),
    );
    assert!(stops(&it) && allow_of(&it) && safe_item(&it) && !dropped(&it));
    assert_eq!(
        show(&decision_block(&it)),
        "seq (lit true) (seq (setRes 0) (halt))"
    );
    let it = item(0, forbid, typing(vec![tt()], vec![tt()], vec![tt()]));
    assert!(!allow_of(&it));
    assert_eq!(show(&decision_block(&it)), "halt");
    let p = policy(Effect::Permit, Scope::Any, any_action(), true);
    let it = item(
        0,
        p,
        typing(vec![safe_any()], vec![safe_any()], vec![safe_any()]),
    );
    assert!(!stops(&it));
    assert_eq!(
        show(&decision_block(&it)),
        "seq (expr4) (cond (seq (lit true) (seq (setRes 0) (halt))) (skip))"
    );
    let p = policy(Effect::Forbid, Scope::Any, any_action(), true);
    let it = item(
        0,
        p,
        typing(vec![safe_any()], vec![Ann::Error], vec![Ann::Error]),
    );
    assert_eq!(
        show(&decision_block(&it)),
        "guard1 (guard1 (handle (seq (expr1) (cond (halt) (skip))) (skip)))"
    );
    let p = policy(Effect::Forbid, Scope::Any, any_action(), true);
    let it = item(
        0,
        p,
        typing(
            vec![ff()],
            vec![ff()],
            vec![ff(), slim(BoolType::FF, false, None)],
        ),
    );
    assert!(dropped(&it) && !safe_item(&it));
    assert!(ann_ff(&ff()) && !ann_ff(&Ann::Dead) && !ann_ff(&tt()));
}

fn group(t: &str, envs: Vec<Env>) -> Group {
    ((name(t), envs), Vec::new())
}

#[test]
fn full_path_cost() {
    let envs_u = vec![env("User", "a")];
    let envs_a = vec![env("Admin", "a")];
    let admin = |pos| {
        item(
            pos,
            policy(
                Effect::Permit,
                Scope::Is(name("Admin")),
                any_action(),
                false,
            ),
            leaf(Vec::new()),
        )
    };
    let user = |pos| {
        item(
            pos,
            policy(Effect::Permit, Scope::Is(name("User")), any_action(), false),
            leaf(Vec::new()),
        )
    };
    assert!(scope_ff(&envs_u[0], &admin(0).policy));
    assert!(!scope_ff(&envs_a[0], &admin(0).policy));
    assert!(!live_for(&envs_u, &admin(0)));
    assert!(live_for(&envs_a, &admin(0)));
    assert!(!live_for(&Vec::new(), &admin(0)));
    assert_eq!(block_min(&admin(0)), 2);
    let p = policy(Effect::Permit, Scope::Any, any_action(), true);
    assert_eq!(block_min(&item(0, p, leaf(vec![Ann::Error]))), 5);
    let p = policy(Effect::Permit, Scope::Any, any_action(), true);
    assert_eq!(block_min(&item(0, p, leaf(vec![safe_any()]))), 2);
    // Two groups: each test costs 3; one skipped block of 2 does not pay, two do.
    let gs = vec![
        group("User", vec![env("User", "a")]),
        group("Admin", vec![env("Admin", "a")]),
    ];
    assert_eq!(pays_full(&vec![admin(0), user(1)], &gs).ok(), Some(false));
    assert_eq!(
        pays_full(&vec![admin(0), admin(1), user(2), user(3)], &gs).ok(),
        Some(true)
    );
    assert_eq!(
        pays_full(&vec![admin(0), admin(1), user(2)], &gs).ok(),
        Some(false)
    );
    assert_eq!(pays_full(&vec![admin(0)], &Vec::new()).ok(), Some(true));
}
