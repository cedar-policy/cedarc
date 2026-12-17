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

//! `policy_to_expr`, `subst` and the kid accessors on two hand-built policies.

use cedarc_kernel::eq::*;
use cedarc_kernel::policy::*;
use cedarc_kernel::subst::*;
use cedarc_kernel::types::*;
use cedarc_kernel::walk::*;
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

fn var(v: Var) -> Expr {
    Expr::Var(v)
}

fn lit_uid(ty: &str, eid: &str) -> Expr {
    Expr::Lit(Prim::Uid(uid(ty, eid)))
}

fn tt() -> Expr {
    Expr::Lit(Prim::Bool(true))
}

fn env(action: Uid) -> Env {
    Env {
        ets: Rc::new(Vec::new()),
        acts: Rc::new(Vec::new()),
        reqty: Rc::new(RequestType {
            principal: name("User"),
            action,
            resource: name("Doc"),
            context: Rc::new(Vec::new()),
        }),
    }
}

/// `permit (principal == User::"a", action in [Action::"r", Action::"w"], resource is Doc)
/// when { principal.x } unless { context has y };`
fn policy1() -> Policy {
    Policy {
        id: s("p1"),
        effect: Effect::Permit,
        principal_scope: Scope::Eq(uid("User", "a")),
        action_scope: ActionScope::ActionInAny(vec![uid("Action", "r"), uid("Action", "w")]),
        resource_scope: Scope::Is(name("Doc")),
        condition: vec![
            Condition {
                kind: ConditionKind::When,
                body: Expr::GetAttr(b(var(Var::Principal)), s("x")),
            },
            Condition {
                kind: ConditionKind::Unless,
                body: Expr::HasAttr(b(var(Var::Context)), s("y")),
            },
        ],
    }
}

/// `forbid (principal, action == Action::"v", resource is Doc in Folder::"f")
/// when { [action, {k: action}] == [] };`
fn policy2() -> Policy {
    Policy {
        id: s("p2"),
        effect: Effect::Forbid,
        principal_scope: Scope::Any,
        action_scope: ActionScope::ActionScope(Scope::Eq(uid("Action", "v"))),
        resource_scope: Scope::IsMem(name("Doc"), uid("Folder", "f")),
        condition: vec![Condition {
            kind: ConditionKind::When,
            body: Expr::BinaryApp(
                BinaryOp::Eq,
                b(Expr::Set(vec![
                    var(Var::Action),
                    Expr::Record(vec![(s("k"), var(Var::Action))]),
                ])),
                b(Expr::Set(Vec::new())),
            ),
        }],
    }
}

#[test]
fn policy1_to_expr() {
    let want = Expr::And(
        b(Expr::BinaryApp(
            BinaryOp::Eq,
            b(var(Var::Principal)),
            b(lit_uid("User", "a")),
        )),
        b(Expr::And(
            b(Expr::BinaryApp(
                BinaryOp::Mem,
                b(var(Var::Action)),
                b(Expr::Set(vec![
                    lit_uid("Action", "r"),
                    lit_uid("Action", "w"),
                ])),
            )),
            b(Expr::And(
                b(Expr::UnaryApp(
                    UnaryOp::Is(name("Doc")),
                    b(var(Var::Resource)),
                )),
                b(Expr::And(
                    b(Expr::GetAttr(b(var(Var::Principal)), s("x"))),
                    b(Expr::UnaryApp(
                        UnaryOp::Not,
                        b(Expr::HasAttr(b(var(Var::Context)), s("y"))),
                    )),
                )),
            )),
        )),
    );
    assert!(expr_eq(&policy_to_expr(&policy1()), &want));
}

fn cond2(a: Expr) -> Expr {
    Expr::BinaryApp(
        BinaryOp::Eq,
        b(Expr::Set(vec![
            a,
            Expr::Record(vec![(s("k"), lit_uid("Action", "v"))]),
        ])),
        b(Expr::Set(Vec::new())),
    )
}

#[test]
fn policy2_to_expr_and_subst() {
    let x = policy_to_expr(&policy2());
    let want = Expr::And(
        b(tt()),
        b(Expr::And(
            b(Expr::BinaryApp(
                BinaryOp::Eq,
                b(var(Var::Action)),
                b(lit_uid("Action", "v")),
            )),
            b(Expr::And(
                b(Expr::And(
                    b(Expr::UnaryApp(
                        UnaryOp::Is(name("Doc")),
                        b(var(Var::Resource)),
                    )),
                    b(Expr::BinaryApp(
                        BinaryOp::Mem,
                        b(var(Var::Resource)),
                        b(lit_uid("Folder", "f")),
                    )),
                )),
                b(Expr::BinaryApp(
                    BinaryOp::Eq,
                    b(Expr::Set(vec![
                        var(Var::Action),
                        Expr::Record(vec![(s("k"), var(Var::Action))]),
                    ])),
                    b(Expr::Set(Vec::new())),
                )),
            )),
        )),
    );
    assert!(expr_eq(&x, &want));

    let y = subst(&env(uid("Action", "v")), &x);
    let want_y = Expr::And(
        b(tt()),
        b(Expr::And(
            b(Expr::BinaryApp(
                BinaryOp::Eq,
                b(lit_uid("Action", "v")),
                b(lit_uid("Action", "v")),
            )),
            b(Expr::And(
                b(Expr::And(
                    b(Expr::UnaryApp(
                        UnaryOp::Is(name("Doc")),
                        b(var(Var::Resource)),
                    )),
                    b(Expr::BinaryApp(
                        BinaryOp::Mem,
                        b(var(Var::Resource)),
                        b(lit_uid("Folder", "f")),
                    )),
                )),
                b(cond2(lit_uid("Action", "v"))),
            )),
        )),
    );
    assert!(expr_eq(&y, &want_y));
    assert!(!expr_eq(&y, &x));
}

#[test]
fn no_conditions() {
    let mut p = policy2();
    p.condition = Vec::new();
    match policy_to_expr(&p) {
        Expr::And(_, r) => match &*r {
            Expr::And(_, r) => match &**r {
                Expr::And(_, c) => assert!(expr_eq(c, &tt())),
                _ => panic!(),
            },
            _ => panic!(),
        },
        _ => panic!(),
    }
}

#[test]
fn kid_accessors() {
    let c = cond2(lit_uid("Action", "v"));
    let set = kid(0, &c);
    let elems = elems_e(&set);
    assert_eq!(elems.len(), 2);
    assert!(expr_eq(&head_e(&elems), &lit_uid("Action", "v")));
    let fields = fields_e(&elems[1]);
    assert_eq!(fields.len(), 1);
    assert!(expr_eq(&head_re(&fields), &lit_uid("Action", "v")));
    assert_eq!(elems_e(&kid(1, &c)).len(), 0);
    assert!(expr_eq(&head_e(&Vec::new()), &Expr::Lit(Prim::Bool(false))));
    assert!(expr_eq(
        &head_re(&Vec::new()),
        &Expr::Lit(Prim::Bool(false))
    ));
    assert_eq!(fields_e(&set).len(), 0);
    let call = Expr::Call(
        ExtFun::Ip,
        vec![Expr::Lit(Prim::Str(Rc::new(s("1.2.3.4"))))],
    );
    assert_eq!(elems_e(&call).len(), 1);
}
