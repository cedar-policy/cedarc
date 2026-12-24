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

//! `type_policies`, `type_in`, `is_ff`, `is_bool` on a schema with an entity type
//! `User` and two actions, `edit` (no context attributes) and `view` (context `n: Long`),
//! both on principals and resources `User`. The environments are `edit` (0) and `view` (1).

use cedarc_kernel::err::*;
use cedarc_kernel::types::*;
use cedarc_kernel::typing::*;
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

fn ctx_n() -> Expr {
    Expr::GetAttr(b(Expr::Var(RequestVar::Context)), s("n"))
}

fn n_lt_1() -> Expr {
    Expr::BinaryApp(BinaryOp::Less, b(ctx_n()), b(Expr::Lit(Prim::Int(1))))
}

fn policy(action: ActionScope, cond: Expr) -> Policy {
    Policy {
        id: s("p"),
        effect: Effect::Permit,
        principal_scope: Scope::Any,
        action_scope: action,
        resource_scope: Scope::Any,
        condition: vec![Condition {
            kind: ConditionKind::When,
            body: cond,
        }],
    }
}

fn on_view(cond: Expr) -> Policy {
    policy(
        ActionScope::ActionScope(Scope::Eq(uid("Action", "view"))),
        cond,
    )
}

fn on_any(cond: Expr) -> Policy {
    policy(ActionScope::ActionScope(Scope::Any), cond)
}

fn code(r: Result<Vec<MTypedExpr>, Err>) -> String {
    match r {
        Ok(ms) => format!("ok {}", ms.len()),
        Err(Err::SchemaNotWellFormed(_)) => "schema".to_string(),
        Err(Err::UndeclaredName(p, n)) => {
            format!(
                "undeclared {} {}",
                p,
                String::from_utf8(n.id.to_vec()).unwrap()
            )
        }
        Err(Err::NoEnvironment) => "no environment".to_string(),
        Err(Err::NotBoolean(p, e)) => format!("not boolean {} {}", p, e),
        Err(Err::TypeError(p, e)) => format!("type error {} {}", p, e),
    }
}

#[test]
fn accepted() {
    // `context.n` is not read in `edit`: `action == Action::"view"` is `false` there, so the
    // rest of the `&&` is dead. `false` is accepted (`impossiblePolicy`).
    let ps = vec![
        on_any(Expr::Lit(Prim::Bool(true))),
        on_view(n_lt_1()),
        on_any(Expr::Lit(Prim::Bool(false))),
    ];
    assert_eq!(code(type_policies(&ps, &schema())), "ok 3");
    assert_eq!(code(type_policies(&Vec::new(), &schema())), "ok 0");
}

#[test]
fn rejected() {
    let sc = schema();
    assert_eq!(
        code(type_policies(&vec![on_any(n_lt_1())], &sc)),
        "type error 0 0"
    );
    // `Policy.toExpr` is an `&&` at the root, so a policy that types is a boolean, and a
    // non-boolean condition is a type error of the `&&` (here only in `view`).
    assert_eq!(
        code(type_policies(&vec![on_view(ctx_n())], &sc)),
        "type error 0 1"
    );
    // The names of every policy are checked before any policy is typed.
    let foo = Expr::BinaryApp(
        BinaryOp::Eq,
        b(Expr::Var(RequestVar::Principal)),
        b(Expr::Lit(Prim::Uid(uid("Foo", "x")))),
    );
    let ps = vec![on_any(n_lt_1()), on_any(foo)];
    assert_eq!(code(type_policies(&ps, &sc)), "undeclared 1 Foo");
    let mut bad = schema();
    bad.acts.swap(0, 1);
    let ps = vec![on_any(Expr::Lit(Prim::Bool(true)))];
    assert_eq!(code(type_policies(&ps, &bad)), "schema");
}

#[test]
fn no_environment() {
    // The only action applies to no principal type, so the schema has no request environment.
    let mut sc = schema();
    sc.acts.truncate(1);
    sc.acts[0].entry.applies_to_principal = Vec::new();
    let ps = vec![on_any(Expr::Lit(Prim::Bool(true)))];
    assert_eq!(code(type_policies(&ps, &sc)), "no environment");
    // The names are checked first.
    let foo = Expr::BinaryApp(
        BinaryOp::Eq,
        b(Expr::Var(RequestVar::Principal)),
        b(Expr::Lit(Prim::Uid(uid("Foo", "x")))),
    );
    assert_eq!(
        code(type_policies(&vec![on_any(foo)], &sc)),
        "undeclared 0 Foo"
    );
    // An empty policy set is rejected too.
    assert_eq!(code(type_policies(&Vec::new(), &sc)), "no environment");
}

fn typed(ty: CedarType) -> Out {
    let sl = Slim {
        ty,
        safe: true,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    };
    Out::Typed(Rc::new(sl), Expr::Lit(Prim::Int(0)), Vec::new())
}

#[test]
fn check_root_codes() {
    assert!(check_root(2, 3, &typed(CedarType::Bool(BoolType::TT))).is_ok());
    assert!(check_root(2, 3, &typed(CedarType::Bool(BoolType::AnyBool))).is_ok());
    assert!(matches!(
        check_root(2, 3, &typed(CedarType::Int)),
        Err(Err::NotBoolean(2, 3))
    ));
    assert!(matches!(
        check_root(2, 3, &Out::Error),
        Err(Err::TypeError(2, 3))
    ));
}

fn is_tt(t: &Option<CedarType>) -> bool {
    matches!(t, Some(CedarType::Bool(BoolType::TT)))
}

#[test]
fn type_in_and_tests() {
    let envs = environments(&schema());
    let view = &envs[1];
    let t = type_in(view, &ctx_n());
    assert!(matches!(t, Some(CedarType::Int)));
    assert!(!is_bool(&t) && !is_tt(&t) && !is_ff(&t));
    let t = type_in(view, &n_lt_1());
    assert!(matches!(t, Some(CedarType::Bool(BoolType::AnyBool))));
    assert!(is_bool(&t) && !is_tt(&t) && !is_ff(&t));
    let t = type_in(view, &Expr::Lit(Prim::Bool(true)));
    assert!(is_bool(&t) && is_tt(&t) && !is_ff(&t));
    let t = type_in(view, &Expr::Lit(Prim::Bool(false)));
    assert!(is_bool(&t) && is_ff(&t));
    assert!(type_in(&envs[0], &ctx_n()).is_none());
    assert!(!is_bool(&None));
    // `action` is substituted: in `edit`, `action == Action::"view"` is `false`.
    let x = Expr::BinaryApp(
        BinaryOp::Eq,
        b(Expr::Var(RequestVar::Action)),
        b(Expr::Lit(Prim::Uid(uid("Action", "view")))),
    );
    assert!(is_ff(&type_in(&envs[0], &x)));
    assert!(is_tt(&type_in(view, &x)));
}
