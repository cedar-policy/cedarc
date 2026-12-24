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

//! Restriction and normalization on hand-built policies and merged typings in two
//! environments, the second one dead.

use cedarc_kernel::compiler::{anns, untyped};
use cedarc_kernel::eq::*;
use cedarc_kernel::normalize::*;
use cedarc_kernel::policy::policy_to_expr;
use cedarc_kernel::restrict::*;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn c(e: &Expr) -> Expr {
    cedarc_kernel::clone::clone_expr(e)
}

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn attr(v: RequestVar, a: &str) -> Expr {
    Expr::GetAttr(Rc::new(Expr::Var(v)), s(a))
}

fn and(a: Expr, b: Expr) -> Expr {
    Expr::And(Rc::new(a), Rc::new(b))
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::BinaryApp(BinaryOp::Eq, Rc::new(a), Rc::new(b))
}

fn int(i: i64) -> Expr {
    Expr::Lit(Prim::Int(i))
}

fn reads_principal(e: &Expr) -> bool {
    match e {
        Expr::GetAttr(a, _) => {
            matches!(**a, Expr::Var(RequestVar::Principal)) || reads_principal(a)
        }
        Expr::And(a, b) | Expr::BinaryApp(_, a, b) => reads_principal(a) || reads_principal(b),
        Expr::UnaryApp(_, a) => reads_principal(a),
        _ => false,
    }
}

/// `[typed bool, dead]`; unsafe (`reads = none`) if `e` reads an attribute of the principal.
fn ann2(e: &Expr) -> Vec<Ann> {
    let reads = if reads_principal(e) {
        None
    } else {
        Some(Vec::new())
    };
    vec![
        Ann::Typed(std::rc::Rc::new(Slim {
            ty: CedarType::Bool(BoolType::AnyBool),
            safe: true,
            reads,
            guards: Vec::new(),
        })),
        Ann::Dead,
    ]
}

/// A merged typing of `e` with `ann2` at every node.
fn lift(e: &Expr) -> MTypedExpr {
    let a = ann2(e);
    match e {
        Expr::Lit(p) => MTypedExpr::Lit(cedarc_kernel::clone::clone_prim(p), a),
        Expr::Var(v) => MTypedExpr::Var(cedarc_kernel::clone::clone_var(v), a),
        Expr::GetAttr(x, at) => MTypedExpr::GetAttr(Box::new(lift(x)), at.clone(), a),
        Expr::And(x, y) => MTypedExpr::And(Box::new(lift(x)), Box::new(lift(y)), a),
        Expr::BinaryApp(BinaryOp::Eq, x, y) => {
            MTypedExpr::BinaryApp(BinaryOp::Eq, Box::new(lift(x)), Box::new(lift(y)), a)
        }
        Expr::UnaryApp(UnaryOp::Not, x) => MTypedExpr::UnaryApp(UnaryOp::Not, Box::new(lift(x)), a),
        _ => panic!("not used"),
    }
}

fn policy(conds: Vec<(ConditionKind, Expr)>) -> Policy {
    Policy {
        id: s("p"),
        effect: Effect::Permit,
        principal_scope: Scope::Any,
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: Scope::Any,
        condition: conds
            .into_iter()
            .map(|(kind, body)| Condition { kind, body })
            .collect(),
    }
}

fn reads_of(a: &Ann) -> Option<usize> {
    match a {
        Ann::Typed(s) => s.reads.as_ref().map(|r| r.len()),
        _ => None,
    }
}

#[test]
fn pick_and_restrict() {
    let a = ann2(&int(1));
    let keep = vec![false, true, true];
    let p = pick(&keep, &a);
    assert!(p.len() == 1 && matches!(p[0], Ann::Dead));
    let m = lift(&and(
        attr(RequestVar::Context, "x"),
        attr(RequestVar::Principal, "a"),
    ));
    let r = restrict(&vec![true, false], &m);
    assert!(expr_eq(&untyped(&r), &untyped(&m)));
    match &r {
        MTypedExpr::And(x, y, an) => {
            assert!(an.len() == 1 && anns(x).len() == 1 && anns(y).len() == 1);
            assert_eq!(reads_of(&an[0]), None);
            assert_eq!(reads_of(&anns(x)[0]), Some(0));
        }
        _ => panic!(),
    }
}

#[test]
fn costs_and_share_index() {
    let ok = |r: Result<usize, cedarc_kernel::err::CompileErr>| r.ok().unwrap();
    assert_eq!(ok(cost_e(&attr(RequestVar::Context, "x"))), 3);
    assert_eq!(ok(cost_e(&attr(RequestVar::Principal, "a"))), 5);
    assert_eq!(ok(cost_e(&eq(attr(RequestVar::Principal, "a"), int(1)))), 7);
    // `(context.x && principal.a == 1) && principal.a == 2`: `principal.a`, on the leftmost
    // path of the second conjunct, occurs in the third.
    let b = and(
        and(
            attr(RequestVar::Context, "x"),
            eq(attr(RequestVar::Principal, "a"), int(1)),
        ),
        eq(attr(RequestVar::Principal, "a"), int(2)),
    );
    let l = spine_list(&b);
    assert_eq!(l.len(), 3);
    assert_eq!(share_idx(&l).ok().unwrap(), Some(1));
    let want = and(
        attr(RequestVar::Context, "x"),
        and(
            eq(attr(RequestVar::Principal, "a"), int(1)),
            eq(attr(RequestVar::Principal, "a"), int(2)),
        ),
    );
    assert!(expr_eq(&rassoc_body(&b).ok().unwrap(), &want));
    assert_eq!(rassoc_count(1, &b), 1);
    // From the first conjunct: `x && (y && z)` in one turn less.
    assert!(expr_eq(&rassoc_at(0, &b), &want));
    assert_eq!(rassoc_count(0, &b), 1);
    // Out of range: unchanged.
    assert!(expr_eq(&rassoc_at(3, &b), &b));
    // No shared node: unchanged.
    let c = and(
        attr(RequestVar::Principal, "a"),
        attr(RequestVar::Principal, "b"),
    );
    assert_eq!(share_idx(&spine_list(&c)).ok().unwrap(), None);
    assert!(expr_eq(&rassoc_body(&c).ok().unwrap(), &c));
}

#[test]
fn and_and_not_annotations() {
    let sl = |ty: BoolType, reads: Option<Vec<Read>>| {
        Ann::Typed(std::rc::Rc::new(Slim {
            ty: CedarType::Bool(ty),
            safe: true,
            reads,
            guards: Vec::new(),
        }))
    };
    let ty_of = |a: &Ann| match a {
        Ann::Typed(s) => match s.ty {
            CedarType::Bool(BoolType::TT) => 't',
            CedarType::Bool(BoolType::FF) => 'f',
            CedarType::Bool(BoolType::AnyBool) => 'b',
            _ => 'o',
        },
        Ann::Dead => 'd',
        Ann::Error => 'e',
    };
    assert_eq!(ty_of(&and_ann(&sl(BoolType::FF, None), &Ann::Error)), 'f');
    assert_eq!(
        ty_of(&and_ann(&sl(BoolType::TT, None), &sl(BoolType::FF, None))),
        'f'
    );
    assert_eq!(
        ty_of(&and_ann(
            &sl(BoolType::AnyBool, None),
            &sl(BoolType::TT, None)
        )),
        'b'
    );
    assert_eq!(
        ty_of(&and_ann(&sl(BoolType::TT, None), &sl(BoolType::TT, None))),
        't'
    );
    assert_eq!(
        ty_of(&and_ann(
            &sl(BoolType::TT, None),
            &sl(BoolType::AnyBool, None)
        )),
        'b'
    );
    assert_eq!(ty_of(&and_ann(&sl(BoolType::TT, None), &Ann::Dead)), 'e');
    assert_eq!(ty_of(&and_ann(&Ann::Dead, &Ann::Error)), 'd');
    assert_eq!(ty_of(&and_ann(&Ann::Error, &Ann::Dead)), 'e');
    let int_ann = Ann::Typed(std::rc::Rc::new(Slim {
        ty: CedarType::Int,
        safe: true,
        reads: None,
        guards: Vec::new(),
    }));
    assert_eq!(ty_of(&and_ann(&sl(BoolType::TT, None), &int_ann)), 'e');
    assert_eq!(ty_of(&not_ann(&sl(BoolType::TT, Some(Vec::new())))), 'f');
    assert_eq!(ty_of(&not_ann(&int_ann)), 'e');
    assert_eq!(ty_of(&not_ann(&Ann::Dead)), 'd');
    // Both safe: the conjunction is safe.
    assert_eq!(
        reads_of(&and_ann(
            &sl(BoolType::TT, Some(Vec::new())),
            &sl(BoolType::TT, Some(Vec::new()))
        )),
        Some(0)
    );
}

#[test]
fn rotation() {
    let (x, y, z) = (
        attr(RequestVar::Context, "x"),
        attr(RequestVar::Principal, "a"),
        attr(RequestVar::Principal, "b"),
    );
    let m = lift(&and(and(c(&x), c(&y)), c(&z)));
    let r = rot_n(2, m);
    assert!(expr_eq(&untyped(&r), &and(c(&x), and(y, z))));
    // The new annotations: `y && z` unsafe, and the second environment stays dead.
    match &r {
        MTypedExpr::And(_, yz, an) => {
            assert_eq!(reads_of(&anns(yz)[0]), None);
            assert!(matches!(an[1], Ann::Dead));
        }
        _ => panic!(),
    }
    let n = not_r(0, lift(&Expr::UnaryApp(UnaryOp::Not, Rc::new(x))));
    assert!(matches!(n, MTypedExpr::UnaryApp(UnaryOp::Not, _, _)));
}

#[test]
fn norm_merged_shares_then_cuts() {
    // `context.x && principal.a && principal.b`: no shared node; the first conjunct is the
    // safe prefix, two follow, so the body is cut after it.
    let (x, y, z) = (
        attr(RequestVar::Context, "x"),
        attr(RequestVar::Principal, "a"),
        attr(RequestVar::Principal, "b"),
    );
    let p = policy(vec![(ConditionKind::When, and(and(c(&x), c(&y)), c(&z)))]);
    let m = lift(&policy_to_expr(&p));
    assert_eq!(policy_cut(&p, &m).ok().unwrap(), Some(1));
    let out = vec![norm_merged(&p, m).ok().unwrap()];
    assert_eq!(out.len(), 1);
    let (q, mq) = &out[0];
    assert!(expr_eq(
        &q.condition[0].body,
        &and(c(&x), and(c(&y), c(&z)))
    ));
    assert!(expr_eq(&untyped(mq), &policy_to_expr(q)));
    // An `unless` condition is not cut, and a second condition stays as it is.
    let p2 = policy(vec![
        (ConditionKind::Unless, and(and(c(&x), c(&y)), c(&z))),
        (ConditionKind::When, and(and(c(&x), c(&y)), c(&z))),
    ]);
    let m2 = lift(&policy_to_expr(&p2));
    let (q2, mq2) = norm_merged(&p2, m2).ok().unwrap();
    assert!(expr_eq(&q2.condition[0].body, &p2.condition[0].body));
    assert!(expr_eq(&untyped(&mq2), &policy_to_expr(&q2)));
    // With the safe prefix first: the first condition is cut, the second is unchanged.
    let p3 = policy(vec![
        (ConditionKind::When, and(and(c(&x), c(&y)), c(&z))),
        (ConditionKind::When, and(and(c(&x), c(&y)), c(&z))),
    ]);
    let m3 = lift(&policy_to_expr(&p3));
    let (q3, mq3) = norm_merged(&p3, m3).ok().unwrap();
    assert!(expr_eq(
        &q3.condition[0].body,
        &and(c(&x), and(c(&y), c(&z)))
    ));
    assert!(expr_eq(&q3.condition[1].body, &p3.condition[1].body));
    assert!(expr_eq(&untyped(&mq3), &policy_to_expr(&q3)));
}
