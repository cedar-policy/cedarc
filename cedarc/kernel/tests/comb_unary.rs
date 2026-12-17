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

//! The combinators (`typeOfUnaryApp`, `typeOfEq`, `typeOfInₑ`, `typeOfInₛ`, `subty`)
//! on a hand-built environment: `User in [Group]`, `Group`, the actions `Action::"r"` (in
//! `Action::"all"`) and `Action::"all"`.

use cedarc_kernel::comb::*;
use cedarc_kernel::eq::*;
use cedarc_kernel::lub::*;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn cl(x: &Expr) -> Expr {
    cedarc_kernel::clone::clone_expr(x)
}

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

fn lit_uid(ty: &str, eid: &str) -> Expr {
    Expr::Lit(Prim::Uid(uid(ty, eid)))
}

fn std_entry(ancestors: Vec<Name>) -> Entry {
    Entry::Standard(StdEntry {
        ancestors,
        attrs: Vec::new(),
        tags: None,
    })
}

fn act(eid: &str, ancestors: Vec<Uid>) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: vec![name("User")],
            applies_to_resource: vec![name("Group")],
            ancestors,
            context: Vec::new(),
        },
    }
}

fn env() -> Env {
    Env {
        ets: Rc::new(vec![
            EtsEntry {
                ty: name("User"),
                entry: std_entry(vec![name("Group")]),
            },
            EtsEntry {
                ty: name("Group"),
                entry: std_entry(Vec::new()),
            },
        ]),
        acts: Rc::new(vec![
            act("r", vec![uid("Action", "all")]),
            act("all", Vec::new()),
        ]),
        reqty: Rc::new(RequestType {
            principal: name("User"),
            action: uid("Action", "r"),
            resource: name("Group"),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn slim(ty: CedarType, safe: bool) -> Slim {
    Slim {
        ty,
        safe,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    }
}

fn bt(o: &Out) -> Option<BoolType> {
    match o {
        Out::Typed(sl, _, _) => match &sl.ty {
            CedarType::Bool(b) => Some(match b {
                BoolType::AnyBool => BoolType::AnyBool,
                BoolType::TT => BoolType::TT,
                BoolType::FF => BoolType::FF,
            }),
            _ => None,
        },
        _ => None,
    }
}

fn is_bt(o: Option<BoolType>, b: BoolType) -> bool {
    match o {
        Some(x) => bt_eq(&x, &b),
        None => false,
    }
}

#[test]
fn unary() {
    let e = Expr::Var(Var::Principal);
    let ent = slim(CedarType::Entity(name("User")), true);
    assert!(is_bt(
        bt(&type_of_unary_app(&UnaryOp::Is(name("User")), &ent, cl(&e))),
        BoolType::TT
    ));
    assert!(is_bt(
        bt(&type_of_unary_app(
            &UnaryOp::Is(name("Group")),
            &ent,
            cl(&e)
        )),
        BoolType::FF
    ));
    assert!(matches!(
        type_of_unary_app(&UnaryOp::Neg, &ent, cl(&e)),
        Out::Error
    ));
    let tt = slim(CedarType::Bool(BoolType::TT), true);
    assert!(is_bt(
        bt(&type_of_unary_app(&UnaryOp::Not, &tt, cl(&e))),
        BoolType::FF
    ));
    // `-x` is not safe and has no reads; `!x` keeps both.
    match type_of_unary_app(&UnaryOp::Neg, &slim(CedarType::Int, true), cl(&e)) {
        Out::Typed(sl, x, c) => {
            assert!(!sl.safe && sl.reads.is_none() && c.is_empty());
            assert!(expr_eq(
                &x,
                &Expr::UnaryApp(UnaryOp::Neg, Rc::new(Expr::Var(Var::Principal)))
            ));
        }
        _ => panic!(),
    }
    match type_of_unary_app(&UnaryOp::Not, &tt, cl(&e)) {
        Out::Typed(sl, _, _) => assert!(sl.safe && sl.reads.is_some()),
        _ => panic!(),
    }
}

#[test]
fn eq() {
    let a = lit_uid("User", "a");
    let b = lit_uid("User", "b");
    let ent = slim(CedarType::Entity(name("User")), true);
    let grp = slim(CedarType::Entity(name("Group")), true);
    let int = slim(CedarType::Int, true);
    assert!(is_bt(
        bt(&type_of_eq(&ent, cl(&a), &ent, cl(&a), &a, &a)),
        BoolType::TT
    ));
    assert!(is_bt(
        bt(&type_of_eq(&ent, cl(&a), &ent, cl(&b), &a, &b)),
        BoolType::FF
    ));
    let p = Expr::Var(Var::Principal);
    assert!(is_bt(
        bt(&type_of_eq(&ent, cl(&p), &ent, cl(&a), &p, &a)),
        BoolType::AnyBool
    ));
    assert!(is_bt(
        bt(&type_of_eq(&ent, cl(&p), &grp, cl(&a), &p, &a)),
        BoolType::FF
    ));
    assert!(matches!(
        type_of_eq(&ent, cl(&p), &int, cl(&a), &p, &a),
        Out::Error
    ));
}

#[test]
fn mem() {
    let env = env();
    let (user, group, action) = (name("User"), name("Group"), name("Action"));
    let p = Expr::Var(Var::Principal);
    let g = lit_uid("Group", "g");
    assert!(bt_eq(
        &type_of_in_e(&user, &group, &p, &g, &env),
        &BoolType::AnyBool
    ));
    assert!(bt_eq(
        &type_of_in_e(&group, &user, &p, &g, &env),
        &BoolType::FF
    ));
    assert!(bt_eq(
        &type_of_in_e(&user, &user, &p, &g, &env),
        &BoolType::AnyBool
    ));
    let r = lit_uid("Action", "r");
    let all = lit_uid("Action", "all");
    assert!(bt_eq(
        &type_of_in_e(&action, &action, &r, &all, &env),
        &BoolType::TT
    ));
    assert!(bt_eq(
        &type_of_in_e(&action, &action, &all, &r, &env),
        &BoolType::FF
    ));
    // An action not in the schema falls back to the entity types.
    let w = lit_uid("Action", "w");
    assert!(bt_eq(
        &type_of_in_e(&action, &action, &w, &all, &env),
        &BoolType::AnyBool
    ));
    let set = Expr::Set(vec![lit_uid("Action", "x"), all]);
    assert!(bt_eq(
        &type_of_in_s(&action, &action, &r, &set, &env),
        &BoolType::TT
    ));
    let set2 = Expr::Set(vec![lit_uid("Action", "x"), p]);
    assert!(bt_eq(
        &type_of_in_s(&action, &action, &r, &set2, &env),
        &BoolType::AnyBool
    ));
}

#[test]
fn subtyping() {
    let tt = CedarType::Bool(BoolType::TT);
    let any = CedarType::Bool(BoolType::AnyBool);
    assert!(subty(&tt, &any));
    assert!(!subty(&any, &tt));
    assert!(subty(&CedarType::Int, &CedarType::Int));
    assert!(!subty(&CedarType::Int, &CedarType::Str));
    assert!(safe_op2(&BinaryOp::Eq) && !safe_op2(&BinaryOp::GetTag) && !safe_op1(&UnaryOp::Neg));
}
