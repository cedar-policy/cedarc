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

//! The combinators (`typeOfHasTag`, `typeOfGetTag`, `ifLubThenBool`,
//! `typeOfBinaryApp`) on a hand-built environment: `User` with tags of type `String`,
//! `Group` with no tags, the enum `Color`, and the action `Action::"r"`.

use cedarc_kernel::comb::*;
use cedarc_kernel::eq::*;
use cedarc_kernel::types::*;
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

fn lit_uid(ty: &str, eid: &str) -> Expr {
    Expr::Lit(Prim::Uid(uid(ty, eid)))
}

fn std_entry(ancestors: Vec<Name>, tags: Option<CedarType>) -> Entry {
    Entry::Standard(StdEntry {
        ancestors,
        attrs: Vec::new(),
        tags,
    })
}

fn env() -> Env {
    Env {
        ets: Rc::new(vec![
            EtsEntry {
                ty: name("User"),
                entry: std_entry(vec![name("Group")], Some(CedarType::Str)),
            },
            EtsEntry {
                ty: name("Group"),
                entry: std_entry(Vec::new(), None),
            },
            EtsEntry {
                ty: name("Color"),
                entry: Entry::Enum(vec![s("red")]),
            },
        ]),
        acts: Rc::new(vec![ActsEntry {
            uid: uid("Action", "r"),
            entry: ActEntry {
                applies_to_principal: vec![name("User")],
                applies_to_resource: vec![name("Group")],
                ancestors: Vec::new(),
                context: Vec::new(),
            },
        }]),
        reqty: Rc::new(RequestType {
            principal: name("User"),
            action: uid("Action", "r"),
            resource: name("Group"),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn slim(ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: true,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    }
}

fn ent(n: &str) -> Slim {
    slim(CedarType::Entity(name(n)))
}

fn set(t: CedarType) -> CedarType {
    CedarType::Set(Box::new(t))
}

fn str_lit(x: &str) -> Expr {
    Expr::Lit(Prim::Str(Rc::new(s(x))))
}

/// The type of `o`, if typed, and its number of capabilities.
fn ty_caps(o: &Out) -> Option<(&CedarType, usize)> {
    match o {
        Out::Typed(sl, _, c) => Some((&sl.ty, c.len())),
        _ => None,
    }
}

fn is(o: &Out, t: &CedarType, n: usize) -> bool {
    match ty_caps(o) {
        Some((u, m)) => cty_eq(u, t) && m == n,
        None => false,
    }
}

fn app(op: BinaryOp, s1: &Slim, s2: &Slim, x1: &Expr, x2: &Expr, c: &Vec<Cap>) -> Out {
    type_of_binary_app(
        &op,
        s1,
        cedarc_kernel::clone::clone_expr(x1),
        s2,
        cedarc_kernel::clone::clone_expr(x2),
        x1,
        x2,
        c,
        &env(),
    )
}

const TT: CedarType = CedarType::Bool(BoolType::TT);
const FF: CedarType = CedarType::Bool(BoolType::FF);
const ANY: CedarType = CedarType::Bool(BoolType::AnyBool);

#[test]
fn tags() {
    let p = Expr::Var(RequestVar::Principal);
    let k = str_lit("k");
    let none = Vec::new();
    let st = slim(CedarType::Str);
    // `principal.hasTag("k")` adds the capability; with it, `hasTag` is `tt` and
    // `getTag` has the tag type and is unsafe with no reads.
    let o = app(BinaryOp::HasTag, &ent("User"), &st, &p, &k, &none);
    assert!(is(&o, &ANY, 1));
    let c = match o {
        Out::Typed(_, _, c) => c,
        _ => panic!(),
    };
    assert!(is(
        &app(BinaryOp::HasTag, &ent("User"), &st, &p, &k, &c),
        &TT,
        0
    ));
    let g = app(BinaryOp::GetTag, &ent("User"), &st, &p, &k, &c);
    assert!(is(&g, &CedarType::Str, 0));
    match &g {
        Out::Typed(sl, _, _) => assert!(!sl.safe && sl.reads.is_none()),
        _ => panic!(),
    }
    assert!(matches!(
        app(BinaryOp::GetTag, &ent("User"), &st, &p, &k, &none),
        Out::Error
    ));
    // A capability on another tag does not count.
    assert!(is(
        &app(BinaryOp::HasTag, &ent("User"), &st, &p, &str_lit("j"), &c),
        &ANY,
        1
    ));
    // No tags, an enum, an action type, an unknown type.
    assert!(is(
        &app(BinaryOp::HasTag, &ent("Group"), &st, &p, &k, &none),
        &FF,
        0
    ));
    assert!(is(
        &app(BinaryOp::HasTag, &ent("Color"), &st, &p, &k, &none),
        &FF,
        0
    ));
    assert!(is(
        &app(BinaryOp::HasTag, &ent("Action"), &st, &p, &k, &none),
        &FF,
        0
    ));
    assert!(matches!(
        app(BinaryOp::HasTag, &ent("Doc"), &st, &p, &k, &none),
        Out::Error
    ));
    assert!(matches!(
        app(BinaryOp::GetTag, &ent("Group"), &st, &p, &k, &none),
        Out::Error
    ));
    assert!(matches!(
        app(BinaryOp::GetTag, &ent("Action"), &st, &p, &k, &none),
        Out::Error
    ));
    // The tag operand must be a string.
    assert!(matches!(
        app(
            BinaryOp::HasTag,
            &ent("User"),
            &slim(CedarType::Int),
            &p,
            &k,
            &none
        ),
        Out::Error
    ));
}

#[test]
fn arith_and_order() {
    let x = Expr::Var(RequestVar::Context);
    let none = Vec::new();
    let int = slim(CedarType::Int);
    let dt = slim(CedarType::Ext(ExtType::Datetime));
    let du = slim(CedarType::Ext(ExtType::Duration));
    assert!(is(&app(BinaryOp::Less, &int, &int, &x, &x, &none), &ANY, 0));
    assert!(is(&app(BinaryOp::LessEq, &dt, &dt, &x, &x, &none), &ANY, 0));
    assert!(is(&app(BinaryOp::Less, &du, &du, &x, &x, &none), &ANY, 0));
    assert!(matches!(
        app(BinaryOp::Less, &dt, &du, &x, &x, &none),
        Out::Error
    ));
    assert!(matches!(
        app(BinaryOp::Add, &dt, &dt, &x, &x, &none),
        Out::Error
    ));
    match app(BinaryOp::Mul, &int, &int, &x, &x, &none) {
        Out::Typed(sl, e, _) => {
            assert!(cty_eq(&sl.ty, &CedarType::Int) && !sl.safe && sl.reads.is_none());
            assert!(expr_eq(
                &e,
                &Expr::BinaryApp(
                    BinaryOp::Mul,
                    Rc::new(Expr::Var(RequestVar::Context)),
                    Rc::new(Expr::Var(RequestVar::Context))
                )
            ));
        }
        _ => panic!(),
    }
    match app(BinaryOp::LessEq, &int, &int, &x, &x, &none) {
        Out::Typed(sl, _, _) => assert!(sl.safe && sl.reads.is_some()),
        _ => panic!(),
    }
}

#[test]
fn sets_and_mem() {
    let x = Expr::Var(RequestVar::Context);
    let none = Vec::new();
    let si = slim(set(CedarType::Int));
    let ss = slim(set(CedarType::Str));
    let st = slim(set(TT));
    let sf = slim(set(FF));
    assert!(is(
        &app(
            BinaryOp::Contains,
            &si,
            &slim(CedarType::Int),
            &x,
            &x,
            &none
        ),
        &ANY,
        0
    ));
    assert!(matches!(
        app(
            BinaryOp::Contains,
            &si,
            &slim(CedarType::Str),
            &x,
            &x,
            &none
        ),
        Out::Error
    ));
    assert!(is(
        &app(BinaryOp::ContainsAll, &st, &sf, &x, &x, &none),
        &ANY,
        0
    ));
    assert!(matches!(
        app(BinaryOp::ContainsAny, &si, &ss, &x, &x, &none),
        Out::Error
    ));
    assert!(matches!(
        app(
            BinaryOp::ContainsAll,
            &si,
            &slim(CedarType::Int),
            &x,
            &x,
            &none
        ),
        Out::Error
    ));
    assert!(cty_eq(&if_lub_then_bool(&TT, &FF).unwrap().0, &ANY));
    assert!(if_lub_then_bool(&TT, &CedarType::Int).is_none());
    let p = Expr::Var(RequestVar::Principal);
    let g = lit_uid("Group", "g");
    assert!(is(
        &app(BinaryOp::Mem, &ent("User"), &ent("Group"), &p, &g, &none),
        &ANY,
        0
    ));
    assert!(is(
        &app(BinaryOp::Mem, &ent("Group"), &ent("User"), &p, &g, &none),
        &FF,
        0
    ));
    let gs = Expr::Set(vec![g]);
    assert!(is(
        &app(
            BinaryOp::Mem,
            &ent("User"),
            &slim(set(CedarType::Entity(name("Group")))),
            &p,
            &gs,
            &none
        ),
        &ANY,
        0
    ));
    assert!(matches!(
        app(BinaryOp::Mem, &ent("User"), &si, &p, &gs, &none),
        Out::Error
    ));
    // `==` goes through `typeOfEq`.
    let a = lit_uid("User", "a");
    assert!(is(
        &app(BinaryOp::Eq, &ent("User"), &ent("User"), &a, &a, &none),
        &TT,
        0
    ));
}
