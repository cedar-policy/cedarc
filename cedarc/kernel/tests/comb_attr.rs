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

//! The combinators (`typeOfOr`, `hasAttrInRecord`, `typeOfHasAttr`,
//! `typeOfExtHasAttr`, set and record literals) and `List.canonicalize`, on an
//! environment with `User` (a required `name`, an optional `boss`), the enum `Color`, and
//! the action `Action::"r"` whose context has an optional record `a` with an optional `b`.

use cedarc_kernel::canon::*;
use cedarc_kernel::comb_attr::*;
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

fn field(a: &str, required: bool, ty: CedarType) -> Field {
    Field {
        attr: s(a),
        required,
        ty,
    }
}

fn env() -> Env {
    let user = StdEntry {
        ancestors: Vec::new(),
        attrs: vec![
            field("boss", false, CedarType::Entity(name("User"))),
            field("name", true, CedarType::Str),
        ],
        tags: None,
    };
    let ctx = vec![field(
        "a",
        false,
        CedarType::Record(Rc::new(vec![field("b", false, CedarType::Int)])),
    )];
    Env {
        ets: Rc::new(vec![
            EtsEntry {
                ty: name("User"),
                entry: Entry::Standard(user),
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
                applies_to_resource: vec![name("User")],
                ancestors: Vec::new(),
                context: ctx,
            },
        }]),
        reqty: Rc::new(RequestType {
            principal: name("User"),
            action: uid("Action", "r"),
            resource: name("User"),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn cl(x: &Expr) -> Expr {
    cedarc_kernel::clone::clone_expr(x)
}

fn slim(ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: true,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    }
}

fn typed(ty: CedarType, e: Expr) -> Out {
    Out::Typed(Rc::new(slim(ty)), e, Vec::new())
}

fn is(o: &Out, t: &CedarType, n: usize) -> bool {
    match o {
        Out::Typed(sl, _, c) => cty_eq(&sl.ty, t) && c.len() == n,
        _ => false,
    }
}

fn caps_of(o: &Out) -> Vec<Cap> {
    match o {
        Out::Typed(_, _, c) => cedarc_kernel::clone::clone_caps(c),
        _ => panic!(),
    }
}

const TT: CedarType = CedarType::Bool(BoolType::TT);
const FF: CedarType = CedarType::Bool(BoolType::FF);
const ANY: CedarType = CedarType::Bool(BoolType::AnyBool);

fn ctx_ty() -> CedarType {
    CedarType::Record(Rc::new(
        env().acts[0]
            .entry
            .context
            .iter()
            .map(cedarc_kernel::clone::clone_field)
            .collect(),
    ))
}

#[test]
fn or() {
    let x = Expr::Var(RequestVar::Context);
    let p = Expr::Var(RequestVar::Principal);
    let c1 = vec![Cap {
        e: Expr::Var(RequestVar::Principal),
        k: Key::Attr(s("boss")),
    }];
    let none = Vec::new();
    // `true || _` is the left operand, with no capabilities; the right one is not read.
    assert!(is(
        &type_of_or(Rc::new(slim(TT)), cl(&x), &c1, Out::Dead),
        &TT,
        0
    ));
    // `false || b` is `b` with its capabilities.
    assert!(is(
        &type_of_or(
            Rc::new(slim(FF)),
            cl(&x),
            &none,
            Out::Typed(
                Rc::new(slim(ANY)),
                cl(&x),
                c1.iter().map(cedarc_kernel::clone::clone_cap).collect()
            )
        ),
        &ANY,
        1
    ));
    assert!(matches!(
        type_of_or(
            Rc::new(slim(FF)),
            cl(&x),
            &none,
            typed(CedarType::Int, Expr::Var(RequestVar::Context))
        ),
        Out::Error
    ));
    // `anyBool || tt` is `tt`; `|| ff` keeps the left capabilities; `|| anyBool` intersects.
    assert!(is(
        &type_of_or(
            Rc::new(slim(ANY)),
            cl(&x),
            &c1,
            typed(TT, Expr::Var(RequestVar::Context))
        ),
        &TT,
        0
    ));
    assert!(is(
        &type_of_or(
            Rc::new(slim(ANY)),
            cl(&x),
            &c1,
            typed(FF, Expr::Var(RequestVar::Context))
        ),
        &ANY,
        1
    ));
    assert!(is(
        &type_of_or(
            Rc::new(slim(ANY)),
            cl(&x),
            &c1,
            typed(ANY, Expr::Var(RequestVar::Context))
        ),
        &ANY,
        0
    ));
    let r2 = || {
        Out::Typed(
            Rc::new(slim(ANY)),
            Expr::Var(RequestVar::Context),
            vec![Cap {
                e: Expr::Var(RequestVar::Principal),
                k: Key::Attr(s("boss")),
            }],
        )
    };
    assert!(is(
        &type_of_or(Rc::new(slim(ANY)), cl(&x), &c1, r2()),
        &ANY,
        1
    ));
    assert!(matches!(
        type_of_or(Rc::new(slim(CedarType::Int)), cl(&x), &c1, r2()),
        Out::Error
    ));
    assert!(matches!(
        type_of_or(Rc::new(slim(ANY)), cl(&x), &c1, Out::Error),
        Out::Error
    ));
    // The expression is `a || b` and there are no guards.
    match type_of_or(
        Rc::new(slim(ANY)),
        cl(&x),
        &c1,
        typed(FF, Expr::Var(RequestVar::Principal)),
    ) {
        Out::Typed(sl, e, _) => {
            assert!(sl.guards.is_empty());
            assert!(expr_eq(
                &e,
                &Expr::Or(Rc::new(Expr::Var(RequestVar::Context)), Rc::new(p))
            ));
        }
        _ => panic!(),
    }
}

#[test]
fn has_attr() {
    let e = env();
    let p = Expr::Var(RequestVar::Principal);
    let none = Vec::new();
    let user = slim(CedarType::Entity(name("User")));
    // A required attribute of an entity is not known to exist: `anyBool` and the capability.
    let o = type_of_has_attr(&user, cl(&p), &p, &s("name"), &none, &e);
    assert!(is(&o, &ANY, 1));
    match &o {
        Out::Typed(sl, ex, _) => {
            assert!(
                sl.guards.len() == 1 && expr_eq(&sl.guards[0].e, &p) && sl.guards[0].a == s("name")
            );
            assert!(expr_eq(
                ex,
                &Expr::HasAttr(Rc::new(Expr::Var(RequestVar::Principal)), s("name"))
            ));
        }
        _ => panic!(),
    }
    // With the capability, `tt`.
    assert!(is(
        &type_of_has_attr(&user, cl(&p), &p, &s("name"), &caps_of(&o), &e),
        &TT,
        0
    ));
    // An undeclared attribute is `ff`; so is any attribute of an enum or an action.
    assert!(is(
        &type_of_has_attr(&user, cl(&p), &p, &s("age"), &none, &e),
        &FF,
        0
    ));
    assert!(is(
        &type_of_has_attr(
            &slim(CedarType::Entity(name("Color"))),
            cl(&p),
            &p,
            &s("name"),
            &none,
            &e
        ),
        &FF,
        0
    ));
    assert!(is(
        &type_of_has_attr(
            &slim(CedarType::Entity(name("Action"))),
            cl(&p),
            &p,
            &s("name"),
            &none,
            &e
        ),
        &FF,
        0
    ));
    assert!(matches!(
        type_of_has_attr(
            &slim(CedarType::Entity(name("Doc"))),
            cl(&p),
            &p,
            &s("name"),
            &none,
            &e
        ),
        Out::Error
    ));
    assert!(matches!(
        type_of_has_attr(&slim(CedarType::Int), cl(&p), &p, &s("name"), &none, &e),
        Out::Error
    ));
    // A required attribute of a record is known to exist; an optional one is not.
    let r = CedarType::Record(Rc::new(vec![
        field("a", true, CedarType::Int),
        field("b", false, CedarType::Int),
    ]));
    assert!(is(
        &type_of_has_attr(&slim(clone_ty(&r)), cl(&p), &p, &s("a"), &none, &e),
        &TT,
        0
    ));
    assert!(is(
        &type_of_has_attr(&slim(r), cl(&p), &p, &s("b"), &none, &e),
        &ANY,
        1
    ));
}

fn clone_ty(t: &CedarType) -> CedarType {
    cedarc_kernel::clone::clone_cty(t)
}

#[test]
fn ext_has_attr() {
    let e = env();
    let x = Expr::Var(RequestVar::Context);
    let none = Vec::new();
    let ctx = slim(ctx_ty());
    // `context has a.b`: both optional, `anyBool`, capabilities for `context.a` and
    // `context.a.b`.
    let o = type_of_ext_has_attr_node(&ctx, cl(&x), &x, &s("a"), &vec![s("b")], &none, &e);
    assert!(is(&o, &ANY, 2));
    match &o {
        Out::Typed(sl, ex, _) => {
            assert!(sl.guards.is_empty());
            assert!(expr_eq(
                ex,
                &Expr::ExtHasAttr(
                    Rc::new(Expr::Var(RequestVar::Context)),
                    s("a"),
                    vec![s("b")]
                )
            ));
        }
        _ => panic!(),
    }
    // With both capabilities, `tt`.
    assert!(is(
        &type_of_ext_has_attr_node(&ctx, cl(&x), &x, &s("a"), &vec![s("b")], &caps_of(&o), &e),
        &TT,
        0
    ));
    // An undeclared first attribute short-circuits to `ff`; an undeclared last one too.
    assert!(is(
        &type_of_ext_has_attr_node(&ctx, cl(&x), &x, &s("z"), &vec![s("b")], &none, &e),
        &FF,
        0
    ));
    assert!(is(
        &type_of_ext_has_attr_node(&ctx, cl(&x), &x, &s("a"), &vec![s("z")], &none, &e),
        &FF,
        0
    ));
    // A single attribute is `typeOfHasAttr`.
    assert!(is(
        &type_of_ext_has_attr_node(&ctx, cl(&x), &x, &s("a"), &Vec::new(), &none, &e),
        &ANY,
        1
    ));
    // `a.b.c` where `b` is an `Int`: `has c` of an `Int` is an error.
    assert!(matches!(
        type_of_ext_has_attr_node(&ctx, cl(&x), &x, &s("a"), &vec![s("b"), s("c")], &none, &e),
        Out::Error
    ));
    // The empty suffix is `anyBool`.
    assert!(matches!(
        type_of_ext_has_attr(&ctx_ty(), &x, &Vec::new(), 0, &none, &e),
        Some((BoolType::AnyBool, _))
    ));
}

#[test]
fn sets() {
    let x = Expr::Var(RequestVar::Context);
    assert!(matches!(type_of_set(Vec::new()), Out::Error));
    assert!(is(
        &type_of_set(vec![
            typed(CedarType::Int, cl(&x)),
            typed(CedarType::Int, cl(&x))
        ]),
        &CedarType::Set(Box::new(CedarType::Int)),
        0
    ));
    assert!(matches!(
        type_of_set(vec![
            typed(CedarType::Int, cl(&x)),
            typed(CedarType::Str, cl(&x))
        ]),
        Out::Error
    ));
    assert!(matches!(
        type_of_set(vec![typed(CedarType::Int, cl(&x)), Out::Error]),
        Out::Error
    ));
    assert!(is(
        &type_of_set(vec![typed(TT, cl(&x)), typed(FF, cl(&x))]),
        &CedarType::Set(Box::new(ANY)),
        0
    ));
    // Reads concatenate in order; one unsafe element makes the set unsafe.
    let r = |a: &str| Read {
        e: Expr::Var(RequestVar::Principal),
        a: s(a),
    };
    let s1 = Slim {
        ty: CedarType::Int,
        safe: true,
        reads: Some(vec![r("a")]),
        guards: Vec::new(),
    };
    let s2 = Slim {
        ty: CedarType::Int,
        safe: false,
        reads: Some(vec![r("b")]),
        guards: Vec::new(),
    };
    match type_of_set(vec![
        Out::Typed(Rc::new(s1), cl(&x), Vec::new()),
        Out::Typed(Rc::new(s2), cl(&x), Vec::new()),
    ]) {
        Out::Typed(sl, e, _) => {
            assert!(!sl.safe);
            let rs = sl.reads.as_ref().unwrap();
            assert!(rs.len() == 2 && rs[0].a == s("a") && rs[1].a == s("b"));
            assert!(expr_eq(
                &e,
                &Expr::Set(vec![
                    Expr::Var(RequestVar::Context),
                    Expr::Var(RequestVar::Context)
                ])
            ));
        }
        _ => panic!(),
    }
    let s3 = Slim {
        ty: CedarType::Int,
        safe: true,
        reads: None,
        guards: Vec::new(),
    };
    match type_of_set(vec![
        typed(CedarType::Int, cl(&x)),
        Out::Typed(Rc::new(s3), cl(&x), Vec::new()),
    ]) {
        Out::Typed(sl, _, _) => assert!(sl.reads.is_none()),
        _ => panic!(),
    }
}

fn attrs(fs: &Vec<Field>) -> Vec<Vec<u8>> {
    fs.iter().map(|f| f.attr.clone()).collect()
}

#[test]
fn canon() {
    assert!(bytes_lt(&s("a"), &s("ab")) && !bytes_lt(&s("ab"), &s("a")));
    assert!(bytes_lt(&s("a"), &s("b")) && !bytes_lt(&s("a"), &s("a")));
    assert!(bytes_lt(&s(""), &s("a")) && !bytes_lt(&s(""), &s("")));
    // `é` (U+00E9, bytes C3 A9) is after `z` and before `ｚ` (U+FF5A, bytes EF BD 9A).
    assert!(bytes_lt(&s("z"), &s("é")) && bytes_lt(&s("é"), &s("ｚ")));
    let fs = vec![
        field("b", true, CedarType::Int),
        field("a", true, CedarType::Str),
        field("é", true, CedarType::Str),
        field("b", true, CedarType::Str),
        field("ab", true, CedarType::Str),
    ];
    let c = canonicalize(&fs);
    assert!(attrs(&c) == vec![s("a"), s("ab"), s("b"), s("é")]);
    // Of the two `b`, the first is kept.
    assert!(cty_eq(&c[2].ty, &CedarType::Int));
    assert!(canonicalize(&Vec::new()).is_empty());
    let ins = insert_canonical(&field("b", false, CedarType::Str), &c);
    assert!(attrs(&ins) == attrs(&c) && !ins[2].required);
    let ins = insert_canonical(&field("aa", true, CedarType::Str), &c);
    assert!(attrs(&ins) == vec![s("a"), s("aa"), s("ab"), s("b"), s("é")]);
}

#[test]
fn records() {
    let x = Expr::Var(RequestVar::Context);
    let p = Expr::Var(RequestVar::Principal);
    let o = type_of_record(&vec![
        (s("y"), typed(CedarType::Int, cl(&x))),
        (s("x"), typed(CedarType::Str, cl(&p))),
    ]);
    match &o {
        Out::Typed(sl, e, c) => {
            assert!(c.is_empty() && sl.safe && sl.reads.as_ref().unwrap().is_empty());
            // The type is sorted; the expression keeps the order of the literal.
            assert!(cty_eq(
                &sl.ty,
                &CedarType::Record(Rc::new(vec![
                    field("x", true, CedarType::Str),
                    field("y", true, CedarType::Int)
                ]))
            ));
            assert!(expr_eq(
                e,
                &Expr::Record(vec![
                    (s("y"), Expr::Var(RequestVar::Context)),
                    (s("x"), Expr::Var(RequestVar::Principal))
                ])
            ));
        }
        _ => panic!(),
    }
    assert!(is(
        &type_of_record(&Vec::new()),
        &CedarType::Record(Rc::new(Vec::new())),
        0
    ));
    assert!(matches!(
        type_of_record(&vec![(s("y"), Out::Error)]),
        Out::Error
    ));
    assert!(matches!(
        type_of_record(&vec![(s("y"), Out::Dead)]),
        Out::Error
    ));
}
