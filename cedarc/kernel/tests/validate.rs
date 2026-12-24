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

//! `request_types`, `environments` and `check_entities` on a schema with an entity type
//! `User`, an enum `Color` with `red`, and two actions: `view` (principals `User`, `Color`;
//! resources `User`, `Color`) and `edit` (applies to nothing).

use cedarc_kernel::eq::*;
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

fn act(eid: &str, ps: Vec<Name>, rs: Vec<Name>) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: ps,
            applies_to_resource: rs,
            ancestors: Vec::new(),
            context: vec![Field {
                attr: s("n"),
                required: true,
                ty: CedarType::Int,
            }],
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
        ets: vec![
            EtsEntry {
                ty: name("User"),
                entry: Entry::Standard(user),
            },
            EtsEntry {
                ty: name("Color"),
                entry: Entry::Enum(vec![s("red")]),
            },
        ],
        acts: vec![
            act(
                "view",
                vec![name("User"), name("Color")],
                vec![name("User"), name("Color")],
            ),
            act("edit", Vec::new(), vec![name("User")]),
        ],
    }
}

fn lit(u: Uid) -> Expr {
    Expr::Lit(Prim::Uid(u))
}

fn bx(x: Expr) -> std::rc::Rc<Expr> {
    std::rc::Rc::new(x)
}

#[test]
fn request_types_product_order() {
    let sc = schema();
    let rts = request_types(&sc.acts[0].uid, &sc.acts[0].entry);
    let got: Vec<(Vec<u8>, Vec<u8>)> = rts
        .iter()
        .map(|r| (r.principal.id.to_vec(), r.resource.id.to_vec()))
        .collect();
    assert_eq!(
        got,
        vec![
            (s("User"), s("User")),
            (s("User"), s("Color")),
            (s("Color"), s("User")),
            (s("Color"), s("Color"))
        ]
    );
    assert!(rts.iter().all(|r| uid_eq(&r.action, &uid("Action", "view"))
        && fields_eq(&r.context, &sc.acts[0].entry.context)));
    assert!(request_types(&sc.acts[1].uid, &sc.acts[1].entry).is_empty());
}

#[test]
fn environments_in_action_order() {
    let sc = schema();
    let envs = environments(&sc);
    assert_eq!(envs.len(), 4);
    for e in &envs {
        assert!(uid_eq(&e.reqty.action, &uid("Action", "view")));
        assert_eq!(e.ets.len(), 2);
        assert_eq!(e.acts.len(), 2);
        assert!(name_eq(&e.acts[1].uid.ty, &name("Action")));
    }
    assert!(name_eq(&envs[1].reqty.resource, &name("Color")));
    let empty = Schema {
        ets: Vec::new(),
        acts: Vec::new(),
    };
    assert!(environments(&empty).is_empty());
}

fn err_of(r: Result<(), Name>) -> Option<Vec<u8>> {
    match r {
        Ok(()) => None,
        Err(n) => Some(n.id.to_vec()),
    }
}

#[test]
fn check_entities_names() {
    let sc = schema();
    let ck = |x: &Expr| err_of(check_entities(&sc, x));
    assert_eq!(ck(&lit(uid("User", "alice"))), None);
    assert_eq!(ck(&lit(uid("Color", "red"))), None);
    assert_eq!(ck(&lit(uid("Color", "blue"))), Some(s("Color")));
    assert_eq!(ck(&lit(uid("Action", "view"))), None);
    assert_eq!(ck(&lit(uid("Action", "delete"))), Some(s("Action")));
    assert_eq!(ck(&lit(uid("Group", "g"))), Some(s("Group")));
    let is = |ety: &str, x: Expr| Expr::UnaryApp(UnaryOp::Is(name(ety)), bx(x));
    assert_eq!(ck(&is("User", Expr::Var(RequestVar::Principal))), None);
    assert_eq!(ck(&is("Action", Expr::Var(RequestVar::Action))), None);
    assert_eq!(
        ck(&is("Group", Expr::Var(RequestVar::Principal))),
        Some(s("Group"))
    );
    assert_eq!(ck(&is("User", lit(uid("Group", "g")))), Some(s("Group")));
    // The first error in evaluation order: left before right, elements in order.
    let and = Expr::And(bx(lit(uid("A", "a"))), bx(lit(uid("B", "b"))));
    assert_eq!(ck(&and), Some(s("A")));
    let set = Expr::Set(vec![
        lit(uid("User", "u")),
        lit(uid("C", "c")),
        lit(uid("D", "d")),
    ]);
    assert_eq!(ck(&set), Some(s("C")));
    let rec = Expr::Record(vec![
        (s("x"), Expr::Var(RequestVar::Context)),
        (s("y"), lit(uid("E", "e"))),
    ]);
    assert_eq!(ck(&rec), Some(s("E")));
    let ite = Expr::Ite(
        bx(Expr::Lit(Prim::Bool(true))),
        bx(Expr::Var(RequestVar::Resource)),
        bx(lit(uid("F", "f"))),
    );
    assert_eq!(ck(&ite), Some(s("F")));
    let get = Expr::GetAttr(bx(Expr::HasAttr(bx(lit(uid("G", "g"))), s("a"))), s("a"));
    assert_eq!(ck(&get), Some(s("G")));
    let call = Expr::Call(
        ExtFun::Decimal,
        vec![Expr::Lit(Prim::Str(Rc::new(s("1.0"))))],
    );
    assert_eq!(ck(&call), None);
    let bin = Expr::BinaryApp(
        BinaryOp::Mem,
        bx(Expr::Var(RequestVar::Principal)),
        bx(lit(uid("H", "h"))),
    );
    assert_eq!(ck(&bin), Some(s("H")));
}
