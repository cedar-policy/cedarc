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

//! `atype_all` on the constructors beyond literals, variables and `getAttr` (`||`, unary and binary applications, `has`,
//! the `has` chain, sets, records, calls), in two environments: in `e1` the context has an
//! optional record `a` with an optional `b`; in `e2` the context is empty.

use cedarc_kernel::classes::*;
use cedarc_kernel::eq::*;
use cedarc_kernel::types::*;
use cedarc_kernel::typing::*;
use cedarc_kernel::validate::*;
use cedarc_kernel::walk::*;
use cedarc_kernel::walk_c::*;
use std::rc::Rc;

#[path = "support/mcmp.rs"]
mod mcmp;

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

fn env(ctx: Vec<Field>) -> Env {
    let user = StdEntry {
        ancestors: Vec::new(),
        attrs: Vec::new(),
        tags: None,
    };
    Env {
        ets: Rc::new(vec![EtsEntry {
            ty: name("User"),
            entry: Entry::Standard(user),
        }]),
        acts: Rc::new(vec![ActsEntry {
            uid: uid("Action", "r"),
            entry: ActEntry {
                applies_to_principal: vec![name("User")],
                applies_to_resource: vec![name("User")],
                ancestors: Vec::new(),
                context: Vec::new(),
            },
        }]),
        reqty: Rc::new(RequestType {
            principal: name("User"),
            action: uid("Action", "r"),
            resource: name("User"),
            context: Rc::new(ctx),
        }),
    }
}

fn envs() -> Vec<Env> {
    let a = CedarType::Record(Rc::new(vec![field("b", false, CedarType::Int)]));
    vec![env(vec![field("a", false, a)]), env(Vec::new())]
}

fn cl(x: &Expr) -> Expr {
    cedarc_kernel::clone::clone_expr(x)
}

fn live(x: &Expr) -> Vec<In> {
    vec![In::Live(cl(x), Vec::new()), In::Live(cl(x), Vec::new())]
}

fn int(i: i64) -> Expr {
    Expr::Lit(Prim::Int(i))
}

fn str_(x: &str) -> Expr {
    Expr::Lit(Prim::Str(Rc::new(s(x))))
}

fn bool_(b: bool) -> Expr {
    Expr::Lit(Prim::Bool(b))
}

fn ctx() -> Expr {
    Expr::Var(Var::Context)
}

fn run(x: &Expr) -> (MTypedExpr, Vec<Out>) {
    let e = envs();
    atype_all(cl(x), &e, &live(x))
}

fn ty_of(o: &Out) -> Option<CedarType> {
    match o {
        Out::Typed(sl, _, _) => Some(cedarc_kernel::clone::clone_cty(&sl.ty)),
        _ => None,
    }
}

fn has_ty(o: &Out, t: &CedarType) -> bool {
    match ty_of(o) {
        Some(u) => cty_eq(&u, t),
        None => false,
    }
}

fn is_err(o: &Out) -> bool {
    matches!(o, Out::Error)
}

fn ann_typed(a: &Ann) -> bool {
    matches!(a, Ann::Typed(_))
}

#[test]
fn or_unary_binary() {
    // `true || 1`: the right operand is dead in both environments (`ttIn`).
    let x = Expr::Or(Rc::new(bool_(true)), Rc::new(int(1)));
    let (m, rs) = run(&x);
    assert!(
        has_ty(&rs[0], &CedarType::Bool(BoolType::TT))
            && has_ty(&rs[1], &CedarType::Bool(BoolType::TT))
    );
    match &m {
        MTypedExpr::Or(_, b, anns) => {
            assert_eq!(anns.len(), 2);
            match &**b {
                MTypedExpr::Lit(_, banns) => assert!(banns.iter().all(|a| matches!(a, Ann::Dead))),
                _ => panic!(),
            }
        }
        _ => panic!(),
    }
    // `false || 1`: an error (the right operand is not a boolean).
    let (_, rs) = run(&Expr::Or(Rc::new(bool_(false)), Rc::new(int(1))));
    assert!(is_err(&rs[0]) && is_err(&rs[1]));
    // `!false` is `tt`; `-"a"` is an error.
    let (_, rs) = run(&Expr::UnaryApp(UnaryOp::Not, Rc::new(bool_(false))));
    assert!(has_ty(&rs[0], &CedarType::Bool(BoolType::TT)));
    let (_, rs) = run(&Expr::UnaryApp(UnaryOp::Neg, Rc::new(str_("a"))));
    assert!(is_err(&rs[0]));
    // `1 == 1` is `tt` (two equal literals), `1 + 2` is `int`, `1 + "a"` an error.
    let (m, rs) = run(&Expr::BinaryApp(
        BinaryOp::Eq,
        Rc::new(int(1)),
        Rc::new(int(1)),
    ));
    assert!(has_ty(&rs[1], &CedarType::Bool(BoolType::TT)));
    assert!(matches!(m, MTypedExpr::BinaryApp(BinaryOp::Eq, _, _, _)));
    let (_, rs) = run(&Expr::BinaryApp(
        BinaryOp::Add,
        Rc::new(int(1)),
        Rc::new(int(2)),
    ));
    assert!(has_ty(&rs[0], &CedarType::Int));
    let (_, rs) = run(&Expr::BinaryApp(
        BinaryOp::Add,
        Rc::new(int(1)),
        Rc::new(str_("a")),
    ));
    assert!(is_err(&rs[0]));
}

#[test]
fn has_attr_per_environment() {
    // `context has a`: `anyBool` where `a` is optional, `ff` where the context has no `a`.
    let (_, rs) = run(&Expr::HasAttr(Rc::new(ctx()), s("a")));
    assert!(has_ty(&rs[0], &CedarType::Bool(BoolType::AnyBool)));
    assert!(has_ty(&rs[1], &CedarType::Bool(BoolType::FF)));
    // `context has a.b`: the same split.
    let x = Expr::ExtHasAttr(Rc::new(ctx()), s("a"), vec![s("b")]);
    let (m, rs) = run(&x);
    assert!(has_ty(&rs[0], &CedarType::Bool(BoolType::AnyBool)));
    assert!(has_ty(&rs[1], &CedarType::Bool(BoolType::FF)));
    assert!(matches!(m, MTypedExpr::ExtHasAttr(_, _, _, _)));
    // `context has a && context.a has b`: in `e2` the right operand is dead.
    let a = Expr::GetAttr(Rc::new(ctx()), s("a"));
    let x = Expr::And(
        Rc::new(Expr::HasAttr(Rc::new(ctx()), s("a"))),
        Rc::new(Expr::HasAttr(Rc::new(a), s("b"))),
    );
    let (m, rs) = run(&x);
    assert!(has_ty(&rs[0], &CedarType::Bool(BoolType::AnyBool)));
    assert!(has_ty(&rs[1], &CedarType::Bool(BoolType::FF)));
    match &m {
        MTypedExpr::And(_, b, _) => match &**b {
            MTypedExpr::HasAttr(_, _, banns) => {
                assert!(ann_typed(&banns[0]));
                assert!(matches!(banns[1], Ann::Dead));
            }
            _ => panic!(),
        },
        _ => panic!(),
    }
}

#[test]
fn sets_records_calls() {
    let set_int = CedarType::Set(Box::new(CedarType::Int));
    let (m, rs) = run(&Expr::Set(vec![int(1), int(2), int(3)]));
    assert!(has_ty(&rs[0], &set_int) && has_ty(&rs[1], &set_int));
    match &m {
        MTypedExpr::Set(ms, anns) => {
            assert_eq!(ms.len(), 3);
            assert_eq!(anns.len(), 2);
            assert!(ms.iter().all(|k| match k {
                MTypedExpr::Lit(_, a) => a.len() == 2 && a.iter().all(ann_typed),
                _ => false,
            }));
        }
        _ => panic!(),
    }
    // No least upper bound, the empty set, and an element that is an error.
    assert!(is_err(&run(&Expr::Set(vec![int(1), str_("a")])).1[0]));
    assert!(is_err(&run(&Expr::Set(Vec::new())).1[0]));
    let bad = Expr::UnaryApp(UnaryOp::Neg, Rc::new(str_("a")));
    assert!(is_err(&run(&Expr::Set(vec![int(1), bad])).1[1]));
    // A record literal: the record type is sorted by attribute.
    let x = Expr::Record(vec![(s("b"), int(1)), (s("a"), str_("x"))]);
    let (m, rs) = run(&x);
    let rty = CedarType::Record(Rc::new(vec![
        field("a", true, CedarType::Str),
        field("b", true, CedarType::Int),
    ]));
    assert!(has_ty(&rs[0], &rty) && has_ty(&rs[1], &rty));
    match (&m, &rs[0]) {
        (MTypedExpr::Record(ms, _), Out::Typed(_, Expr::Record(es), _)) => {
            assert!(bytes_eq(&ms[0].0, &s("b")) && bytes_eq(&ms[1].0, &s("a")));
            assert!(bytes_eq(&es[0].0, &s("b")));
        }
        _ => panic!(),
    }
    let (_, rs) = run(&Expr::Record(Vec::new()));
    assert!(has_ty(&rs[0], &CedarType::Record(Rc::new(Vec::new()))));
    // Calls: `decimal("1.0") < decimal("2.0")`, a constructor that does not parse, and a
    // method on the wrong argument type.
    let dec = |v: &str| Expr::Call(ExtFun::Decimal, vec![str_(v)]);
    let (m, rs) = run(&Expr::Call(ExtFun::LessThan, vec![dec("1.0"), dec("2.0")]));
    assert!(has_ty(&rs[0], &CedarType::Bool(BoolType::AnyBool)));
    match &m {
        MTypedExpr::Call(ExtFun::LessThan, ms, _) => assert_eq!(ms.len(), 2),
        _ => panic!(),
    }
    match &rs[1] {
        Out::Typed(sl, _, _) => assert!(sl.safe),
        _ => panic!(),
    }
    assert!(is_err(&run(&dec("x")).1[0]));
    assert!(is_err(
        &run(&Expr::Call(ExtFun::IsIpv4, vec![dec("1.0")])).1[0]
    ));
}

#[test]
fn dead_environment() {
    let e = envs();
    let x = Expr::Set(vec![
        Expr::Record(vec![(s("a"), int(1))]),
        Expr::Record(vec![(s("a"), int(2))]),
    ]);
    let sts = vec![In::Live(cl(&x), Vec::new()), In::Dead];
    let (m, rs) = atype_all(cl(&x), &e, &sts);
    assert!(matches!(rs[1], Out::Dead));
    assert!(has_ty(
        &rs[0],
        &CedarType::Set(Box::new(CedarType::Record(Rc::new(vec![field(
            "a",
            true,
            CedarType::Int
        )]))))
    ));
    match &m {
        MTypedExpr::Set(ms, anns) => {
            assert!(matches!(anns[1], Ann::Dead));
            match &ms[1] {
                MTypedExpr::Record(fs, a) => {
                    assert!(matches!(a[1], Ann::Dead) && ann_typed(&a[0]));
                    match &fs[0].1 {
                        MTypedExpr::Lit(_, la) => assert!(matches!(la[1], Ann::Dead)),
                        _ => panic!(),
                    }
                }
                _ => panic!(),
            }
        }
        _ => panic!(),
    }
}

// `atype_all_c` against `atype_all` on a schema with three actions, three principal and two
// resource types (7 environments).

fn std_entry(attrs: Vec<Field>) -> EtsEntry {
    EtsEntry {
        ty: name("T"),
        entry: Entry::Standard(StdEntry {
            ancestors: Vec::new(),
            attrs,
            tags: None,
        }),
    }
}

fn ety(id: &str, attrs: Vec<Field>) -> EtsEntry {
    let mut e = std_entry(attrs);
    e.ty = name(id);
    e
}

fn action(eid: &str, ps: &[&str], rs: &[&str], context: Vec<Field>) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: ps.iter().map(|p| name(p)).collect(),
            applies_to_resource: rs.iter().map(|r| name(r)).collect(),
            ancestors: Vec::new(),
            context,
        },
    }
}

fn schema7() -> Schema {
    let str_f = |a: &str| field(a, true, CedarType::Str);
    let n_ctx = || vec![field("n", true, CedarType::Int)];
    Schema {
        ets: vec![
            ety(
                "User",
                vec![str_f("name"), field("level", true, CedarType::Int)],
            ),
            ety("Admin", vec![str_f("name")]),
            ety(
                "Doc",
                vec![
                    str_f("title"),
                    field("owner", true, CedarType::Entity(name("User"))),
                ],
            ),
            ety("Folder", vec![str_f("title")]),
        ],
        acts: vec![
            action("view", &["User", "Admin"], &["Doc", "Folder"], n_ctx()),
            action("edit", &["User"], &["Doc"], Vec::new()),
            action("list", &["User", "Admin"], &["Folder"], n_ctx()),
        ],
    }
}

fn var(v: Var) -> Rc<Expr> {
    Rc::new(Expr::Var(v))
}

fn get(x: Rc<Expr>, a: &str) -> Rc<Expr> {
    Rc::new(Expr::GetAttr(x, s(a)))
}

fn has(x: Rc<Expr>, a: &str) -> Rc<Expr> {
    Rc::new(Expr::HasAttr(x, s(a)))
}

fn bin(op: BinaryOp, a: Rc<Expr>, b: Rc<Expr>) -> Expr {
    Expr::BinaryApp(op, a, b)
}

fn rc(x: Expr) -> Rc<Expr> {
    Rc::new(x)
}

fn conds() -> Vec<Expr> {
    let p = || var(Var::Principal);
    let r = || var(Var::Resource);
    let c = || var(Var::Context);
    let a = || var(Var::Action);
    let sx = |x: &str| rc(str_(x));
    vec![
        // getAttr and has on the principal only
        Expr::And(
            has(p(), "name"),
            rc(bin(BinaryOp::Eq, get(p(), "name"), sx("x"))),
        ),
        // attribute that exists for some principal types only
        bin(BinaryOp::Less, get(p(), "level"), rc(int(3))),
        // `if`, with the context read under `has`
        Expr::Ite(
            has(c(), "n"),
            rc(bin(BinaryOp::Less, get(c(), "n"), rc(int(1)))),
            rc(bool_(true)),
        ),
        // the action decides which branch is live
        Expr::And(
            rc(bin(
                BinaryOp::Eq,
                a(),
                rc(Expr::Lit(Prim::Uid(uid("Action", "view")))),
            )),
            rc(bin(BinaryOp::Less, get(c(), "n"), rc(int(2)))),
        ),
        // `||` over resource and principal
        Expr::Or(
            rc(bin(BinaryOp::Eq, get(r(), "title"), sx("t"))),
            rc(bin(BinaryOp::Eq, get(p(), "name"), sx("y"))),
        ),
        // `in` and `==` between variables
        Expr::And(
            rc(bin(BinaryOp::Mem, p(), r())),
            rc(bin(BinaryOp::Eq, p(), r())),
        ),
        // set and record literals
        bin(
            BinaryOp::Contains,
            rc(Expr::Set(vec![
                Expr::GetAttr(p(), s("name")),
                Expr::GetAttr(r(), s("title")),
            ])),
            sx("x"),
        ),
        bin(
            BinaryOp::Eq,
            get(
                rc(Expr::Record(vec![
                    (s("a"), Expr::GetAttr(p(), s("name"))),
                    (s("b"), int(1)),
                ])),
                "a",
            ),
            sx("x"),
        ),
        // getAttr on an attribute of the resource's owner (a `Folder` has no `owner`)
        bin(BinaryOp::Eq, get(get(r(), "owner"), "name"), sx("x")),
        // `is`, `!`, a call without variables
        Expr::And(
            rc(Expr::UnaryApp(
                UnaryOp::Not,
                rc(Expr::UnaryApp(UnaryOp::Is(name("User")), p())),
            )),
            rc(Expr::Call(
                ExtFun::IsIpv4,
                vec![Expr::Call(ExtFun::Ip, vec![str_("1.2.3.4")])],
            )),
        ),
        // no variable at all
        bool_(false),
    ]
}

fn pol(cond: Expr) -> Policy {
    Policy {
        id: s("p"),
        effect: Effect::Permit,
        principal_scope: Scope::Any,
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: Scope::Any,
        condition: vec![Condition {
            kind: ConditionKind::When,
            body: cond,
        }],
    }
}

#[test]
fn canon_matches_the_definition() {
    let envs = environments(&schema7());
    assert_eq!(envs.len(), 7);
    let canon = canon_of_envs(&envs);
    assert_eq!(canon.len(), 16);
    for code in 0..16usize {
        for i in 0..envs.len() {
            let agree = |j: usize| {
                let (a, b) = (&envs[i].reqty, &envs[j].reqty);
                (code & 1 == 0 || name_eq(&a.principal, &b.principal))
                    && (code & 2 == 0 || uid_eq(&a.action, &b.action))
                    && (code & 4 == 0 || name_eq(&a.resource, &b.resource))
                    && (code & 8 == 0 || fields_eq(&a.context, &b.context))
            };
            let first = (0..envs.len()).find(|&j| agree(j)).unwrap();
            assert_eq!(canon[code][i], first, "code {code} env {i}");
        }
    }
}

#[test]
fn class_walk_equals_atype_all() {
    let sc = schema7();
    let envs = environments(&sc);
    let canon = canon_of_envs(&envs);
    for (k, cond) in conds().into_iter().enumerate() {
        let p = pol(cond);
        let (m, rs) = type_all_in(&p, &envs);
        let (mc, rsc, mem) = type_all_in_c(&p, &envs, &canon);
        assert!(mcmp::m_eq(&m, &mc), "policy {k}: annotations differ");
        assert_eq!(mem.len(), envs.len());
        for e in 0..envs.len() {
            assert!(
                mcmp::out_eq(&rs[e], &rsc[mem[e]]),
                "policy {k} env {e}: root result differs"
            );
        }
        let x = cedarc_kernel::policy::policy_to_expr(&p);
        let (vt, vs) = (vtree_of(&x), vars_of(&x));
        assert_eq!(
            vs_code(&vt.vs),
            vs_code(&vs),
            "policy {k}: vtree_of and vars_of differ"
        );
    }
}

#[test]
fn class_count_follows_the_variables() {
    let sc = schema7();
    let envs = environments(&sc);
    let canon = canon_of_envs(&envs);
    let classes = |c: Expr| type_all_in_c(&pol(c), &envs, &canon).1.len();
    // principal only: User, Admin
    assert_eq!(classes(conds().remove(0)), 2);
    // no variable
    assert_eq!(classes(bool_(false)), 1);
    // principal and resource: (User, Admin) x (Doc, Folder), without (Admin, Doc)
    assert_eq!(classes(conds().remove(5)), 4);
    // the action decides everything
    assert_eq!(classes(conds().remove(3)), 3);
}

fn err_str(e: &cedarc_kernel::err::Err) -> String {
    use cedarc_kernel::err::Err;
    match e {
        Err::NotBoolean(p, e) => format!("not boolean {p} {e}"),
        Err::TypeError(p, e) => format!("type error {p} {e}"),
        _ => "other".to_string(),
    }
}

#[test]
fn merged_in_c_equals_merged_in() {
    let sc = schema7();
    let envs = environments(&sc);
    let canon = canon_of_envs(&envs);
    for (k, cond) in conds().into_iter().enumerate() {
        let p = pol(cond);
        match (merged_in(k, &p, &envs), merged_in_c(k, &p, &envs, &canon)) {
            (Ok(a), Ok(b)) => assert!(mcmp::m_eq(&a, &b), "policy {k}"),
            (Err(a), Err(b)) => assert_eq!(err_str(&a), err_str(&b), "policy {k}"),
            _ => panic!("policy {k}: one accepts and the other rejects"),
        }
    }
}

#[test]
fn walk_on_all_entries() {
    // The walk on a table with one entry per environment: the class results are expanded back
    // to every entry.
    let sc = schema7();
    let envs = environments(&sc);
    let canon = canon_of_envs(&envs);
    let x = conds().remove(0);
    let vt = vtree_of(&x);
    let n = envs.len();
    let idx: Vec<usize> = (0..n).collect();
    let sts = (0..n)
        .map(|_| In::Live(cl(&x), Vec::new()))
        .collect::<Vec<_>>();
    let mem: Vec<usize> = (0..n).collect();
    let (mc, rsc) = atype_all_c(&x, &vt, &envs, n, &canon, &idx, sts, &mem);
    assert_eq!(rsc.len(), n);
    let sts = (0..n)
        .map(|_| In::Live(cl(&x), Vec::new()))
        .collect::<Vec<_>>();
    let (m, rs) = atype_all(cl(&x), &envs, &sts);
    assert!(mcmp::m_eq(&m, &mc));
    for e in 0..n {
        assert!(mcmp::out_eq(&rs[e], &rsc[e]));
    }
}
