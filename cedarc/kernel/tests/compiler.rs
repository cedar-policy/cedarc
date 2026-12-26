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

//! The helpers of the expression compiler on hand-built merged typings in two
//! environments.

use cedarc_kernel::bytecode::*;
use cedarc_kernel::compiler::*;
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

fn typed(ty: CedarType, safe: bool) -> Ann {
    Ann::Typed(std::rc::Rc::new(Slim {
        ty,
        safe,
        reads: None,
        guards: Vec::new(),
    }))
}

fn int2() -> Vec<Ann> {
    vec![typed(CedarType::Int, true), typed(CedarType::Int, true)]
}

fn bool2() -> Vec<Ann> {
    vec![typed(CedarType::Bool(BoolType::AnyBool), true), Ann::Dead]
}

/// `principal.a`, typed `Int` in both environments.
fn pa() -> MTypedExpr {
    let p = MTypedExpr::Var(
        RequestVar::Principal,
        vec![typed(CedarType::Entity(name("User")), true), Ann::Dead],
    );
    MTypedExpr::GetAttr(Box::new(p), s("a"), int2())
}

/// `principal.a == principal.a`.
fn eq_pa() -> MTypedExpr {
    MTypedExpr::BinaryApp(BinaryOp::Eq, Box::new(pa()), Box::new(pa()), bool2())
}

fn is_instr(i: &Instr, f: fn(&Instr) -> bool) -> bool {
    f(i)
}

#[test]
fn intern_lit_reuses_equal_literals() {
    let c = Ctx { lits: Vec::new() };
    let (c, i) = intern_lit(c, Lit::Str(s("x")));
    let (c, j) = intern_lit(c, Lit::Str(s("y")));
    let (c, k) = intern_lit(c, Lit::Str(s("x")));
    assert_eq!((i, j, k, c.lits.len()), (0, 1, 0, 2));
}

#[test]
fn ext_op_of_and_folds() {
    match ext_op_of(&ExtFun::IsInRange, 3) {
        Some(v) => assert!(v.len() == 1 && matches!(v[0], Instr::Ext(ExtOp::IsInRange(3)))),
        None => panic!(),
    }
    assert!(ext_op_of(&ExtFun::Decimal, 1).is_none());
    assert!(ext_op_of(&ExtFun::Ip, 1).is_none());
    let c = Ctx { lits: Vec::new() };
    assert!(matches!(
        fold_parsed(c, None),
        Err(cedarc_kernel::err::CompileErr::InvalidDecimal)
    ));
    let c = Ctx { lits: Vec::new() };
    match fold_parsed_dur(c, Some(5)) {
        Ok((_, v)) => assert!(matches!(v[0], Instr::PushNum(NumKind::Duration, 5))),
        Err(_) => panic!(),
    }
}

#[test]
fn hints() {
    let rty = CedarType::Record(Rc::new(vec![
        Field {
            attr: s("a"),
            required: true,
            ty: CedarType::Int,
        },
        Field {
            attr: s("b"),
            required: false,
            ty: CedarType::Str,
        },
    ]));
    assert!(matches!(hint_of_type(&s("b"), &rty), AttrHint::Pos(1)));
    assert!(matches!(hint_of_type(&s("c"), &rty), AttrHint::None));
    // The first typed annotation of `principal` is `User`; the dead one is skipped.
    let p = MTypedExpr::Var(
        RequestVar::Principal,
        vec![Ann::Dead, typed(CedarType::Entity(name("User")), true)],
    );
    match attr_hint(&p, &s("a")) {
        AttrHint::Ety(n) => assert!(name_eq(&n, &name("User"))),
        _ => panic!(),
    }
}

#[test]
fn decided_booleans() {
    let tt = vec![typed(CedarType::Bool(BoolType::TT), true), Ann::Dead];
    let m = MTypedExpr::Var(RequestVar::Context, tt);
    assert_eq!(fold_b(&m), Some(true));
    assert!(is_true(&m) && !is_false(&m));
    // Unsafe in one environment: not decided.
    let m = MTypedExpr::Var(
        RequestVar::Context,
        vec![typed(CedarType::Bool(BoolType::FF), false)],
    );
    assert_eq!(fold_b(&m), None);
    // Dead everywhere: both, and `foldB` answers `true` first.
    let m = MTypedExpr::Var(RequestVar::Context, vec![Ann::Dead, Ann::Dead]);
    assert!(dead_everywhere(&m));
    assert_eq!(fold_b(&m), Some(true));
    assert!(is_false(&MTypedExpr::Lit(
        Prim::Bool(false),
        vec![Ann::Error]
    )));
    assert!(!is_true(&MTypedExpr::Lit(
        Prim::Bool(false),
        vec![Ann::Error]
    )));
}

#[test]
fn shared_subexpressions() {
    let m = eq_pa();
    let e = untyped(&pa());
    assert_eq!(occ_e(&e, &untyped(&m)).ok(), Some(2));
    assert_eq!(left_path_len(&m).ok(), Some(2));
    assert!(matches!(
        left_at(&m, 1),
        Some(MTypedExpr::Var(RequestVar::Principal, _))
    ));
    assert!(left_at(&m, 2).is_none());
    // `principal.a` occurs twice and is worth sharing; `principal` is not worth it.
    assert_eq!(cands(&Vec::new(), &m).ok(), Some(vec![0]));
    // Once shared, nothing on the path is a candidate, and `lookupM` finds it at depth 0.
    let ctx = vec![Shared {
        e: Rc::new(untyped(&pa())),
        depth: 0,
    }];
    assert_eq!(cands(&ctx, &m).ok(), Some(Vec::new()));
    assert_eq!(lookup_m(&ctx, &pa()), Some(0));
    let ctx = shift(&ctx).ok().unwrap();
    assert_eq!(lookup_s_m(&ctx, &pa()), Some(1));
    assert_eq!(lookup_m(&Vec::new(), &pa()), None);
}

/// `occ_c`, `mexpr_eq` and `expr_mexpr_eq` agree with `occ_e` and `expr_eq` on the
/// `MTypedExpr.untyped`s, whatever the annotations.
#[test]
fn occurrences_on_mexpr() {
    let pa_other = {
        let p = MTypedExpr::Var(RequestVar::Principal, vec![Ann::Dead, Ann::Error]);
        MTypedExpr::GetAttr(Box::new(p), s("a"), bool2())
    };
    let set = MTypedExpr::Set(vec![pa(), int(1), pa_other], int2());
    let rec = MTypedExpr::Record(
        vec![(s("x"), eq_pa()), (s("y"), set), (s("z"), pa())],
        int2(),
    );
    let call = MTypedExpr::Call(ExtFun::Decimal, vec![rec, int(1), pa()], bool2());
    let ite = MTypedExpr::Ite(
        Box::new(pb("c")),
        Box::new(call),
        Box::new(MTypedExpr::Set(Vec::new(), int2())),
        int2(),
    );
    let m = MTypedExpr::BinaryApp(BinaryOp::Add, Box::new(ite), Box::new(pa()), int2());
    let subs = [
        pa(),
        int(1),
        int(2),
        eq_pa(),
        pb("c"),
        pb("d"),
        MTypedExpr::Set(Vec::new(), bool2()),
        MTypedExpr::Var(RequestVar::Principal, int2()),
        MTypedExpr::Var(RequestVar::Resource, int2()),
        MTypedExpr::Record(vec![(s("x"), eq_pa())], int2()),
        cedarc_kernel::restrict::clone_mexpr(&m),
    ];
    let em = untyped(&m);
    for x in subs.iter() {
        let ex = untyped(x);
        let n = occ_e(&ex, &em).ok().unwrap();
        for k in 0..3 {
            assert_eq!(occ_c(x, k, &m), (k + n).min(2));
        }
        assert_eq!(occ_ge2(x, &m), n >= 2);
        for y in subs.iter() {
            assert_eq!(mexpr_eq(x, y), expr_eq(&ex, &untyped(y)));
            assert_eq!(expr_mexpr_eq(&ex, y), expr_eq(&ex, &untyped(y)));
        }
    }
    assert_eq!(occ_e(&untyped(&pa()), &em).ok(), Some(7));
    assert_eq!(occ_e(&untyped(&int(1)), &em).ok(), Some(2));
}

#[test]
fn jumping_code() {
    let code = vec![Slot::Ins(Instr::Not), Slot::Jf, Slot::Jt];
    let v = fill(7, &code);
    assert!(is_instr(&v[0], |i| matches!(i, Instr::Not)));
    assert!(is_instr(&v[1], |i| matches!(i, Instr::JmpIfFalse(7))));
    assert!(is_instr(&v[2], |i| matches!(i, Instr::JmpIfTrue(7))));
    let lit = |b| {
        MTypedExpr::Lit(
            Prim::Bool(b),
            vec![Ann::Dead, typed(CedarType::Bool(BoolType::AnyBool), true)],
        )
    };
    let ctx_v = |v| {
        MTypedExpr::Var(
            RequestVar::Context,
            vec![typed(CedarType::Bool(BoolType::AnyBool), true), v],
        )
    };
    let and = MTypedExpr::And(
        Box::new(ctx_v(Ann::Dead)),
        Box::new(ctx_v(Ann::Error)),
        bool2(),
    );
    assert_eq!(splits(&Vec::new(), &and).ok(), Some(true));
    // `true && b` is not taken apart: it compiles to the code of `b`.
    let and_t = MTypedExpr::And(Box::new(lit(true)), Box::new(ctx_v(Ann::Dead)), bool2());
    assert_eq!(splits(&Vec::new(), &and_t).ok(), Some(false));
    // A node with a candidate is not taken apart.
    let and_s = MTypedExpr::And(Box::new(eq_pa()), Box::new(ctx_v(Ann::Dead)), bool2());
    assert_eq!(cands(&Vec::new(), &and_s).ok(), Some(vec![1]));
    assert_eq!(splits(&Vec::new(), &and_s).ok(), Some(false));
    assert!(matches!(
        binary_instr(&BinaryOp::ContainsAny),
        Instr::ContainsAny
    ));
    assert!(matches!(unary_instr(&UnaryOp::IsEmpty), Instr::IsEmpty));
}

/// The instructions the tests below produce, as text.
fn show(v: &[Instr]) -> String {
    let mut out = Vec::new();
    for i in v {
        out.push(match i {
            Instr::LoadVar(RequestVar::Principal) => "load principal".to_string(),
            Instr::LoadVar(_) => "load".to_string(),
            Instr::GetAttr(a, AttrHint::Ety(n)) => format!(
                "get {} @{}",
                String::from_utf8_lossy(a),
                String::from_utf8_lossy(&n.id)
            ),
            Instr::GetAttr(a, _) => format!("get {}", String::from_utf8_lossy(a)),
            Instr::Dup(k) => format!("dup {k}"),
            Instr::Eq => "eq".to_string(),
            Instr::Nip => "nip".to_string(),
            Instr::PushInt(n) => format!("int {n}"),
            Instr::PushBool(b) => format!("bool {b}"),
            Instr::PushStr(r) => format!("str {r}"),
            Instr::PushNum(NumKind::Decimal, d) => format!("decimal {d}"),
            Instr::Jmp(l) => format!("jmp {l}"),
            Instr::JmpIfFalse(l) => format!("jf {l}"),
            Instr::JmpIfTrue(l) => format!("jt {l}"),
            Instr::MkSet(n) => format!("set {n}"),
            Instr::Raise(_) => "raise".to_string(),
            _ => "?".to_string(),
        });
    }
    out.join("; ")
}

fn code(m: &MTypedExpr) -> String {
    match compile_expr_acc(Vec::new(), 0, m, Vec::new()) {
        Ok((_, v)) => show(&v),
        Err(_) => "error".to_string(),
    }
}

/// `principal.x`, typed `Bool` and not decided in both environments.
fn pb(x: &str) -> MTypedExpr {
    let p = MTypedExpr::Var(
        RequestVar::Principal,
        vec![typed(CedarType::Entity(name("User")), true), Ann::Dead],
    );
    MTypedExpr::GetAttr(Box::new(p), s(x), bool2())
}

fn int(n: i64) -> MTypedExpr {
    MTypedExpr::Lit(Prim::Int(n), int2())
}

#[test]
fn compile_shared_and_binary() {
    // `principal.a` is computed once, kept below the operands, and dropped by `nip`.
    assert_eq!(
        code(&eq_pa()),
        "load principal; get a @User; dup 0; dup 1; eq; nip"
    );
    // A dead node raises.
    assert_eq!(
        code(&MTypedExpr::Var(
            RequestVar::Context,
            vec![Ann::Dead, Ann::Dead]
        )),
        "raise"
    );
}

#[test]
fn compile_control_flow() {
    let ite = MTypedExpr::Ite(
        Box::new(pb("b")),
        Box::new(int(1)),
        Box::new(int(2)),
        int2(),
    );
    assert_eq!(
        code(&ite),
        "load principal; get b @User; jf 5; int 1; jmp 6; int 2"
    );
    let and = MTypedExpr::And(Box::new(pb("b")), Box::new(pb("c")), bool2());
    assert_eq!(
        code(&and),
        "load principal; get b @User; jf 6; load principal; get c @User; jmp 7; bool false"
    );
    let or = MTypedExpr::Or(Box::new(pb("b")), Box::new(pb("c")), bool2());
    assert_eq!(
        code(&or),
        "load principal; get b @User; jt 6; load principal; get c @User; jmp 7; bool true"
    );
    // The condition `b && c` is taken apart: both sides jump to the `else` branch.
    let ite2 = MTypedExpr::Ite(Box::new(and), Box::new(int(1)), Box::new(int(2)), int2());
    assert_eq!(
        code(&ite2),
        "load principal; get b @User; jf 8; load principal; get c @User; jf 8; int 1; jmp 9; int 2"
    );
    // `if true then 1 else 2` is the code of `1`.
    let t = MTypedExpr::Lit(
        Prim::Bool(true),
        vec![typed(CedarType::Bool(BoolType::TT), true), Ann::Dead],
    );
    let ite3 = MTypedExpr::Ite(Box::new(t), Box::new(int(1)), Box::new(int(2)), int2());
    assert_eq!(code(&ite3), "int 1");
}

#[test]
fn compile_lists_and_literals() {
    let str_lit = |x: &str| {
        MTypedExpr::Lit(
            Prim::Str(Rc::new(s(x))),
            vec![typed(CedarType::Str, true), Ann::Dead],
        )
    };
    let set = MTypedExpr::Set(vec![str_lit("x"), str_lit("y"), str_lit("x")], int2());
    match compile_expr_acc(vec![Lit::Str(s("y"))], 3, &set, Vec::new()) {
        Ok((lits, v)) => {
            assert_eq!(lits.len(), 2);
            assert_eq!(show(&v), "str 1; str 0; str 1; set 3");
        }
        Err(_) => panic!(),
    }
    let dec = MTypedExpr::Call(ExtFun::Decimal, vec![str_lit("1.0")], int2());
    assert_eq!(code(&dec), "decimal 10000");
    let bad = MTypedExpr::Call(ExtFun::Decimal, vec![pb("s")], int2());
    assert!(matches!(
        compile_expr_acc(Vec::new(), 0, &bad, Vec::new()),
        Err(cedarc_kernel::err::CompileErr::CtorNeedsLiteral)
    ));
    let (lits, r) = intern_lit_a(vec![Lit::Str(s("x"))], Lit::Str(s("x")));
    assert_eq!((lits.len(), r), (1, 0));
}
