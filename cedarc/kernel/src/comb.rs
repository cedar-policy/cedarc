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

//! Cedar's typechecker combinators (`Cedar/Validation/Typechecker.lean`) on slim
//! results: a node's result in one environment is its `Slim` annotation, the expression
//! of its typed expression (`TypedExpr.toExpr`) and its capabilities, not the `TypedExpr`.

use crate::caps::*;
use crate::clone::*;
use crate::eq::*;
use crate::lookup::*;
use crate::lub::*;
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The slim annotation of a `lit` or `var` typed `ty`.
pub fn leaf_slim(ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: true,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    }
}

/// `typeOfLit p env`.
pub fn type_of_lit(p: &Prim, env: &Env) -> Out {
    let ty = match p {
        Prim::Bool(b) => {
            if *b {
                CedarType::Bool(BoolType::TT)
            } else {
                CedarType::Bool(BoolType::FF)
            }
        }
        Prim::Int(_) => CedarType::Int,
        Prim::Str(_) => CedarType::Str,
        Prim::Uid(u) => {
            if valid_uid(&env.ets, u) || acts_contain(&env.acts, u) {
                CedarType::Entity(clone_name(&u.ty))
            } else {
                return Out::Error;
            }
        }
    };
    Out::Typed(Rc::new(leaf_slim(ty)), Expr::Lit(clone_prim(p)), Vec::new())
}

/// `typeOfVar v env`.
pub fn type_of_var(v: &RequestVar, env: &Env) -> Out {
    let ty = match v {
        RequestVar::Principal => CedarType::Entity(clone_name(&env.reqty.principal)),
        RequestVar::Action => CedarType::Entity(clone_name(&env.reqty.action.ty)),
        RequestVar::Resource => CedarType::Entity(clone_name(&env.reqty.resource)),
        RequestVar::Context => CedarType::Record(Rc::clone(&env.reqty.context)),
    };
    Out::Typed(Rc::new(leaf_slim(ty)), Expr::Var(clone_var(v)), Vec::new())
}

/// The slim annotation of `.ite c t e ty`.
pub fn ite_slim(s1: &Slim, s2: &Slim, s3: &Slim, ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: s1.safe && s2.safe && s3.safe,
        reads: cat_reads(&and_reads(&s1.reads, &s2.reads, &s1.guards), &s3.reads),
        guards: Vec::new(),
    }
}

/// The slim annotation of `.ite c t e ty` when `c` has type `tt`. It mirrors the
/// `tt` case of `readsT`: the else branch is a copy of `t` and has no term here,
/// so it adds nothing to `reads` or `safe`.
pub fn ite_slim_tt(s1: &Slim, s2: &Slim, ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: s1.safe && s2.safe,
        reads: and_reads(&s1.reads, &s2.reads, &s1.guards),
        guards: Vec::new(),
    }
}

/// The slim annotation of `.ite c t e ty` when `c` has type `ff`. It mirrors the
/// `ff` case of `readsT`: the then branch is a copy of `e` and has no term here,
/// so it adds nothing to `reads` or `safe`.
pub fn ite_slim_ff(s1: &Slim, s3: &Slim, ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: s1.safe && s3.safe,
        reads: cat_reads(&s1.reads, &s3.reads),
        guards: Vec::new(),
    }
}

pub fn ite_expr(a: Expr, b: Expr, c: Expr) -> Expr {
    Expr::Ite(Rc::new(a), Rc::new(b), Rc::new(c))
}

/// `typeOfIf (tx1, c1) r2 r3`, `tx1` given by its slim annotation and expression.
pub fn type_of_if(s1: &Slim, e1: Expr, c1: &Vec<Cap>, r2: Out, r3: Out) -> Out {
    match as_bool(&s1.ty) {
        Some(BoolType::TT) => match r2 {
            Out::Typed(s2, e2, c2) => Out::Typed(
                Rc::new(ite_slim_tt(s1, &s2, clone_cty(&s2.ty))),
                ite_expr(e1, clone_expr(&e2), e2),
                caps_union(c1, &c2),
            ),
            _ => Out::Error,
        },
        Some(BoolType::FF) => match r3 {
            Out::Typed(s3, e3, c3) => Out::Typed(
                Rc::new(ite_slim_ff(s1, &s3, clone_cty(&s3.ty))),
                ite_expr(e1, clone_expr(&e3), e3),
                c3,
            ),
            _ => Out::Error,
        },
        Some(BoolType::AnyBool) => match r2 {
            Out::Typed(s2, e2, c2) => match r3 {
                Out::Typed(s3, e3, c3) => match lub(&s2.ty, &s3.ty) {
                    Some(ty) => Out::Typed(
                        Rc::new(ite_slim(s1, &s2, &s3, ty)),
                        ite_expr(e1, e2, e3),
                        caps_inter(&caps_union(c1, &c2), &c3),
                    ),
                    None => Out::Error,
                },
                _ => Out::Error,
            },
            _ => Out::Error,
        },
        None => Out::Error,
    }
}

/// The slim annotation of `.and a b (.bool ty)`.
pub fn and_slim(s1: &Slim, s2: &Slim, ty: BoolType) -> Slim {
    Slim {
        ty: CedarType::Bool(ty),
        safe: s1.safe && s2.safe,
        reads: and_reads(&s1.reads, &s2.reads, &s1.guards),
        guards: append_reads(&s1.guards, &s2.guards),
    }
}

pub fn and_expr(a: Expr, b: Expr) -> Expr {
    Expr::And(Rc::new(a), Rc::new(b))
}

/// `typeOfAnd (tx1, c1) r2`.
pub fn type_of_and(s1: Rc<Slim>, e1: Expr, c1: &Vec<Cap>, r2: Out) -> Out {
    match as_bool(&s1.ty) {
        Some(BoolType::FF) => Out::Typed(s1, e1, Vec::new()),
        Some(b1) => match r2 {
            Out::Typed(s2, e2, c2) => match as_bool(&s2.ty) {
                Some(BoolType::FF) => Out::Typed(
                    Rc::new(and_slim(&s1, &s2, BoolType::FF)),
                    and_expr(e1, e2),
                    Vec::new(),
                ),
                Some(BoolType::TT) => Out::Typed(
                    Rc::new(and_slim(&s1, &s2, b1)),
                    and_expr(e1, e2),
                    caps_union(c1, &c2),
                ),
                Some(BoolType::AnyBool) => Out::Typed(
                    Rc::new(and_slim(&s1, &s2, BoolType::AnyBool)),
                    and_expr(e1, e2),
                    caps_union(c1, &c2),
                ),
                None => Out::Error,
            },
            _ => Out::Error,
        },
        None => Out::Error,
    }
}

/// The slim annotation of `.getAttr x a ty`, `x` given by `s1` and `e1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn get_attr_slim(s1: &Slim, e1: &Expr, a: &Vec<u8>, ty: CedarType) -> Slim {
    let rec = is_record_ty(&s1.ty);
    let reads = match &s1.reads {
        Some(r) => {
            if rec {
                Some(clone_reads(r))
            } else {
                let mut out = Vec::new();
                out.push(Read {
                    e: clone_expr(e1),
                    a: clone_bytes(a),
                });
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant i <= r.len(),
                    decreases r.len() - i
                ))]
                while i < r.len() {
                    out.push(clone_read(&r[i]));
                    i += 1;
                }
                Some(out)
            }
        }
        None => None,
    };
    Slim {
        ty,
        safe: rec && s1.safe,
        reads,
        guards: Vec::new(),
    }
}

/// `getAttrInRecord` followed by the typed result of `typeOfGetAttr`.
pub fn get_attr_in_record(
    s1: &Slim,
    e1: Expr,
    rty: &Vec<Field>,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
) -> Out {
    match find_field(rty, a) {
        Some(j) => {
            let f = &rty[j];
            if f.required || caps_has_attr(c, x, a) {
                let s = get_attr_slim(s1, &e1, a, clone_cty(&f.ty));
                Out::Typed(
                    Rc::new(s),
                    Expr::GetAttr(Rc::new(e1), clone_bytes(a)),
                    Vec::new(),
                )
            } else {
                Out::Error
            }
        }
        None => Out::Error,
    }
}

/// `typeOfGetAttr tx1 x a c env`.
pub fn type_of_get_attr(
    s1: &Slim,
    e1: Expr,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
    env: &Env,
) -> Out {
    match &s1.ty {
        CedarType::Record(rty) => get_attr_in_record(s1, e1, rty, x, a, c),
        CedarType::Entity(ety) => match find_ets(&env.ets, ety) {
            Some(i) => match &env.ets[i].entry {
                Entry::Standard(se) => get_attr_in_record(s1, e1, &se.attrs, x, a, c),
                Entry::Enum(_) => Out::Error,
            },
            None => Out::Error,
        },
        _ => Out::Error,
    }
}

/// `safeOp₁ op` (`CedarcSpec/Exec/Safe.lean:36`).
pub fn safe_op1(op: &UnaryOp) -> bool {
    match op {
        UnaryOp::Neg => false,
        _ => true,
    }
}

/// `safeOp₂ op` (`CedarcSpec/Exec/Safe.lean:40`).
pub fn safe_op2(op: &BinaryOp) -> bool {
    match op {
        BinaryOp::Add => false,
        BinaryOp::Sub => false,
        BinaryOp::Mul => false,
        BinaryOp::GetTag => false,
        _ => true,
    }
}

/// The slim annotation of `.unaryApp op x ty`, `x` given by `s1`.
pub fn unary_slim(op: &UnaryOp, s1: &Slim, ty: CedarType) -> Slim {
    let ok = safe_op1(op);
    Slim {
        ty,
        safe: ok && s1.safe,
        reads: opt_reads(ok, &s1.reads),
        guards: Vec::new(),
    }
}

/// `if b then r else none`.
pub fn opt_reads(b: bool, r: &Option<Vec<Read>>) -> Option<Vec<Read>> {
    if b { clone_reads_opt(r) } else { None }
}

/// The slim annotation of `.binaryApp op a b ty`, `a` and `b` given by `s1` and `s2`.
pub fn binary_slim(op: &BinaryOp, s1: &Slim, s2: &Slim, ty: CedarType) -> Slim {
    let ok = safe_op2(op);
    Slim {
        ty,
        safe: ok && s1.safe && s2.safe,
        reads: opt_reads(ok, &cat_reads(&s1.reads, &s2.reads)),
        guards: Vec::new(),
    }
}

pub fn unary_expr(op: &UnaryOp, a: Expr) -> Expr {
    Expr::UnaryApp(clone_unary_op(op), Rc::new(a))
}

pub fn binary_expr(op: &BinaryOp, a: Expr, b: Expr) -> Expr {
    Expr::BinaryApp(clone_binary_op(op), Rc::new(a), Rc::new(b))
}

/// `BoolType.not b` (`Cedar/Validation/Types.lean:36`).
pub fn bt_not(b: &BoolType) -> BoolType {
    match b {
        BoolType::AnyBool => BoolType::AnyBool,
        BoolType::TT => BoolType::FF,
        BoolType::FF => BoolType::TT,
    }
}

pub fn tt_if(b: bool) -> BoolType {
    if b { BoolType::TT } else { BoolType::FF }
}

/// The type `typeOfUnaryApp op` gives an operand of type `t`, if any.
pub fn unary_ty(op: &UnaryOp, t: &CedarType) -> Option<CedarType> {
    match op {
        UnaryOp::Not => match t {
            CedarType::Bool(x) => Some(CedarType::Bool(bt_not(x))),
            _ => None,
        },
        UnaryOp::Neg => match t {
            CedarType::Int => Some(CedarType::Int),
            _ => None,
        },
        UnaryOp::IsEmpty => match t {
            CedarType::Set(_) => Some(CedarType::Bool(BoolType::AnyBool)),
            _ => None,
        },
        UnaryOp::Like(_) => match t {
            CedarType::Str => Some(CedarType::Bool(BoolType::AnyBool)),
            _ => None,
        },
        UnaryOp::Is(e1) => match t {
            CedarType::Entity(e2) => Some(CedarType::Bool(tt_if(name_eq(e1, e2)))),
            _ => None,
        },
    }
}

/// `typeOfUnaryApp op tx1` (`Cedar/Validation/Typechecker.lean:127`), `tx1` given by its
/// slim annotation and expression.
pub fn type_of_unary_app(op: &UnaryOp, s1: &Slim, e1: Expr) -> Out {
    match unary_ty(op, &s1.ty) {
        Some(ty) => Out::Typed(
            Rc::new(unary_slim(op, s1, ty)),
            unary_expr(op, e1),
            Vec::new(),
        ),
        None => Out::Error,
    }
}

/// `p1 == p2` if both are literals `.lit p1`, `.lit p2`.
pub fn lit_pair_eq(x1: &Expr, x2: &Expr) -> Option<bool> {
    match x1 {
        Expr::Lit(p1) => match x2 {
            Expr::Lit(p2) => Some(prim_eq(p1, p2)),
            _ => None,
        },
        _ => None,
    }
}

/// The boolean type `typeOfEq` gives operands of types `t1`, `t2` with source
/// expressions `x1`, `x2`, if any.
pub fn eq_ty(t1: &CedarType, t2: &CedarType, x1: &Expr, x2: &Expr) -> Option<BoolType> {
    match lit_pair_eq(x1, x2) {
        Some(b) => Some(tt_if(b)),
        None => match lub(t1, t2) {
            Some(_) => Some(BoolType::AnyBool),
            None => {
                if is_entity_ty(t1) && is_entity_ty(t2) {
                    Some(BoolType::FF)
                } else {
                    None
                }
            }
        },
    }
}

/// `entityUID? x` (`Cedar/Validation/Typechecker.lean:149`).
pub fn entity_uid(x: &Expr) -> Option<Uid> {
    match x {
        Expr::Lit(Prim::Uid(u)) => Some(clone_uid(u)),
        _ => None,
    }
}

/// `xs.mapM entityUID?`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entity_uids_list(xs: &Vec<Expr>) -> Option<Vec<Uid>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        match entity_uid(&xs[i]) {
            Some(u) => out.push(u),
            None => return None,
        }
        i += 1;
    }
    Some(out)
}

/// `entityUIDs? x` (`Cedar/Validation/Typechecker.lean:153`).
pub fn entity_uids(x: &Expr) -> Option<Vec<Uid>> {
    match x {
        Expr::Set(xs) => entity_uids_list(xs),
        _ => None,
    }
}

/// `actionUID? x acts` (`Cedar/Validation/Typechecker.lean:157`).
pub fn action_uid(x: &Expr, acts: &Vec<ActsEntry>) -> Option<Uid> {
    match entity_uid(x) {
        Some(u) => {
            if acts_contain(acts, &u) {
                Some(u)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The fallback of `typeOfInₑ` and `typeOfInₛ`: `if env.descendentOf e1 e2 then .anyBool else .ff`.
pub fn in_ety(env: &Env, e1: &Name, e2: &Name) -> BoolType {
    if env_descendent_of(env, e1, e2) {
        BoolType::AnyBool
    } else {
        BoolType::FF
    }
}

/// `typeOfInₑ e1 e2 x1 x2 env` (`Cedar/Validation/Typechecker.lean:162`).
pub fn type_of_in_e(e1: &Name, e2: &Name, x1: &Expr, x2: &Expr, env: &Env) -> BoolType {
    match action_uid(x1, &env.acts) {
        Some(u1) => match entity_uid(x2) {
            Some(u2) => tt_if(act_descendent_of(&env.acts, &u1, &u2)),
            None => in_ety(env, e1, e2),
        },
        None => in_ety(env, e1, e2),
    }
}

/// `uids.any (acts.descendentOf u1 ·)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_act_descendent_of(acts: &Vec<ActsEntry>, u1: &Uid, uids: &Vec<Uid>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= uids.len(),
        decreases uids.len() - i
    ))]
    while i < uids.len() {
        if act_descendent_of(acts, u1, &uids[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// `typeOfInₛ e1 e2 x1 x2 env` (`Cedar/Validation/Typechecker.lean:174`).
pub fn type_of_in_s(e1: &Name, e2: &Name, x1: &Expr, x2: &Expr, env: &Env) -> BoolType {
    match action_uid(x1, &env.acts) {
        Some(u1) => match entity_uids(x2) {
            Some(uids) => tt_if(any_act_descendent_of(&env.acts, &u1, &uids)),
            None => in_ety(env, e1, e2),
        },
        None => in_ety(env, e1, e2),
    }
}

/// `env.ets.tags? ety` (`Cedar/Validation/Types.lean:168`): `None` if `ety` is not in
/// the entity schema, `Some(None)` if its entry has no tags.
pub fn ets_tags(ets: &Vec<EtsEntry>, ety: &Name) -> Option<Option<CedarType>> {
    match find_ets(ets, ety) {
        Some(i) => match &ets[i].entry {
            Entry::Standard(se) => match &se.tags {
                Some(t) => Some(Some(clone_cty(t))),
                None => Some(None),
            },
            Entry::Enum(_) => Some(None),
        },
        None => None,
    }
}

/// `typeOfHasTag ety x t c env` (`Cedar/Validation/Typechecker.lean:185`).
pub fn type_of_has_tag(
    ety: &Name,
    x: &Expr,
    t: &Expr,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match ets_tags(&env.ets, ety) {
        Some(Some(_)) => {
            if caps_has_tag(c, x, t) {
                Some((CedarType::Bool(BoolType::TT), Vec::new()))
            } else {
                let mut cs = Vec::new();
                cs.push(Cap {
                    e: clone_expr(x),
                    k: Key::Tag(clone_expr(t)),
                });
                Some((CedarType::Bool(BoolType::AnyBool), cs))
            }
        }
        Some(None) => Some((CedarType::Bool(BoolType::FF), Vec::new())),
        None => {
            if action_type(&env.acts, ety) {
                Some((CedarType::Bool(BoolType::FF), Vec::new()))
            } else {
                None
            }
        }
    }
}

/// `typeOfGetTag ety x t c env` (`Cedar/Validation/Typechecker.lean:197`).
pub fn type_of_get_tag(
    ety: &Name,
    x: &Expr,
    t: &Expr,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match ets_tags(&env.ets, ety) {
        Some(Some(ty)) => {
            if caps_has_tag(c, x, t) {
                Some((ty, Vec::new()))
            } else {
                None
            }
        }
        Some(None) => None,
        None => None,
    }
}

/// `ifLubThenBool t1 t2` (`Cedar/Validation/Typechecker.lean:203`).
pub fn if_lub_then_bool(t1: &CedarType, t2: &CedarType) -> Option<(CedarType, Vec<Cap>)> {
    match lub(t1, t2) {
        Some(_) => Some((CedarType::Bool(BoolType::AnyBool), Vec::new())),
        None => None,
    }
}

fn no_caps(ty: CedarType) -> Option<(CedarType, Vec<Cap>)> {
    Some((ty, Vec::new()))
}

/// The `.mem, .entity e1, .set t3` case of `typeOfBinaryApp`.
fn mem_set_ty(
    e1: &Name,
    t3: &CedarType,
    x1: &Expr,
    x2: &Expr,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match t3 {
        CedarType::Entity(e2) => no_caps(CedarType::Bool(type_of_in_s(e1, e2, x1, x2, env))),
        _ => None,
    }
}

/// The `.mem` cases of `typeOfBinaryApp`.
fn mem_ty(
    t1: &CedarType,
    t2: &CedarType,
    x1: &Expr,
    x2: &Expr,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match t1 {
        CedarType::Entity(e1) => match t2 {
            CedarType::Entity(e2) => no_caps(CedarType::Bool(type_of_in_e(e1, e2, x1, x2, env))),
            CedarType::Set(t3) => mem_set_ty(e1, t3, x1, x2, env),
            _ => None,
        },
        _ => None,
    }
}

/// The `.hasTag` and `.getTag` cases of `typeOfBinaryApp`.
fn tag_ty(
    get: bool,
    t1: &CedarType,
    t2: &CedarType,
    x1: &Expr,
    x2: &Expr,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match t1 {
        CedarType::Entity(e1) => match t2 {
            CedarType::Str => {
                if get {
                    type_of_get_tag(e1, x1, x2, c, env)
                } else {
                    type_of_has_tag(e1, x1, x2, c, env)
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Both `int`, both `datetime` or both `duration`: the operand types of `<` and `<=`.
pub fn ordered_pair(t1: &CedarType, t2: &CedarType) -> bool {
    match t1 {
        CedarType::Int => match t2 {
            CedarType::Int => true,
            _ => false,
        },
        CedarType::Ext(ExtType::Datetime) => match t2 {
            CedarType::Ext(ExtType::Datetime) => true,
            _ => false,
        },
        CedarType::Ext(ExtType::Duration) => match t2 {
            CedarType::Ext(ExtType::Duration) => true,
            _ => false,
        },
        _ => false,
    }
}

/// Both `int`: the operand types of `+`, `-` and `*`.
pub fn int_pair(t1: &CedarType, t2: &CedarType) -> bool {
    match t1 {
        CedarType::Int => match t2 {
            CedarType::Int => true,
            _ => false,
        },
        _ => false,
    }
}

/// The `.containsAll` and `.containsAny` cases of `typeOfBinaryApp`.
fn sets_ty(t1: &CedarType, t2: &CedarType) -> Option<(CedarType, Vec<Cap>)> {
    match t1 {
        CedarType::Set(t3) => match t2 {
            CedarType::Set(t4) => if_lub_then_bool(t3, t4),
            _ => None,
        },
        _ => None,
    }
}

/// The type and capabilities `typeOfBinaryApp op` gives operands of types `t1`, `t2`
/// with source expressions `x1`, `x2`, if any.
pub fn binary_ty(
    op: &BinaryOp,
    t1: &CedarType,
    t2: &CedarType,
    x1: &Expr,
    x2: &Expr,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match op {
        BinaryOp::Eq => match eq_ty(t1, t2, x1, x2) {
            Some(b) => no_caps(CedarType::Bool(b)),
            None => None,
        },
        BinaryOp::Mem => mem_ty(t1, t2, x1, x2, env),
        BinaryOp::HasTag => tag_ty(false, t1, t2, x1, x2, c, env),
        BinaryOp::GetTag => tag_ty(true, t1, t2, x1, x2, c, env),
        BinaryOp::Less => {
            if ordered_pair(t1, t2) {
                no_caps(CedarType::Bool(BoolType::AnyBool))
            } else {
                None
            }
        }
        BinaryOp::LessEq => {
            if ordered_pair(t1, t2) {
                no_caps(CedarType::Bool(BoolType::AnyBool))
            } else {
                None
            }
        }
        BinaryOp::Add => {
            if int_pair(t1, t2) {
                no_caps(CedarType::Int)
            } else {
                None
            }
        }
        BinaryOp::Sub => {
            if int_pair(t1, t2) {
                no_caps(CedarType::Int)
            } else {
                None
            }
        }
        BinaryOp::Mul => {
            if int_pair(t1, t2) {
                no_caps(CedarType::Int)
            } else {
                None
            }
        }
        BinaryOp::Contains => match t1 {
            CedarType::Set(t3) => if_lub_then_bool(t2, t3),
            _ => None,
        },
        BinaryOp::ContainsAll => sets_ty(t1, t2),
        BinaryOp::ContainsAny => sets_ty(t1, t2),
    }
}

/// `typeOfBinaryApp op tx1 tx2 x1 x2 c env` (`Cedar/Validation/Typechecker.lean:208`),
/// `tx1` and `tx2` given by their slim annotations and expressions.
pub fn type_of_binary_app(
    op: &BinaryOp,
    s1: &Slim,
    e1: Expr,
    s2: &Slim,
    e2: Expr,
    x1: &Expr,
    x2: &Expr,
    c: &Vec<Cap>,
    env: &Env,
) -> Out {
    match binary_ty(op, &s1.ty, &s2.ty, x1, x2, c, env) {
        Some((ty, cs)) => Out::Typed(
            Rc::new(binary_slim(op, s1, s2, ty)),
            binary_expr(op, e1, e2),
            cs,
        ),
        None => Out::Error,
    }
}
