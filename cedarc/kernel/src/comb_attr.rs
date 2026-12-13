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

//! The combinators of `||`, `has`, the `has` chain, set literals and record literals
//! (`Cedar/Validation/Typechecker.lean:107-334`, `CedarcSpec/Exec/MergedTyping.lean:433-449`)
//! on slim results, as in `comb.rs`.

use crate::canon::*;
use crate::caps::*;
use crate::clone::*;
use crate::lookup::*;
use crate::lub::*;
use crate::types::*;
use crate::walk::take_out;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The slim annotation of `.or a b ty`.
pub fn or_slim(s1: &Slim, s2: &Slim, ty: CedarType) -> Slim {
    Slim {
        ty,
        safe: s1.safe && s2.safe,
        reads: cat_reads(&s1.reads, &s2.reads),
        guards: Vec::new(),
    }
}

pub fn or_expr(a: Expr, b: Expr) -> Expr {
    Expr::Or(Rc::new(a), Rc::new(b))
}

/// `typeOfOr (tx1, c1) r2` (`Cedar/Validation/Typechecker.lean:107`).
pub fn type_of_or(s1: Rc<Slim>, e1: Expr, c1: &Vec<Cap>, r2: Out) -> Out {
    match as_bool(&s1.ty) {
        Some(BoolType::TT) => Out::Typed(s1, e1, Vec::new()),
        Some(BoolType::FF) => match r2 {
            Out::Typed(s2, e2, c2) => match as_bool(&s2.ty) {
                Some(_) => Out::Typed(
                    Rc::new(or_slim(&s1, &s2, clone_cty(&s2.ty))),
                    or_expr(e1, e2),
                    c2,
                ),
                None => Out::Error,
            },
            _ => Out::Error,
        },
        Some(BoolType::AnyBool) => match r2 {
            Out::Typed(s2, e2, c2) => match as_bool(&s2.ty) {
                Some(BoolType::TT) => Out::Typed(
                    Rc::new(or_slim(&s1, &s2, CedarType::Bool(BoolType::TT))),
                    or_expr(e1, e2),
                    Vec::new(),
                ),
                Some(BoolType::FF) => Out::Typed(
                    Rc::new(or_slim(&s1, &s2, CedarType::Bool(BoolType::AnyBool))),
                    or_expr(e1, e2),
                    clone_caps(c1),
                ),
                Some(BoolType::AnyBool) => Out::Typed(
                    Rc::new(or_slim(&s1, &s2, CedarType::Bool(BoolType::AnyBool))),
                    or_expr(e1, e2),
                    caps_inter(c1, &c2),
                ),
                None => Out::Error,
            },
            _ => Out::Error,
        },
        None => Out::Error,
    }
}

/// `hasAttrInRecord rty x a c knownToExist` (`Cedar/Validation/Typechecker.lean:240`).
pub fn has_attr_in_record(
    rty: &Vec<Field>,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
    known: bool,
) -> (CedarType, Vec<Cap>) {
    match find_field(rty, a) {
        Some(j) => {
            if caps_has_attr(c, x, a) || (rty[j].required && known) {
                (CedarType::Bool(BoolType::TT), Vec::new())
            } else {
                let mut cs = Vec::new();
                cs.push(Cap {
                    e: clone_expr(x),
                    k: Key::Attr(clone_bytes(a)),
                });
                (CedarType::Bool(BoolType::AnyBool), cs)
            }
        }
        None => (CedarType::Bool(BoolType::FF), Vec::new()),
    }
}

/// The type and capabilities `typeOfHasAttr` (`Typechecker.lean:248`) gives an operand
/// of type `t`, if any. An enum entity type has no attributes (`EntitySchemaEntry.attrs`,
/// `Cedar/Validation/Types.lean:134`), so `hasAttrInRecord` gives `ff`.
pub fn has_attr_ty(
    t: &CedarType,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(CedarType, Vec<Cap>)> {
    match t {
        CedarType::Record(rty) => Some(has_attr_in_record(rty, x, a, c, true)),
        CedarType::Entity(ety) => match find_ets(&env.ets, ety) {
            Some(i) => match &env.ets[i].entry {
                Entry::Standard(se) => Some(has_attr_in_record(&se.attrs, x, a, c, false)),
                Entry::Enum(_) => Some((CedarType::Bool(BoolType::FF), Vec::new())),
            },
            None => {
                if action_type(&env.acts, ety) {
                    Some((CedarType::Bool(BoolType::FF), Vec::new()))
                } else {
                    None
                }
            }
        },
        _ => None,
    }
}

/// The slim annotation of `.hasAttr x a ty`, `x` given by `s1` and `e1`.
pub fn has_attr_slim(s1: &Slim, e1: &Expr, a: &Vec<u8>, ty: CedarType) -> Slim {
    let mut guards = Vec::new();
    guards.push(Read {
        e: clone_expr(e1),
        a: clone_bytes(a),
    });
    Slim {
        ty,
        safe: s1.safe,
        reads: clone_reads_opt(&s1.reads),
        guards,
    }
}

/// `typeOfHasAttr tx1 x a c env` (`Cedar/Validation/Typechecker.lean:248`).
pub fn type_of_has_attr(
    s1: &Slim,
    e1: Expr,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
    env: &Env,
) -> Out {
    match has_attr_ty(&s1.ty, x, a, c, env) {
        Some((ty, cs)) => {
            let s = has_attr_slim(s1, &e1, a, ty);
            Out::Typed(Rc::new(s), Expr::HasAttr(Rc::new(e1), clone_bytes(a)), cs)
        }
        None => Out::Error,
    }
}

/// The type `getAttrInRecord` (`Typechecker.lean:261`) gives, if any.
pub fn get_attr_in_record_ty(
    rty: &Vec<Field>,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
) -> Option<CedarType> {
    match find_field(rty, a) {
        Some(j) => {
            if rty[j].required || caps_has_attr(c, x, a) {
                Some(clone_cty(&rty[j].ty))
            } else {
                None
            }
        }
        None => None,
    }
}

/// The type `typeOfGetAttr` (`Typechecker.lean:267`) gives an operand of type `t`, if any.
pub fn get_attr_ty(
    t: &CedarType,
    x: &Expr,
    a: &Vec<u8>,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<CedarType> {
    match t {
        CedarType::Record(rty) => get_attr_in_record_ty(rty, x, a, c),
        CedarType::Entity(ety) => match find_ets(&env.ets, ety) {
            Some(i) => match &env.ets[i].entry {
                Entry::Standard(se) => get_attr_in_record_ty(&se.attrs, x, a, c),
                Entry::Enum(_) => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// The `a :: rest` case of `typeOfExtHasAttr` once `a` is not known to be absent:
/// `tyHas`, `ci` are the type and capabilities of `x has a`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases attrs.len() - i, 0nat
))]
pub fn ext_has_attr_rest(
    t: &CedarType,
    x: &Expr,
    attrs: &Vec<Vec<u8>>,
    i: usize,
    ty_has: &CedarType,
    ci: &Vec<Cap>,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(BoolType, Vec<Cap>)> {
    if i >= attrs.len() {
        return None;
    }
    let a = &attrs[i];
    let c2 = caps_union(c, ci);
    match get_attr_ty(t, x, a, &c2, env) {
        Some(ty_next) => {
            let next = Expr::GetAttr(Rc::new(clone_expr(x)), clone_bytes(a));
            match type_of_ext_has_attr(&ty_next, &next, attrs, i + 1, &c2, env) {
                Some((bty, c3)) => match bty {
                    BoolType::FF => Some((BoolType::FF, Vec::new())),
                    BoolType::TT => match as_bool(ty_has) {
                        Some(h) => Some((h, caps_union(ci, &c3))),
                        None => Some((BoolType::AnyBool, caps_union(ci, &c3))),
                    },
                    BoolType::AnyBool => Some((BoolType::AnyBool, caps_union(ci, &c3))),
                },
                None => None,
            }
        }
        None => None,
    }
}

/// `typeOfExtHasAttr t1 x attrs c env` (`Cedar/Validation/Typechecker.lean:295`) on the
/// suffix of `attrs` from `i`, `t1` given by its type.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases attrs.len() - i, 1nat
))]
pub fn type_of_ext_has_attr(
    t: &CedarType,
    x: &Expr,
    attrs: &Vec<Vec<u8>>,
    i: usize,
    c: &Vec<Cap>,
    env: &Env,
) -> Option<(BoolType, Vec<Cap>)> {
    if i >= attrs.len() {
        return Some((BoolType::AnyBool, Vec::new()));
    }
    match has_attr_ty(t, x, &attrs[i], c, env) {
        Some((ty_has, ci)) => {
            if i + 1 == attrs.len() {
                match as_bool(&ty_has) {
                    Some(b) => Some((b, ci)),
                    None => Some((BoolType::AnyBool, ci)),
                }
            } else {
                match as_bool(&ty_has) {
                    Some(BoolType::FF) => Some((BoolType::FF, ci)),
                    _ => ext_has_attr_rest(t, x, attrs, i, &ty_has, &ci, c, env),
                }
            }
        }
        None => None,
    }
}

/// `a :: as`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cons_attr(a: &Vec<u8>, rest: &Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    out.push(clone_bytes(a));
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rest.len(),
        decreases rest.len() - i
    ))]
    while i < rest.len() {
        out.push(clone_bytes(&rest[i]));
        i += 1;
    }
    out
}

/// The result of `x has a.as…` in one environment (`extHasAttrOut`,
/// `MergedTyping.lean:419`, after `resOf r1`): `typeOfExtHasAttr tx1 x (a :: as) c env`,
/// then `.extHasAttr tx1 a as (.bool bty)`.
pub fn type_of_ext_has_attr_node(
    s1: &Slim,
    e1: Expr,
    x: &Expr,
    a: &Vec<u8>,
    rest: &Vec<Vec<u8>>,
    c: &Vec<Cap>,
    env: &Env,
) -> Out {
    let attrs = cons_attr(a, rest);
    match type_of_ext_has_attr(&s1.ty, x, &attrs, 0, c, env) {
        Some((bty, cs)) => Out::Typed(
            Rc::new(Slim {
                ty: CedarType::Bool(bty),
                safe: s1.safe,
                reads: clone_reads_opt(&s1.reads),
                guards: Vec::new(),
            }),
            Expr::ExtHasAttr(Rc::new(e1), clone_bytes(a), clone_path(rest)),
            cs,
        ),
        None => Out::Error,
    }
}

/// Every result is typed (`rs.mapM justType` succeeds; `resOf` of a dead child is an error).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn outs_typed(rs: &Vec<Out>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        match &rs[i] {
            Out::Typed(_, _, _) => {}
            _ => return false,
        }
        i += 1;
    }
    true
}

/// `safeTs` of the typed results.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn outs_safe(rs: &Vec<Out>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        match &rs[i] {
            Out::Typed(s, _, _) => {
                if !s.safe {
                    return false;
                }
            }
            _ => {}
        }
        i += 1;
    }
    true
}

/// `readsTs` of the typed results: the reads of all, if all are defined.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn outs_reads(rs: &Vec<Out>) -> Option<Vec<Read>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        match &rs[i] {
            Out::Typed(s, _, _) => match &s.reads {
                Some(r) => {
                    let mut j = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant j <= r.len(),
                        decreases r.len() - j
                    ))]
                    while j < r.len() {
                        out.push(clone_read(&r[j]));
                        j += 1;
                    }
                }
                None => return None,
            },
            _ => {}
        }
        i += 1;
    }
    Some(out)
}

/// The expressions of the typed results (`toExpr` of each).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn outs_exprs(rs: &Vec<Out>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        match &rs[i] {
            Out::Typed(_, e, _) => out.push(clone_expr(e)),
            _ => {}
        }
        i += 1;
    }
    out
}

/// The expressions of the typed results, moved out of `rs`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn take_exprs(mut rs: Vec<Out>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        match take_out(&mut rs, i) {
            Out::Typed(_, e, _) => out.push(e),
            _ => {}
        }
        i += 1;
    }
    out
}

/// `(tl.map typeOf).foldlM lub? hd.typeOf` for `rs = hd :: tl`, all typed.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn outs_lub(rs: &Vec<Out>) -> Option<CedarType> {
    if rs.len() == 0 {
        return None;
    }
    match &rs[0] {
        Out::Typed(s0, _, _) => {
            let mut acc = clone_cty(&s0.ty);
            let mut i = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant 1 <= i, i <= rs.len(),
                decreases rs.len() - i
            ))]
            while i < rs.len() {
                match &rs[i] {
                    Out::Typed(s, _, _) => match lub(&acc, &s.ty) {
                        Some(t) => acc = t,
                        None => return None,
                    },
                    _ => return None,
                }
                i += 1;
            }
            Some(acc)
        }
        _ => None,
    }
}

/// The result of a set literal in one environment (the body of `setOut`,
/// `MergedTyping.lean:433`): `rs.mapM justType`, then `typeOfSet`
/// (`Cedar/Validation/Typechecker.lean:328`).
pub fn type_of_set(rs: Vec<Out>) -> Out {
    if !outs_typed(&rs) {
        return Out::Error;
    }
    match outs_lub(&rs) {
        Some(ty) => Out::Typed(
            Rc::new(Slim {
                ty: CedarType::Set(Box::new(ty)),
                safe: outs_safe(&rs),
                reads: outs_reads(&rs),
                guards: Vec::new(),
            }),
            Expr::Set(take_exprs(rs)),
            Vec::new(),
        ),
        None => Out::Error,
    }
}

/// The values of the fields of a record literal, as `Out`s.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rec_outs(ars: &Vec<(Vec<u8>, Out)>) -> Vec<Out> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ars.len(),
        decreases ars.len() - i
    ))]
    while i < ars.len() {
        match &ars[i].1 {
            Out::Typed(s, e, c) => out.push(Out::Typed(Rc::clone(s), clone_expr(e), clone_caps(c))),
            Out::Error => out.push(Out::Error),
            Out::Dead => out.push(Out::Dead),
        }
        i += 1;
    }
    out
}

/// The record literal's fields `atys.map fun (a, tx) => (a, tx.toExpr)` and its record type
/// before `Map.make`: `atys.map fun (a, tx) => (a, .required tx.typeOf)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rec_parts(ars: &Vec<(Vec<u8>, Out)>) -> (Vec<(Vec<u8>, Expr)>, Vec<Field>) {
    let mut es = Vec::new();
    let mut fs = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ars.len(),
        decreases ars.len() - i
    ))]
    while i < ars.len() {
        match &ars[i].1 {
            Out::Typed(s, e, _) => {
                es.push((clone_bytes(&ars[i].0), clone_expr(e)));
                fs.push(Field {
                    attr: clone_bytes(&ars[i].0),
                    required: true,
                    ty: clone_cty(&s.ty),
                });
            }
            _ => {}
        }
        i += 1;
    }
    (es, fs)
}

/// The result of a record literal in one environment (the body of `recordOut`,
/// `MergedTyping.lean:438`): if every field is typed, `.record atys (.record (Map.make …))`
/// with no capabilities.
pub fn type_of_record(ars: &Vec<(Vec<u8>, Out)>) -> Out {
    let rs = rec_outs(ars);
    if !outs_typed(&rs) {
        return Out::Error;
    }
    let (es, fs) = rec_parts(ars);
    Out::Typed(
        Rc::new(Slim {
            ty: CedarType::Record(Rc::new(canonicalize(&fs))),
            safe: outs_safe(&rs),
            reads: outs_reads(&rs),
            guards: Vec::new(),
        }),
        Expr::Record(es),
        Vec::new(),
    )
}
