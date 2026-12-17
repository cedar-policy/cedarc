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

//! `Merged.atypeC` (`spec/CedarcSpec/Exec/MergedTyping.lean:693`): `atypeAll` over the classes
//! of environments of each node. The entries `sts` are those of the parent, one per class; `ea`
//! holds the environment of each entry and `idx` its position among the `nenv` environments,
//! and `mem` maps each environment to its entry. A node groups its entries
//! (`group_first_fit`), types one representative per class with the functions of `walk.rs` on
//! the class table (`ea`, `idx`, `sts` restricted to the representatives), and expands its
//! annotations by `mem` once (`atype_node_c`). If every entry is its own class, the table is
//! the entries themselves and nothing is copied.

use crate::classes::*;
use crate::clone::*;
use crate::types::*;
use crate::walk::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `sts[i]`, replaced in `sts` by `In::Dead`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(sts).len(),
    ensures final(sts).len() == old(sts).len()
))]
pub fn take_in(sts: &mut Vec<In>, i: usize) -> In {
    let mut o = In::Dead;
    core::mem::swap(&mut sts[i], &mut o);
    o
}

/// The class table: for each representative `r` of `reps`, its position `idx[r]`, its entry
/// (moved out of `sts`) and its environment (`ea[r]`, the environment of entry `r`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires idx.len() == sts.len(), ea.len() == sts.len(),
        forall|j: int| 0 <= j < reps.len() ==> (#[trigger] reps@[j]) < sts.len()
    ensures r.0.len() == reps.len(), r.1.len() == reps.len(), r.2.len() == reps.len()
))]
pub fn select_reps(
    reps: &Vec<usize>,
    idx: &Vec<usize>,
    mut sts: Vec<In>,
    ea: &Vec<Env>,
) -> (Vec<usize>, Vec<In>, Vec<Env>) {
    let mut idx_c: Vec<usize> = Vec::with_capacity(reps.len());
    let mut sts_c = Vec::with_capacity(reps.len());
    let mut envs_c = Vec::with_capacity(reps.len());
    proof_decl! { let ghost n = sts.len(); }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= reps.len(), sts.len() == n, idx.len() == n, ea.len() == n,
            idx_c.len() == j, sts_c.len() == j, envs_c.len() == j,
            forall|k: int| 0 <= k < reps.len() ==> (#[trigger] reps@[k]) < n,
        decreases reps.len() - j
    ))]
    while j < reps.len() {
        let r = reps[j];
        idx_c.push(idx[r]);
        envs_c.push(clone_env(&ea[r]));
        sts_c.push(take_in(&mut sts, r));
        j += 1;
    }
    (idx_c, sts_c, envs_c)
}

/// Every position of `mem` is below `n`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn mem_below(mem: &Vec<usize>, n: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= mem.len(),
        decreases mem.len() - i
    ))]
    while i < mem.len() {
        if mem[i] >= n {
            return false;
        }
        i += 1;
    }
    true
}

/// `mem.map fun k => own.getD k 0`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == mem.len()))]
pub fn compose_mem(mem: &Vec<usize>, own: &Vec<usize>) -> Vec<usize> {
    let mut out = Vec::with_capacity(mem.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= mem.len(), out.len() == i,
        decreases mem.len() - i
    ))]
    while i < mem.len() {
        out.push(get0(own, mem[i]));
        i += 1;
    }
    out
}

/// `classAnns mem rs`: the slim annotation of the entry of each environment.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == mem.len()))]
pub fn anns_via(mem: &Vec<usize>, rs: &Vec<Out>) -> Vec<Ann> {
    let mut out = Vec::with_capacity(mem.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= mem.len(), out.len() == i,
        decreases mem.len() - i
    ))]
    while i < mem.len() {
        let k = mem[i];
        if k < rs.len() {
            out.push(slim_ann(&rs[k]));
        } else {
            out.push(Ann::Dead);
        }
        i += 1;
    }
    out
}

/// A copy of a result: the slim annotation is shared, the expression is copied one level.
pub fn clone_out(o: &Out) -> Out {
    match o {
        Out::Dead => Out::Dead,
        Out::Error => Out::Error,
        Out::Typed(s, e, c) => Out::Typed(Rc::clone(s), clone_expr(e), clone_caps(c)),
    }
}

/// `classRes own rs` (`MergedTyping.lean:684`): the result of each entry before grouping. The
/// first entry of class `k` is `reps[k]`; it takes the result, the later ones get copies.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == own.len()))]
pub fn expand_outs(own: &Vec<usize>, reps: &Vec<usize>, mut rs: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(own.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= own.len(), out.len() == i,
        decreases own.len() - i
    ))]
    while i < own.len() {
        let c = own[i];
        if c < rs.len() && get0(reps, c) != i {
            out.push(clone_out(&rs[c]));
        } else {
            out.push(Out::Dead);
        }
        i += 1;
    }
    proof_decl! { let ghost n = rs.len(); }
    let mut c = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant c <= rs.len(), rs.len() == n, out.len() == own.len(),
        decreases rs.len() - c
    ))]
    while c < rs.len() {
        let p = get0(reps, c);
        if p < out.len() {
            out[p] = take_out(&mut rs, c);
        }
        c += 1;
    }
    out
}

/// `atypeC canon x sts idx mem`: the `MTypedExpr` for all environments and the result of the
/// node per entry of `sts`. `vt` is the tree of `x` (`vtree_of x`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires idx.len() == sts.len(), ea.len() == sts.len()
    ensures r.1.len() == sts.len()
    decreases expr_size(*x), 2int
))]
pub fn atype_all_c(
    x: &Expr,
    vt: &VTree,
    ea: &Vec<Env>,
    nenv: usize,
    canon: &Vec<Vec<usize>>,
    idx: &Vec<usize>,
    sts: Vec<In>,
    mem: &Vec<usize>,
) -> (MTypedExpr, Vec<Out>) {
    if sts.len() <= 1 && mem_below(mem, sts.len()) {
        // One entry is one class.
        return atype_node_c(x, vt, ea, nenv, canon, idx, sts, mem);
    }
    let (reps, own) = group_first_fit(&vt.vs, canon, nenv, idx, &sts);
    if reps.len() == sts.len() {
        // Every entry is its own class: `reps` is `0, 1, …` and `own[i] = i`.
        if mem_below(mem, sts.len()) {
            atype_node_c(x, vt, ea, nenv, canon, idx, sts, mem)
        } else {
            let mem2 = compose_mem(mem, &own);
            atype_node_c(x, vt, ea, nenv, canon, idx, sts, &mem2)
        }
    } else {
        let (idx_c, sts_c, ea_c) = select_reps(&reps, idx, sts, ea);
        let mem2 = compose_mem(mem, &own);
        let (m, rs) = atype_node_c(x, vt, &ea_c, nenv, canon, &idx_c, sts_c, &mem2);
        (m, expand_outs(&own, &reps, rs))
    }
}

/// The cases of `atypeC` after the grouping: `sts` are the representatives, one per class, and
/// `mem` maps each environment to its class.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires idx.len() == sts.len(), ea.len() == sts.len()
    ensures r.1.len() == sts.len()
    decreases expr_size(*x), 1int
))]
pub fn atype_node_c(
    x: &Expr,
    vt: &VTree,
    ea: &Vec<Env>,
    nenv: usize,
    canon: &Vec<Vec<usize>>,
    idx: &Vec<usize>,
    sts: Vec<In>,
    mem: &Vec<usize>,
) -> (MTypedExpr, Vec<Out>) {
    let leaf = vt_leaf(vs_empty());
    match x {
        Expr::Lit(p) => {
            let rs = lit_outs(p, ea, &sts);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::Lit(clone_prim(p), anns), rs)
        }
        Expr::Var(v) => {
            let rs = var_outs(v, ea, &sts);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::Var(clone_var(v), anns), rs)
        }
        Expr::Ite(x1, x2, x3) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let (m2, rs2) = atype_all_c(
                x2,
                vt_kid(vt, 1, &leaf),
                ea,
                nenv,
                canon,
                idx,
                ff_ins(1, &sts, &rs1),
                mem,
            );
            let (m3, rs3) = atype_all_c(
                x3,
                vt_kid(vt, 2, &leaf),
                ea,
                nenv,
                canon,
                idx,
                tt_ins(2, &sts, &rs1),
                mem,
            );
            let rs = ite_outs(&sts, rs1, rs2, rs3);
            let anns = anns_via(mem, &rs);
            (
                MTypedExpr::Ite(Box::new(m1), Box::new(m2), Box::new(m3), anns),
                rs,
            )
        }
        Expr::And(x1, x2) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let (m2, rs2) = atype_all_c(
                x2,
                vt_kid(vt, 1, &leaf),
                ea,
                nenv,
                canon,
                idx,
                ff_ins(1, &sts, &rs1),
                mem,
            );
            let rs = and_outs(&sts, rs1, rs2);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::And(Box::new(m1), Box::new(m2), anns), rs)
        }
        Expr::Or(x1, x2) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let (m2, rs2) = atype_all_c(
                x2,
                vt_kid(vt, 1, &leaf),
                ea,
                nenv,
                canon,
                idx,
                tt_ins(1, &sts, &rs1),
                mem,
            );
            let rs = or_outs(&sts, rs1, rs2);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::Or(Box::new(m1), Box::new(m2), anns), rs)
        }
        Expr::UnaryApp(op, x1) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let rs = unary_outs(op, &sts, rs1);
            let anns = anns_via(mem, &rs);
            (
                MTypedExpr::UnaryApp(clone_unary_op(op), Box::new(m1), anns),
                rs,
            )
        }
        Expr::BinaryApp(op, x1, x2) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let (m2, rs2) = atype_all_c(
                x2,
                vt_kid(vt, 1, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(1, &sts),
                mem,
            );
            let rs = binary_outs(op, ea, &sts, rs1, rs2);
            let anns = anns_via(mem, &rs);
            (
                MTypedExpr::BinaryApp(clone_binary_op(op), Box::new(m1), Box::new(m2), anns),
                rs,
            )
        }
        Expr::GetAttr(x1, a) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let rs = get_attr_outs(a, ea, &sts, rs1);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::GetAttr(Box::new(m1), clone_bytes(a), anns), rs)
        }
        Expr::HasAttr(x1, a) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let rs = has_attr_outs(a, ea, &sts, rs1);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::HasAttr(Box::new(m1), clone_bytes(a), anns), rs)
        }
        Expr::ExtHasAttr(x1, a, rest) => {
            let (m1, rs1) = atype_all_c(
                x1,
                vt_kid(vt, 0, &leaf),
                ea,
                nenv,
                canon,
                idx,
                down(0, &sts),
                mem,
            );
            let rs = ext_has_attr_outs(a, rest, ea, &sts, rs1);
            let anns = anns_via(mem, &rs);
            (
                MTypedExpr::ExtHasAttr(Box::new(m1), clone_bytes(a), clone_path(rest), anns),
                rs,
            )
        }
        Expr::Set(xs) => {
            let (ms, cols) = atype_all_list_c(xs, &vt.kids, ea, nenv, canon, idx, &sts, mem);
            let rss = list_rss(&sts, cols);
            let rs = set_outs(rss);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::Set(ms, anns), rs)
        }
        Expr::Record(axs) => {
            let (ms, cols) = atype_all_rec_c(axs, &vt.kids, ea, nenv, canon, idx, &sts, mem);
            let rss = rec_rss(&sts, axs, cols);
            let rs = record_outs(&rss);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::Record(ms, anns), rs)
        }
        Expr::Call(f, xs) => {
            let (ms, cols) = atype_all_list_c(xs, &vt.kids, ea, nenv, canon, idx, &sts, mem);
            let rss = list_rss(&sts, cols);
            let rs = call_outs(f, &sts, &rss);
            let anns = anns_via(mem, &rs);
            (MTypedExpr::Call(clone_ext_fun(f), ms, anns), rs)
        }
    }
}

/// `atypeCList xs (downE elemsE sts) idx mem`, `sts` the entries of the set or call: the
/// `MTypedExpr` of each element and, for element `k`, its result per entry (`cols[k]`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires idx.len() == sts.len(), ea.len() == sts.len()
    ensures forall|k: int| 0 <= k < r.1.len() ==> #[trigger] r.1@[k].len() == sts.len()
    decreases exprs_size(xs@), 3int
))]
pub fn atype_all_list_c(
    xs: &Vec<Expr>,
    vts: &Vec<VTree>,
    ea: &Vec<Env>,
    nenv: usize,
    canon: &Vec<Vec<usize>>,
    idx: &Vec<usize>,
    sts: &Vec<In>,
    mem: &Vec<usize>,
) -> (Vec<MTypedExpr>, Vec<Vec<Out>>) {
    let leaf = vt_leaf(vs_empty());
    let mut ms = Vec::with_capacity(xs.len());
    let mut cols: Vec<Vec<Out>> = Vec::with_capacity(xs.len());
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= xs.len(), cols.len() == j, idx.len() == sts.len(), ea.len() == sts.len(),
            forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len(),
        decreases xs.len() - j
    ))]
    while j < xs.len() {
        proof! { lemma_exprs_size_index(xs@, j as int); }
        let (m, rs) = atype_all_c(
            &xs[j],
            vt_at(vts, j, &leaf),
            ea,
            nenv,
            canon,
            idx,
            elem_ins(false, j, sts),
            mem,
        );
        ms.push(m);
        cols.push(rs);
        j += 1;
    }
    (ms, cols)
}

/// `atypeCRec axs (downE fieldsE sts) idx mem`, as `atype_all_list_c`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires idx.len() == sts.len(), ea.len() == sts.len()
    ensures r.1.len() == axs.len(),
        forall|k: int| 0 <= k < r.1.len() ==> #[trigger] r.1@[k].len() == sts.len()
    decreases rec_size(axs@), 3int
))]
pub fn atype_all_rec_c(
    axs: &Vec<(Vec<u8>, Expr)>,
    vts: &Vec<VTree>,
    ea: &Vec<Env>,
    nenv: usize,
    canon: &Vec<Vec<usize>>,
    idx: &Vec<usize>,
    sts: &Vec<In>,
    mem: &Vec<usize>,
) -> (Vec<(Vec<u8>, MTypedExpr)>, Vec<Vec<Out>>) {
    let leaf = vt_leaf(vs_empty());
    let mut ms = Vec::with_capacity(axs.len());
    let mut cols: Vec<Vec<Out>> = Vec::with_capacity(axs.len());
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= axs.len(), cols.len() == j, idx.len() == sts.len(), ea.len() == sts.len(),
            forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len(),
        decreases axs.len() - j
    ))]
    while j < axs.len() {
        proof! { lemma_rec_size_index(axs@, j as int); }
        let (m, rs) = atype_all_c(
            &axs[j].1,
            vt_at(vts, j, &leaf),
            ea,
            nenv,
            canon,
            idx,
            elem_ins(true, j, sts),
            mem,
        );
        ms.push((clone_bytes(&axs[j].0), m));
        cols.push(rs);
        j += 1;
    }
    (ms, cols)
}
