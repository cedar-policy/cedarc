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

//! The typing pass (`spec/CedarcSpec/Exec/Policy.lean:57-115`): `checkRoot`, `typeAllIn`,
//! `mergedIn`, `checkNames`, `typePolicies`, and `Merged.typeIn`, `isTT`, `isFF`, `isBool`
//! (`spec/CedarcSpec/Exec/MergedTyping.lean:614-635`). Errors carry the index of the policy
//! in `ps` and of the environment in `Schema.environments`.

use crate::classes::*;
use crate::clone::*;
use crate::err::*;
use crate::lub::*;
use crate::policy::*;
use crate::subst::*;
use crate::types::*;
use crate::validate::*;
use crate::walk::*;
use crate::walk_c::*;
use crate::wellformed::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `checkRoot` (`Policy.lean:57`) on the root result `r` of policy `p` in environment `e`.
pub fn check_root(p: usize, e: usize, r: &Out) -> Result<(), Err> {
    match r {
        Out::Typed(s, _, _) => {
            if subty(&s.ty, &CedarType::Bool(BoolType::AnyBool)) {
                Ok(())
            } else {
                Err(Err::NotBoolean(p, e))
            }
        }
        _ => Err(Err::TypeError(p, e)),
    }
}

/// The inputs of `typeAllIn`: environment `i` gets `subst envs[i] x` and no capabilities.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == envs.len()))]
pub fn root_ins(envs: &Vec<Env>, x: &Expr) -> Vec<In> {
    let mut out = Vec::with_capacity(envs.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(), out.len() == i,
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        out.push(In::Live(subst(&envs[i], x), Vec::new()));
        i += 1;
    }
    out
}

/// `rs.map resOf`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == rs.len()))]
pub fn res_ofs(mut rs: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(rs.len());
    let mut i = 0;
    proof_decl! { let ghost n = rs.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(), out.len() == i, rs.len() == n,
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        out.push(res_of(take_out(&mut rs, i)));
        i += 1;
    }
    out
}

/// `typeAllIn` (`Policy.lean:76`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.1.len() == envs.len()))]
pub fn type_all_in(p: &Policy, envs: &Vec<Env>) -> (MTypedExpr, Vec<Out>) {
    let x = policy_to_expr(p);
    let sts = root_ins(envs, &x);
    let (m, rs) = atype_all(x, envs, &sts);
    (m, res_ofs(rs))
}

/// `rootTypes` (`Policy.lean:82`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == envs.len()))]
pub fn root_types(p: &Policy, envs: &Vec<Env>) -> Vec<Out> {
    let (_, rs) = type_all_in(p, envs);
    rs
}

/// `mergedIn` (`Policy.lean:91`) for policy `i` of the set.
pub fn merged_in(i: usize, p: &Policy, envs: &Vec<Env>) -> Result<MTypedExpr, Err> {
    let (m, rs) = type_all_in(p, envs);
    let mut e = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant e <= rs.len(),
        decreases rs.len() - e
    ))]
    while e < rs.len() {
        match check_root(i, e, &rs[e]) {
            Ok(()) => {}
            Err(err) => return Err(err),
        }
        e += 1;
    }
    Ok(m)
}

/// `checkNames` (`Policy.lean:98`) for policy `i` of the set.
pub fn check_names(schema: &Schema, i: usize, p: &Policy) -> Result<(), Err> {
    match check_entities(schema, &policy_to_expr(p)) {
        Ok(()) => Ok(()),
        Err(ety) => Err(Err::UndeclaredName(i, ety)),
    }
}

/// `ps.forM (checkNames schema)` of `typePolicies`.
pub fn check_names_all(schema: &Schema, ps: &Vec<Policy>) -> Result<(), Err> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        match check_names(schema, i, &ps[i]) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

/// The entries of the root grouping: `n` live entries with empty capabilities. Their
/// expressions are not read by `group_first_fit` (`typeAllC` has `(env, some (x, ∅))`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == n))]
pub fn raw_ins(n: usize) -> Vec<In> {
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, out.len() == i,
        decreases n - i
    ))]
    while i < n {
        out.push(In::Live(Expr::Lit(Prim::Bool(false)), Vec::new()));
        i += 1;
    }
    out
}

/// `0, 1, …, n - 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == n, forall|k: int| 0 <= k < n ==> (#[trigger] r@[k]) < n))]
pub fn range_idx(n: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, out.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]) < n,
        decreases n - i
    ))]
    while i < n {
        out.push(i);
        i += 1;
    }
    out
}

/// `subst envs[r] x` (`subst_vt`, `vt` the tree of `x`), shared through `slot[a]` among the
/// environments with action number `a`, which have the same substituted expression.
#[cfg_attr(verus_keep_ghost, verus_spec(e => requires r < envs.len()))]
pub fn root_expr(
    envs: &Vec<Env>,
    x: &Expr,
    vt: &VTree,
    r: usize,
    a: usize,
    slot: &mut Vec<Option<Expr>>,
) -> Expr {
    if a < slot.len() {
        let hit = match &slot[a] {
            Some(e) => Some(clone_expr(e)),
            None => None,
        };
        match hit {
            Some(e) => e,
            None => {
                let e = subst_vt(&envs[r], x, vt);
                slot[a] = Some(clone_expr(&e));
                e
            }
        }
    } else {
        subst_vt(&envs[r], x, vt)
    }
}

/// The inputs of `typeAllC` after the root grouping: class `j` gets `subst envs[reps[j]] x` and
/// no capabilities. Two classes whose environments have the same action (equal numbers in the
/// action row of `canon`) get the same expression, so it is substituted once per action and
/// shared.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == reps.len()))]
pub fn root_ins_c(
    envs: &Vec<Env>,
    x: &Expr,
    vt: &VTree,
    reps: &Vec<usize>,
    canon: &Vec<Vec<usize>>,
    nenv: usize,
) -> Vec<In> {
    let mut slot: Vec<Option<Expr>> = Vec::with_capacity(nenv);
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= nenv, slot.len() == s,
        decreases nenv - s
    ))]
    while s < nenv {
        slot.push(None);
        s += 1;
    }
    let mut out = Vec::with_capacity(reps.len());
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= reps.len(), out.len() == j,
        decreases reps.len() - j
    ))]
    while j < reps.len() {
        let r = reps[j];
        if r < envs.len() {
            let a = canon_at(canon, 2, r);
            let e = root_expr(envs, x, vt, r, a, &mut slot);
            out.push(In::Live(e, Vec::new()));
        } else {
            out.push(In::Dead);
        }
        j += 1;
    }
    out
}

/// The environments of the classes `reps`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|j: int| 0 <= j < reps.len() ==> (#[trigger] reps@[j]) < envs.len()
    ensures r.len() == reps.len()
))]
pub fn root_envs_c(envs: &Vec<Env>, reps: &Vec<usize>) -> Vec<Env> {
    let mut out = Vec::with_capacity(reps.len());
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= reps.len(), out.len() == j,
            forall|k: int| 0 <= k < reps.len() ==> (#[trigger] reps@[k]) < envs.len(),
        decreases reps.len() - j
    ))]
    while j < reps.len() {
        out.push(clone_env(&envs[reps[j]]));
        j += 1;
    }
    out
}

/// `typeAllC` (`MergedTyping.lean:794`) with `canon = canonTab envs`: the `MTypedExpr`, the
/// root result of each class (`resOf`), and `mem`, the class of each environment. The Lean
/// function returns the root result of each environment, which is `mem.map (rs[·])`. With at
/// most one environment there is one class, and the result is that of `type_all_in`
/// (`typeAllC_eq`).
pub fn type_all_in_c(
    p: &Policy,
    envs: &Vec<Env>,
    canon: &Vec<Vec<usize>>,
) -> (MTypedExpr, Vec<Out>, Vec<usize>) {
    let n = envs.len();
    if n <= 1 {
        let (m, rs) = type_all_in(p, envs);
        return (m, rs, range_idx(n));
    }
    let x = policy_to_expr(p);
    let vt = vtree_of(&x);
    let (reps, own) = group_first_fit(&vt.vs, canon, n, &range_idx(n), &raw_ins(n));
    let sts = root_ins_c(envs, &x, &vt, &reps, canon, n);
    let ea = root_envs_c(envs, &reps);
    let (m, rs) = atype_all_c(&x, &vt, &ea, n, canon, &reps, sts, &own);
    (m, res_ofs(rs), own)
}

/// `mergedInC` (`Policy.lean:113`) for policy `i` of the set: `checkRoot` on the root result of
/// each environment, in order.
pub fn merged_in_c(
    i: usize,
    p: &Policy,
    envs: &Vec<Env>,
    canon: &Vec<Vec<usize>>,
) -> Result<MTypedExpr, Err> {
    let (m, rs, mem) = type_all_in_c(p, envs, canon);
    let mut e = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant e <= mem.len(),
        decreases mem.len() - e
    ))]
    while e < mem.len() {
        let k = mem[e];
        if k < rs.len() {
            match check_root(i, e, &rs[k]) {
                Ok(()) => {}
                Err(err) => return Err(err),
            }
        } else {
            return Err(Err::TypeError(i, e));
        }
        e += 1;
    }
    Ok(m)
}

/// `ps.mapM (mergedInC canon p schema)`, `canon` computed once.
pub fn merged_in_all_c(
    ps: &Vec<Policy>,
    envs: &Vec<Env>,
    canon: &Vec<Vec<usize>>,
) -> Result<Vec<MTypedExpr>, Err> {
    let mut out = Vec::with_capacity(ps.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        match merged_in_c(i, &ps[i], envs, canon) {
            Ok(m) => out.push(m),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `typePolicies` (`Policy.lean:111`). `Schema.environments` is computed once; Lean
/// evaluates it per policy, to the same list. `canonTab` is built once for all policies, and
/// only for more than one environment, since `type_all_in_c` does not read it otherwise.
pub fn type_policies(ps: &Vec<Policy>, schema: &Schema) -> Result<Vec<MTypedExpr>, Err> {
    match schema_wf(schema) {
        Ok(()) => {}
        Err(e) => return Err(Err::SchemaNotWellFormed(e)),
    }
    match check_names_all(schema, ps) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let envs = environments(schema);
    let canon = if envs.len() > 1 {
        canon_of_envs(&envs)
    } else {
        Vec::new()
    };
    merged_in_all_c(ps, &envs, &canon)
}

/// The type of a single root result (`[some (.ok (tx, _))] => some tx.typeOf`).
pub fn root_type(rs: &Vec<Out>) -> Option<CedarType> {
    if rs.len() == 1 {
        match &rs[0] {
            Out::Typed(s, _, _) => Some(clone_cty(&s.ty)),
            _ => None,
        }
    } else {
        None
    }
}

/// `Merged.typeIn` (`MergedTyping.lean:598`).
pub fn type_in(env: &Env, x: &Expr) -> Option<CedarType> {
    let mut envs = Vec::new();
    envs.push(clone_env(env));
    let mut sts = Vec::new();
    sts.push(In::Live(subst(env, x), Vec::new()));
    let (_, rs) = atype_all(clone_expr(x), &envs, &sts);
    root_type(&rs)
}

/// `Merged.isTT` (`MergedTyping.lean:604`).
pub fn is_tt(t: &Option<CedarType>) -> bool {
    match t {
        Some(CedarType::Bool(BoolType::TT)) => true,
        _ => false,
    }
}

/// `Merged.isFF` (`MergedTyping.lean:609`).
pub fn is_ff(t: &Option<CedarType>) -> bool {
    match t {
        Some(CedarType::Bool(BoolType::FF)) => true,
        _ => false,
    }
}

/// `Merged.isBool` (`MergedTyping.lean:614`).
pub fn is_bool(t: &Option<CedarType>) -> bool {
    match t {
        Some(ty) => subty(ty, &CedarType::Bool(BoolType::AnyBool)),
        None => false,
    }
}
