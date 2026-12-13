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

use crate::clone::*;
use crate::err::*;
use crate::lub::*;
use crate::policy::*;
use crate::subst::*;
use crate::types::*;
use crate::validate::*;
use crate::walk::*;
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
    let mut out = Vec::new();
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
    let mut out = Vec::new();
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

/// `ps.mapM (mergedIn · envs)` of `typePolicies`.
pub fn merged_in_all(ps: &Vec<Policy>, envs: &Vec<Env>) -> Result<Vec<MTypedExpr>, Err> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        match merged_in(i, &ps[i], envs) {
            Ok(m) => out.push(m),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `typePolicies` (`Policy.lean:111`). `Schema.environments` is computed once; Lean
/// evaluates it per policy, to the same list.
pub fn type_policies(ps: &Vec<Policy>, schema: &Schema) -> Result<Vec<MTypedExpr>, Err> {
    match schema_wf(schema) {
        Ok(()) => {}
        Err(e) => return Err(Err::SchemaNotWellFormed(e)),
    }
    match check_names_all(schema, ps) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    merged_in_all(ps, &environments(schema))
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
