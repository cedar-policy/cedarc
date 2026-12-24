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

//! The fixed sequences of optimization passes that the compiler runs (`CedarcSpec/Exec/Steps.lean`).
//!
//! One function per sequence, written as plain calls in order. Level 0 (a policy with its
//! merged typing): `full_policy` for the full program and `decision_policy` for the decision
//! program. Level 1 (the items of the decision program): `decision_items`. Level 3 (the code): `decision_code3` and `full_code3`. Level 4 (the
//! assembled program, both paths): `prog_code`. Each step has
//! the type `(envs, x) -> Result<x, CompileErr>`, so that a step that can fail fits in its
//! place. `CedarcProofs/Steps.lean` proves each function against the list of `Step`s of
//! `CedarcSpec/OptPasses.lean` (`fullPolicySteps`, `decisionPolicySteps`, `decisionItemSteps`).
//!
//! To add a step: add its function to `rewrite.rs` (or reuse one), call it here in its place
//! in the sequence, and prove it refines its Lean `Step` (`CedarcProofs/Rewrite.lean`).

use crate::bytecode::CompiledProg;
use crate::clone::*;
use crate::decision_path;
use crate::err::CompileErr;
use crate::full_path;
use crate::full_path::Mode;
use crate::ir::Code;
use crate::normalize::{norm_merged, take_mexpr};
use crate::prog::drop_nop_jumps;
use crate::rewrite::{dedup_conj, drop_dom};
use crate::simplify::merge_action;
use crate::tree::{Item, index};
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `normStep` (`OptPasses.lean`): `normMerged` on a policy with its typing.
pub fn norm_step(
    _envs: &Vec<Env>,
    a: (Policy, MTypedExpr),
) -> Result<(Policy, MTypedExpr), CompileErr> {
    let (p, m) = a;
    norm_merged(&p, m)
}

/// `dropDominated` (`OptPasses.lean`): the items that no earlier item dominates.
pub fn drop_dominated(_envs: &Vec<Env>, its: Vec<Item>) -> Result<Vec<Item>, CompileErr> {
    Ok(drop_dom(&its))
}

/// `mergeActionStep` (`OptPasses.lean`): `merge_action` on the code.
pub fn merge_action_step(_envs: &Vec<Env>, c: Code) -> Result<Code, CompileErr> {
    Ok(merge_action(c))
}

/// `dropNopJumpsStep` (`OptPassesBytecode.lean`): `drop_nop_jumps` on the assembled program. The
/// level has no context; the entity schema stands in its place.
pub fn drop_nop_jumps_step(
    _ets: &Vec<EtsEntry>,
    cp: CompiledProg,
) -> Result<CompiledProg, CompileErr> {
    Ok(drop_nop_jumps(cp))
}

/// `Steps.progCode`: level 4, both paths.
pub fn prog_code(ets: &Vec<EtsEntry>, cp: CompiledProg) -> Result<CompiledProg, CompileErr> {
    drop_nop_jumps_step(ets, cp)
}

/// `Steps.fullPolicy`: level 0, full program.
pub fn full_policy(
    envs: &Vec<Env>,
    a: (Policy, MTypedExpr),
) -> Result<(Policy, MTypedExpr), CompileErr> {
    match dedup_conj(envs, a) {
        Ok(b) => norm_step(envs, b),
        Err(e) => Err(e),
    }
}

/// `Steps.decisionPolicy`: level 0, decision program.
pub fn decision_policy(
    envs: &Vec<Env>,
    a: (Policy, MTypedExpr),
) -> Result<(Policy, MTypedExpr), CompileErr> {
    match dedup_conj(envs, a) {
        Ok(b) => norm_step(envs, b),
        Err(e) => Err(e),
    }
}

/// `Steps.decisionItems`: level 1, decision program.
pub fn decision_items(envs: &Vec<Env>, its: Vec<Item>) -> Result<Vec<Item>, CompileErr> {
    drop_dominated(envs, its)
}

/// `Steps.decisionCode3`: level 3, decision program.
pub fn decision_code3(envs: &Vec<Env>, c: Code) -> Result<Code, CompileErr> {
    merge_action_step(envs, c)
}

/// `Steps.fullCode3`: level 3, full program. The sequence has no step.
pub fn full_code3(_envs: &Vec<Env>, c: Code) -> Result<Code, CompileErr> {
    Ok(c)
}

/// `Steps.policiesAll fullPolicy`: `full_policy` on each policy with its typing.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn full_policies(
    envs: &Vec<Env>,
    ps: &Vec<Policy>,
    mut ms: Vec<MTypedExpr>,
) -> Result<Vec<(Policy, MTypedExpr)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost n = ms.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(), ms.len() == n,
        decreases ps.len() - i
    ))]
    while i < ps.len() && i < ms.len() {
        match full_policy(envs, (clone_policy(&ps[i]), take_mexpr(&mut ms, i))) {
            Ok(pm) => out.push(pm),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// `Steps.policiesAll decisionPolicy`: `decision_policy` on each policy with its typing.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn decision_policies(
    envs: &Vec<Env>,
    ps: &Vec<Policy>,
    mut ms: Vec<MTypedExpr>,
) -> Result<Vec<(Policy, MTypedExpr)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost n = ms.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(), ms.len() == n,
        decreases ps.len() - i
    ))]
    while i < ps.len() && i < ms.len() {
        match decision_policy(envs, (clone_policy(&ps[i]), take_mexpr(&mut ms, i))) {
            Ok(pm) => out.push(pm),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// `Steps.fullCode`: the code of the full program of `ps` with their typings `ms`. `sa` is as
/// in `full_path::code_of_sa`.
pub fn full_code(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    mode: &Mode,
    ps: &Vec<Policy>,
    ms: Vec<MTypedExpr>,
) -> Result<Code, CompileErr> {
    match full_policies(envs, ps, ms) {
        Ok(pm) => match full_path::code_of_sa(envs, sa, mode, pm) {
            Ok(c) => full_code3(envs, c),
            Err(e) => Err(e),
        },
        Err(r) => Err(r),
    }
}

/// `Steps.decisionCode`: the code of the decision program of `ps` with their typings `ms`.
pub fn decision_code(
    envs: &Vec<Env>,
    ps: &Vec<Policy>,
    ms: Vec<MTypedExpr>,
) -> Result<Code, CompileErr> {
    match decision_policies(envs, ps, ms) {
        Ok(pm) => match index(0, pm) {
            Ok(items) => match decision_items(envs, items) {
                Ok(its) => match decision_path::lower_items(envs, &its) {
                    Ok(c) => decision_code3(envs, c),
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(r) => Err(r),
    }
}
