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

//! Experimental: slicing a decoded program to fixed request variables.
//!
//! A host that always serves one principal (or one action, or one resource) can drop the code that
//! only runs for another value of that variable. [`slice_program`] takes the decoded, unfused
//! program of a full policy set and the packed request that holds the fixed UIDs, and returns a
//! program that satisfies `wf` and that is smaller in memory. The design is
//! `docs/SLICING_DESIGN.md` §4.1.
//!
//! With a [`Pin`] (the pinned ancestors of the fixed entities, `docs/SLICING_DESIGN.md`
//! §13) the rewrite also drops an `in` window whose groups are neither the fixed UID nor one of its
//! pinned ancestors. [`slice_hier_matches`] checks, per request, that the store holds those ancestors.
//!
//! Three passes over the instruction array, in the order of the program (every jump goes forward):
//!
//! 1. *Rewrite and mark.* An instruction that is marked (pc 0, and the successors of a marked
//!    instruction) is rewritten: a `jmpuid` or `jmpact` on a fixed variable becomes a `jmp` to the
//!    target the VM would take, and the four instructions `ldvar_ v; pshref uid a; eqcell; jmpfal t`
//!    with `v` fixed and the UID at `a` not equal to the fixed one become `jmp t`; so do the
//!    windows `ldvar_ v; pshref uid a; in; jmpfal t` and `ldvar_ v; pshref uid a1 .. pshref uid an;
//!    mkset n; in; jmpfal t` when no `ai` is the fixed UID or one of its pinned ancestors. A
//!    `pshbool c; jmpfal t` (or `jmptru t`) becomes the `jmp` the branch takes, so that the
//!    instructions of the branch that is not taken are not marked. Then the successors of the
//!    instruction are marked, and a `setres k` or `seterr k` marks the slot `k` as used.
//! 2. *Elide and count.* [`elide_jumps`] picks the marked `jmp t` that have no kept instruction
//!    between them and `t`: the kept instruction that follows such a `jmp` is the one at `t` or one
//!    that the `jmp` reaches in the same way, so a jump or a fall-through that reaches the `jmp`
//!    reaches the same instruction without it. These are not copied. Then `newpc[pc]` is the
//!    number of kept instructions before `pc`, `rank[k]` the number of used slots before `k`.
//! 3. *Emit.* Each kept instruction is moved to a new vector with its jump targets mapped through
//!    `newpc` and its slot through `rank`. The pass checks that the marked set is closed under the
//!    successors, that every slot written is used, that every kept instruction is marked, and that
//!    every marked instruction that is not kept is a `jmp t` to a later marked `t` with
//!    `newpc[t] == newpc[pc]` (and a kept instruction at or after `t`). The correctness of the
//!    result does not depend on pass 1 having marked the least closed set or on `elide_jumps`
//!    having chosen the largest elision: a wrong choice returns an error.
//!
//! The literal arena is moved unchanged. The heights, the stack bound and the lookup flags are
//! those of the input, restricted to the kept instructions, so `wf` of the output is proved from
//! `wf` of the input (`lemma_rewrite_wf_at`, `lemma_compact_wf_at`) and `verify` does not run again.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::exec::{Entities, Vars, cell_eq, cref, jmp_act, jmp_uid};
use crate::index::{SortedIndex, rd_at};
#[cfg(verus_keep_ghost)]
use crate::index::{spec_anc_find, spec_entity, spec_rd_at};
use crate::mem::{SEG_REQUEST, SEG_SHIFT, TAG_UID, off, tag_at, uid_eq, uid_key};
#[cfg(verus_keep_ghost)]
use crate::mem::{spec_off, spec_uid_len};
use crate::prog::*;

/// The request variables that the program is sliced by.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub struct SliceFix {
    pub principal: bool,
    pub action: bool,
    pub resource: bool,
}

/// The ancestors of the fixed entities, as addresses of UIDs in the request `rq0` that holds the fixed
/// UIDs: one list per variable (only the lists of fixed variables are read). With `hier` the lists
/// are the transitive closure of the entity's ancestors, without duplicates, and an empty list means
/// no ancestors. Without `hier` (`Pin::default()`) the lists are not read by the rewrite, `in` windows
/// are kept, and [`slice_program`] drops the same code as before the pin existed.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default, PartialEq, Eq))]
pub struct Pin {
    pub hier: bool,
    pub principal: Vec<u32>,
    pub action: Vec<u32>,
    pub resource: Vec<u32>,
}

/// Why [`slice_program`] refused its input.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum SliceError {
    /// A reachable instruction is a superinstruction: the input was fused. The decoder never
    /// produces one.
    Fused(usize),
    /// A reachable `setres k` or `seterr k` with `k` not below the number of policies.
    Slot(usize, u32),
    /// The address of a fixed variable in the fixed request is not a UID in the request segment
    /// (0 principal, 1 action, 2 resource).
    Vars(u8),
    /// A pinned ancestor of a fixed variable (0 principal, 1 action, 2 resource) is not a UID in the
    /// request segment, or two of its pinned ancestors are equal.
    Pin(u8),
    /// The program has `NO_HEIGHT` or more instructions, or there are more than `u32::MAX`
    /// policies.
    Size,
    /// The marked set was not closed (a bug of pass 1; no program is returned).
    Internal(usize),
}

/// The result of [`slice_program`]: the program, and for each kept policy its effect byte and its
/// position in the input's list of policies (`effects[j] == old_effects[keep[j]]`, `keep` strictly
/// increasing).
pub struct Sliced {
    pub prog: Program,
    pub effects: Vec<u8>,
    pub keep: Vec<u32>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The number of marked entries of `s` below `k`.
pub open spec fn cnt(s: Seq<bool>, k: int) -> int
    decreases k
{
    if k <= 0 { 0 } else { cnt(s, k - 1) + (if s[k - 1] { 1int } else { 0int }) }
}

pub proof fn lemma_cnt_bounds(s: Seq<bool>, k: int)
    requires 0 <= k <= s.len(),
    ensures 0 <= cnt(s, k) <= k,
    decreases k,
{
    if k > 0 {
        lemma_cnt_bounds(s, k - 1);
    }
}

pub proof fn lemma_cnt_mono(s: Seq<bool>, a: int, b: int)
    requires 0 <= a <= b <= s.len(),
    ensures cnt(s, a) <= cnt(s, b),
    decreases b - a,
{
    if a < b {
        lemma_cnt_mono(s, a, b - 1);
    }
}

/// A marked entry `a` and a later marked entry `b`: the count at `b` is above the count at `a`,
/// and the count at `b` is below the total.
pub proof fn lemma_cnt_lt(s: Seq<bool>, a: int, b: int)
    requires 0 <= a < b < s.len(), s[a], s[b],
    ensures cnt(s, a) < cnt(s, b), cnt(s, b) < cnt(s, s.len() as int),
{
    lemma_cnt_mono(s, a + 1, b);
    lemma_cnt_mono(s, b + 1, s.len() as int);
}

/// A marked entry `a` and a later position `b` (at most the length): the count at `b` is above
/// the count at `a`.
pub proof fn lemma_cnt_after(s: Seq<bool>, a: int, b: int)
    requires 0 <= a < b <= s.len(), s[a],
    ensures cnt(s, a) < cnt(s, b),
{
    lemma_cnt_mono(s, a + 1, b);
}

/// A marked entry `b` has a count below the total.
pub proof fn lemma_cnt_total(s: Seq<bool>, b: int)
    requires 0 <= b < s.len(), s[b],
    ensures cnt(s, b) + 1 == cnt(s, b + 1), cnt(s, b) < cnt(s, s.len() as int),
{
    lemma_cnt_mono(s, b + 1, s.len() as int);
}

/// Every position below the total is the count of a marked entry below `k`.
pub proof fn lemma_cnt_surj(s: Seq<bool>, k: int, j: int)
    requires 0 <= k <= s.len(), 0 <= j < cnt(s, k),
    ensures exists|q: int| 0 <= q < k && s[q] && cnt(s, q) == j,
    decreases k,
{
    if k > 0 {
        if j < cnt(s, k - 1) {
            lemma_cnt_surj(s, k - 1, j);
        } else {
            assert(s[k - 1]);
            assert(cnt(s, k - 1) == j);
        }
    }
}

/// Is variable `v` one of the fixed ones?
pub open spec fn fixed(fx: SliceFix, v: Var) -> bool {
    match v {
        Var::Principal => fx.principal,
        Var::Action => fx.action,
        Var::Resource => fx.resource,
        Var::Context => false,
    }
}

/// A superinstruction.
pub open spec fn is_super(op: Op) -> bool {
    op matches Op::VarAttr(_, _, _, _) || op matches Op::EqLit(_, _, _) || op matches Op::LtInt(_, _)
        || op matches Op::LeInt(_, _) || op matches Op::SetResLit(_, _, _)
        || op matches Op::VarEqLit(_, _, _, _)
}

/// `t` is the target of a table entry or its default.
pub open spec fn table_target_of(tbl: Seq<(u32, u32, u32)>, d: u32, t: u32) -> bool {
    t == d || exists|i: int| 0 <= i < tbl.len() && (#[trigger] tbl[i]).1 == t
}

/// `op` is `pshref uid a`.
pub open spec fn is_uid_ref(op: Op) -> bool {
    op matches Op::PushRef(tag, _) && tag == TAG_UID
}

/// The pair `a; b` at `q` is `pshbool c; jmpfal t` or `pshbool c; jmptru t`, and `u` is where the
/// pair goes on: the target `t` if the branch is taken for `c`, otherwise `q + 2`. The pair leaves
/// the stack as it found it.
pub open spec fn fold_to(a: Op, b: Op, q: int, u: u32) -> bool {
    match a {
        Op::PushBool(c) => match b {
            Op::JmpFalse(t) => if c { u as int == q + 2 } else { u == t },
            Op::JmpTrue(t) => if c { u == t } else { u as int == q + 2 },
            _ => false,
        },
        _ => false,
    }
}

/// The window at `q` of `ops0` is `ldvar_ v; pshref uid a; in; jmpfal t` with `v` fixed.
pub open spec fn in_single(ops0: Seq<Op>, q: int, fx: SliceFix, t: u32) -> bool {
    q + 3 < ops0.len()
        && (ops0[q] matches Op::LoadVar(v) && fixed(fx, v))
        && is_uid_ref(ops0[q + 1])
        && (ops0[q + 2] matches Op::In)
        && ops0[q + 3] == Op::JmpFalse(t)
}

/// The window at `q` of `ops0` is `ldvar_ v; pshref uid a1; ..; pshref uid an; mkset n; in; jmpfal t`
/// with `v` fixed and `n >= 1`.
pub open spec fn in_set(ops0: Seq<Op>, q: int, fx: SliceFix, n: int, t: u32) -> bool {
    1 <= n && q + n + 3 < ops0.len()
        && (ops0[q] matches Op::LoadVar(v) && fixed(fx, v))
        && (forall|k: int| 1 <= k <= n ==> is_uid_ref(#[trigger] ops0[q + k]))
        && ops0[q + n + 1] == Op::MkSet(n as u32)
        && (ops0[q + n + 2] matches Op::In)
        && ops0[q + n + 3] == Op::JmpFalse(t)
}

/// Instruction `q` of `ops` is instruction `q` of `ops0`, or the rewrite of §4.1 for the fixed
/// variables `fx`: a jump over a failed scope test (an `==` window, or an `in` window of §13), a
/// table jump on a fixed variable, or the jump that a `pshbool; jmpfal` (`jmptru`) pair takes.
#[verifier::opaque]
pub open spec fn rewrite_at_ok(ops0: Seq<Op>, ops: Seq<Op>, q: int, fx: SliceFix) -> bool {
    ||| ops[q] == ops0[q]
    ||| (q + 3 < ops0.len()
        && (ops0[q] matches Op::LoadVar(v) && fixed(fx, v))
        && (ops0[q + 1] matches Op::PushRef(tag, _) && tag == TAG_UID)
        && (ops0[q + 2] matches Op::Eq)
        && (ops0[q + 3] matches Op::JmpFalse(t) && ops[q] == Op::Jmp(t)))
    ||| (exists|t: u32| in_single(ops0, q, fx, t) && ops[q] == Op::Jmp(t))
    ||| (exists|n: int, t: u32| in_set(ops0, q, fx, n, t) && ops[q] == Op::Jmp(t))
    ||| (ops0[q] matches Op::JmpAct(tbl, d) && fx.action
        && (ops[q] matches Op::Jmp(t) && table_target_of(tbl@, d, t)))
    ||| (ops0[q] matches Op::JmpUid(v, tbl, d) && fixed(fx, v)
        && (ops[q] matches Op::Jmp(t) && table_target_of(tbl@, d, t)))
    ||| (q + 1 < ops0.len() && (ops[q] matches Op::Jmp(u) && fold_to(ops0[q], ops0[q + 1], q, u)))
}

/// `rewrite_at_ok` at `q` reads `ops0` from `q` on only.
pub proof fn lemma_rewrite_ok_same(a: Seq<Op>, b: Seq<Op>, ops: Seq<Op>, q: int, fx: SliceFix)
    requires
        0 <= q < a.len(), a.len() == b.len(),
        forall|k: int| q <= k < a.len() ==> a[k] == b[k],
        rewrite_at_ok(a, ops, q, fx),
    ensures
        rewrite_at_ok(b, ops, q, fx),
{
    reveal(rewrite_at_ok);
    if exists|t: u32| in_single(a, q, fx, t) && ops[q] == Op::Jmp(t) {
        let t = choose|t: u32| in_single(a, q, fx, t) && ops[q] == Op::Jmp(t);
        assert(in_single(b, q, fx, t));
    }
    if exists|n: int, t: u32| in_set(a, q, fx, n, t) && ops[q] == Op::Jmp(t) {
        let (n, t) = choose|n: int, t: u32| #[trigger] in_set(a, q, fx, n, t) && ops[q] == Op::Jmp(t);
        assert forall|k: int| 1 <= k <= n implies is_uid_ref(#[trigger] b[q + k]) by {
            assert(is_uid_ref(a[q + k]));
            assert(a[q + k] == b[q + k]);
        }
        assert(in_set(b, q, fx, n, t));
    }
}

/// A run of `k` `pshref` from `p` raises the height by `k`.
pub proof fn lemma_ref_run(ops0: Seq<Op>, hs: Seq<u32>, cap: int, p: int, k: int)
    requires
        hs.len() == ops0.len(), cap < NO_HEIGHT, 0 <= p, 0 <= k, p + k < ops0.len(),
        hs[p] != NO_HEIGHT,
        forall|j: int| p <= j < p + k ==> is_uid_ref(#[trigger] ops0[j]) && wf_at(ops0, hs, cap, j),
    ensures
        hs[p + k] == hs[p] + k,
        hs[p + k] != NO_HEIGHT,
    decreases k,
{
    if k > 0 {
        lemma_effect(&ops0[p]);
        assert(is_uid_ref(ops0[p]) && wf_at(ops0, hs, cap, p));
        assert(hs[p + 1] == hs[p] + 1);
        assert(hs[p + 1] != NO_HEIGHT);
        lemma_ref_run(ops0, hs, cap, p + 1, k - 1);
    }
}

/// The rewrite of one instruction keeps `wf_at`: a window `ldvar_; pshref; eqcell; jmpfal t` (or the
/// `in` windows) is at the same height at its first instruction and at the target of its last, and a
/// table jump has the height of every target. `wf_at` holds at every instruction of `ops0`.
pub proof fn lemma_rewrite_wf_at(ops0: Seq<Op>, ops: Seq<Op>, hs: Seq<u32>, cap: int, q: int, fx: SliceFix)
    requires
        0 <= q < ops0.len(), ops.len() == ops0.len(), hs.len() == ops0.len(), cap < NO_HEIGHT,
        forall|r: int| 0 <= r < ops0.len() ==> #[trigger] wf_at(ops0, hs, cap, r),
        rewrite_at_ok(ops0, ops, q, fx),
    ensures
        wf_at(ops, hs, cap, q),
{
    reveal(rewrite_at_ok);
    assert(wf_at(ops0, hs, cap, q));
    lemma_effect(&ops0[q]);
    lemma_effect(&ops[q]);
    if ops[q] != ops0[q] {
        if q + 3 < ops0.len() && (ops0[q] matches Op::LoadVar(_)) && (ops0[q + 3] matches Op::JmpFalse(_)) {
            lemma_effect(&ops0[q + 1]);
            lemma_effect(&ops0[q + 2]);
            lemma_effect(&ops0[q + 3]);
            assert(wf_at(ops0, hs, cap, q));
            assert(wf_at(ops0, hs, cap, q + 1));
            assert(wf_at(ops0, hs, cap, q + 2));
            assert(wf_at(ops0, hs, cap, q + 3));
        }
        if q + 1 < ops0.len() && (ops0[q] matches Op::PushBool(_)) && (ops0[q + 1] matches Op::JmpFalse(_) || ops0[q + 1] matches Op::JmpTrue(_)) {
            lemma_effect(&ops0[q + 1]);
            assert(wf_at(ops0, hs, cap, q));
            assert(wf_at(ops0, hs, cap, q + 1));
            if hs[q] != NO_HEIGHT {
                assert(hs[q + 1] == hs[q] + 1);
                assert(hs[q + 1] != NO_HEIGHT);
            }
        }
        if exists|n: int, t: u32| in_set(ops0, q, fx, n, t) && ops[q] == Op::Jmp(t) {
            let (n, t) = choose|n: int, t: u32| #[trigger] in_set(ops0, q, fx, n, t) && ops[q] == Op::Jmp(t);
            assert(wf_at(ops0, hs, cap, q));
            if hs[q] != NO_HEIGHT {
                lemma_effect(&ops0[q]);
                assert(hs[q + 1] == hs[q] + 1);
                assert forall|j: int| q + 1 <= j < q + 1 + n implies
                    is_uid_ref(#[trigger] ops0[j]) && wf_at(ops0, hs, cap, j) by {
                    assert(1 <= j - q <= n);
                    assert(is_uid_ref(ops0[q + (j - q)]));
                }
                lemma_ref_run(ops0, hs, cap, q + 1, n);
                assert(hs[q + n + 1] == hs[q] + n + 1);
                lemma_effect(&ops0[q + n + 1]);
                lemma_effect(&ops0[q + n + 2]);
                lemma_effect(&ops0[q + n + 3]);
                assert(wf_at(ops0, hs, cap, q + n + 1));
                assert(hs[q + n + 2] == hs[q] + 2);
                assert(hs[q + n + 2] != NO_HEIGHT);
                assert(wf_at(ops0, hs, cap, q + n + 2));
                assert(hs[q + n + 3] == hs[q] + 1);
                assert(hs[q + n + 3] != NO_HEIGHT);
                assert(wf_at(ops0, hs, cap, q + n + 3));
                assert(hs[t as int] == hs[q]);
                assert(q < t);
            }
        }
    }
}

/// Every successor of `op` at `pc` is in range and marked, and `op` is not a superinstruction.
pub open spec fn succ_cov(op: Op, pc: int, reach: Seq<bool>) -> bool {
    match op {
        Op::Jmp(t) => t < reach.len() && reach[t as int],
        Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) =>
            t < reach.len() && reach[t as int] && pc + 1 < reach.len() && reach[pc + 1],
        Op::JmpAct(tbl, d) =>
            (forall|i: int| 0 <= i < tbl.len() ==>
                (#[trigger] tbl[i]).1 < reach.len() && reach[tbl[i].1 as int])
            && d < reach.len() && reach[d as int],
        Op::JmpUid(_, tbl, d) =>
            (forall|i: int| 0 <= i < tbl.len() ==>
                (#[trigger] tbl[i]).1 < reach.len() && reach[tbl[i].1 as int])
            && d < reach.len() && reach[d as int],
        Op::Ret | Op::Raise(_) | Op::Halt => true,
        Op::VarAttr(_, _, _, _) | Op::EqLit(_, _, _) | Op::LtInt(_, _) | Op::LeInt(_, _)
        | Op::SetResLit(_, _, _) | Op::VarEqLit(_, _, _, _) => false,
        _ => pc + 1 < reach.len() && reach[pc + 1],
    }
}

/// The jump targets of `op` are below `nl`.
pub open spec fn tgt_lt(op: Op, nl: int) -> bool {
    match op {
        Op::Jmp(t) | Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => t < nl,
        Op::JmpAct(tbl, d) =>
            (forall|i: int| 0 <= i < tbl.len() ==> (#[trigger] tbl[i]).1 < nl) && d < nl,
        Op::JmpUid(_, tbl, d) =>
            (forall|i: int| 0 <= i < tbl.len() ==> (#[trigger] tbl[i]).1 < nl) && d < nl,
        _ => true,
    }
}

/// The result slot of `op`, if it writes one, is below `rl`.
pub open spec fn slot_lt(op: Op, rl: int) -> bool {
    match op {
        Op::SetRes(k) | Op::SetErr(k) => k < rl,
        _ => true,
    }
}

pub proof fn lemma_cov_tgt(op: Op, pc: int, reach: Seq<bool>)
    requires succ_cov(op, pc, reach),
    ensures tgt_lt(op, reach.len() as int),
{
}

/// `b` is `a` with its jump targets mapped through `newpc` and its slot through `rank`.
pub open spec fn retarget_rel(a: Op, b: Op, newpc: Seq<u32>, rank: Seq<u32>) -> bool {
    match a {
        Op::Jmp(t) => b == Op::Jmp(newpc[t as int]),
        Op::JmpFalse(t) => b == Op::JmpFalse(newpc[t as int]),
        Op::JmpTrue(t) => b == Op::JmpTrue(newpc[t as int]),
        Op::TryBeg(t) => b == Op::TryBeg(newpc[t as int]),
        Op::SetRes(k) => b == Op::SetRes(rank[k as int]),
        Op::SetErr(k) => b == Op::SetErr(rank[k as int]),
        Op::JmpAct(tbl, d) => match b {
            Op::JmpAct(tbl2, d2) => d2 == newpc[d as int] && tbl2.len() == tbl.len()
                && forall|i: int| 0 <= i < tbl.len() ==>
                    #[trigger] tbl2[i] == (tbl[i].0, newpc[tbl[i].1 as int], tbl[i].2),
            _ => false,
        },
        Op::JmpUid(v, tbl, d) => match b {
            Op::JmpUid(v2, tbl2, d2) => v2 == v && d2 == newpc[d as int] && tbl2.len() == tbl.len()
                && forall|i: int| 0 <= i < tbl.len() ==>
                    #[trigger] tbl2[i] == (tbl[i].0, newpc[tbl[i].1 as int], tbl[i].2),
            _ => false,
        },
        _ => b == a,
    }
}

/// `op` at `k` is a `jmp t` to a later marked `t` that has the same image as `k`: the pair of
/// `k` and `t` of the elision.
pub open spec fn elided_rel(op: Op, k: int, reach: Seq<bool>, newpc: Seq<u32>) -> bool {
    match op {
        Op::Jmp(t) => k < t && t < reach.len() && reach[t as int] && newpc.len() == reach.len()
            && 0 <= k < newpc.len() && newpc[t as int] == newpc[k],
        _ => false,
    }
}

/// What the emit pass establishes of a marked `k`: its image exists, it is closed under the
/// successors, and it is either kept (moved, with its height and its renaming) or elided.
pub open spec fn compact_ok(
    ops1: Seq<Op>, hs: Seq<u32>, reach: Seq<bool>, kept: Seq<bool>, newpc: Seq<u32>, rank: Seq<u32>,
    ops2: Seq<Op>, hs2: Seq<u32>, k: int,
) -> bool {
    &&& newpc[k] < ops2.len()
    &&& succ_cov(ops1[k], k, reach)
    &&& if kept[k] {
        &&& hs2[newpc[k] as int] == hs[k]
        &&& retarget_rel(ops1[k], ops2[newpc[k] as int], newpc, rank)
    } else {
        elided_rel(ops1[k], k, reach, newpc)
    }
}

/// A marked `k` with a height has, at its image, the height `hs[k]`: for a kept `k` this is the
/// height that was copied, for an elided `k` it is that of the later `jmp` target with the same
/// image (`wf_at` of a `jmp` has the height of its target).
pub proof fn lemma_elided_hs(
    ops1: Seq<Op>, hs: Seq<u32>, cap: int, reach: Seq<bool>, kept: Seq<bool>, newpc: Seq<u32>,
    rank: Seq<u32>, ops2: Seq<Op>, hs2: Seq<u32>, k: int,
)
    requires
        hs.len() == ops1.len(), reach.len() == ops1.len(), kept.len() == ops1.len(),
        newpc.len() == ops1.len(), ops2.len() == hs2.len(), cap < NO_HEIGHT,
        forall|r: int| 0 <= r < ops1.len() ==> #[trigger] wf_at(ops1, hs, cap, r),
        forall|j: int| 0 <= j < ops1.len() && reach[j] ==>
            #[trigger] compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, j),
        0 <= k < ops1.len(), reach[k], hs[k] != NO_HEIGHT,
    ensures
        hs2[newpc[k] as int] == hs[k],
    decreases ops1.len() - k,
{
    assert(compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, k));
    if !kept[k] {
        let t = match ops1[k] { Op::Jmp(t) => t, _ => 0 };
        assert(ops1[k] == Op::Jmp(t));
        lemma_effect(&ops1[k]);
        assert(wf_at(ops1, hs, cap, k));
        assert(hs[t as int] == hs[k]);
        lemma_elided_hs(ops1, hs, cap, reach, kept, newpc, rank, ops2, hs2, t as int);
    }
}

/// The successors of the kept instruction at `q` of `ops1` are marked and have images, and the
/// image of `q` has the height and the successors' images that `wf_at` asks.
pub proof fn lemma_compact_wf_at(
    ops1: Seq<Op>, hs: Seq<u32>, cap: int, reach: Seq<bool>, kept: Seq<bool>, newpc: Seq<u32>,
    rank: Seq<u32>, ops2: Seq<Op>, hs2: Seq<u32>, q: int,
)
    requires
        hs.len() == ops1.len(), reach.len() == ops1.len(), kept.len() == ops1.len(),
        newpc.len() == ops1.len(), cap < NO_HEIGHT,
        forall|k: int| 0 <= k < ops1.len() ==> #[trigger] newpc[k] == cnt(kept, k),
        ops2.len() == hs2.len(), ops2.len() == cnt(kept, ops1.len() as int),
        forall|r: int| 0 <= r < ops1.len() ==> #[trigger] wf_at(ops1, hs, cap, r),
        forall|j: int| 0 <= j < ops1.len() && reach[j] ==>
            #[trigger] compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, j),
        0 <= q < ops1.len(), reach[q], kept[q],
    ensures
        wf_at(ops2, hs2, cap, newpc[q] as int),
{
    let n = ops1.len() as int;
    let j = newpc[q] as int;
    let op = ops1[q];
    let op2 = ops2[j];
    assert(compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, q));
    assert(hs2[j] == hs[q]);
    assert(retarget_rel(op, op2, newpc, rank));
    assert(wf_at(ops1, hs, cap, q));
    lemma_effect(&op);
    lemma_effect(&op2);
    lemma_cnt_total(kept, q);
    if hs[q] != NO_HEIGHT {
        let (pop, push) = spec_effect(&op);
        let h2 = hs[q] - pop + push;
        // every marked successor of `q` has its image at the height `h2`
        assert forall|s: int| 0 <= s < n && reach[s] && hs[s] == h2 implies hs2[newpc[s] as int] == h2 by {
            lemma_elided_hs(ops1, hs, cap, reach, kept, newpc, rank, ops2, hs2, s);
        }
        assert forall|s: int| 0 <= s < n && reach[s] implies newpc[s] < ops2.len() by {
            assert(compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, s));
        }
        match op {
            Op::Jmp(t) | Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => {
                assert(t < ops1.len() && reach[t as int]);
                assert(q < t);
                lemma_cnt_after(kept, q, t as int);
                if !(op matches Op::Jmp(_)) {
                    assert(reach[q + 1]);
                    assert(newpc[q + 1] == newpc[q] + 1);
                }
            },
            Op::JmpAct(tbl, d) | Op::JmpUid(_, tbl, d) => {
                assert(d < ops1.len() && reach[d as int]);
                lemma_cnt_after(kept, q, d as int);
                assert forall|i: int| 0 <= i < tbl.len() implies
                    q < (#[trigger] tbl[i]).1 && tbl[i].1 < ops1.len() && reach[tbl[i].1 as int] by {
                }
                assert forall|i: int| 0 <= i < tbl.len() implies
                    newpc[q] < newpc[tbl[i].1 as int] by {
                    lemma_cnt_after(kept, q, tbl[i].1 as int);
                }
            },
            _ => {
                if !((op matches Op::Ret) || (op matches Op::Raise(_)) || (op matches Op::Halt)) {
                    assert(reach[q + 1]);
                    assert(newpc[q + 1] == newpc[q] + 1);
                }
            },
        }
        match op {
            Op::JmpAct(tbl, d) => {
                if let Op::JmpAct(tbl2, d2) = op2 {
                    assert forall|i: int| 0 <= i < tbl2.len() implies
                        j < (#[trigger] tbl2[i]).1 < ops2.len() && hs2[tbl2[i].1 as int] == h2 by {
                        assert(tbl2[i] == (tbl[i].0, newpc[tbl[i].1 as int], tbl[i].2));
                    }
                }
            },
            Op::JmpUid(_, tbl, d) => {
                if let Op::JmpUid(_, tbl2, d2) = op2 {
                    assert forall|i: int| 0 <= i < tbl2.len() implies
                        j < (#[trigger] tbl2[i]).1 < ops2.len() && hs2[tbl2[i].1 as int] == h2 by {
                        assert(tbl2[i] == (tbl[i].0, newpc[tbl[i].1 as int], tbl[i].2));
                    }
                }
            },
            _ => {},
        }
    }
}

/// The wf of the sliced program: the rewrite keeps `wf_at` (`lemma_rewrite_wf_at`) and the compaction
/// keeps it (`lemma_compact_wf_at`).
pub proof fn lemma_slice_wf(
    ops0: Seq<Op>, ops1: Seq<Op>, hs: Seq<u32>, cap: int, reach: Seq<bool>, kept: Seq<bool>,
    newpc: Seq<u32>, rank: Seq<u32>, ops2: Seq<Op>, hs2: Seq<u32>, fx: SliceFix,
)
    requires
        ops0.len() > 0, ops1.len() == ops0.len(), hs.len() == ops0.len(), reach.len() == ops0.len(),
        kept.len() == ops0.len(),
        newpc.len() == ops0.len(), cap < NO_HEIGHT, hs[0] == 0, reach[0],
        forall|r: int| 0 <= r < ops0.len() ==> #[trigger] wf_at(ops0, hs, cap, r),
        forall|r: int| 0 <= r < ops0.len() ==> #[trigger] rewrite_at_ok(ops0, ops1, r, fx),
        forall|k: int| 0 <= k < ops0.len() ==> #[trigger] newpc[k] == cnt(kept, k),
        ops2.len() == hs2.len(), ops2.len() == cnt(kept, ops0.len() as int),
        forall|k: int| 0 <= k < ops0.len() && kept[k] ==> reach[k],
        forall|k: int| 0 <= k < ops0.len() && reach[k] ==>
            #[trigger] compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, k),
    ensures
        ops2.len() > 0,
        hs2[0] == 0,
        forall|q: int| 0 <= q < ops2.len() ==> #[trigger] wf_at(ops2, hs2, cap, q),
{
    let n = ops0.len() as int;
    assert forall|r: int| 0 <= r < n implies #[trigger] wf_at(ops1, hs, cap, r) by {
        lemma_rewrite_wf_at(ops0, ops1, hs, cap, r, fx);
    }
    assert(newpc[0] == cnt(kept, 0));
    assert(cnt(kept, 0) == 0);
    assert(compact_ok(ops1, hs, reach, kept, newpc, rank, ops2, hs2, 0));
    assert(newpc[0] < ops2.len());
    lemma_elided_hs(ops1, hs, cap, reach, kept, newpc, rank, ops2, hs2, 0);
    assert forall|q: int| 0 <= q < ops2.len() implies #[trigger] wf_at(ops2, hs2, cap, q) by {
        lemma_cnt_bounds(kept, n);
        lemma_cnt_surj(kept, n, q);
        let k = choose|k: int| 0 <= k < n && kept[k] && cnt(kept, k) == q;
        assert(newpc[k] == q);
        assert(reach[k]);
        lemma_compact_wf_at(ops1, hs, cap, reach, kept, newpc, rank, ops2, hs2, k);
    }
}

} // verus!

/// `fixed(fx, v)`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == fixed(*fx, v)))]
#[inline(always)]
fn fixed_var(fx: &SliceFix, v: Var) -> bool {
    match v {
        Var::Principal => fx.principal,
        Var::Action => fx.action,
        Var::Resource => fx.resource,
        Var::Context => false,
    }
}

/// The address of the request variable `v`.
#[inline(always)]
fn var_addr(vars: &Vars, v: Var) -> u32 {
    match v {
        Var::Principal => vars.principal,
        Var::Action => vars.action,
        Var::Resource => vars.resource,
        Var::Context => vars.context,
    }
}

/// The window `a; b; c; d` is `ldvar_ v; pshref uid r; eqcell; jmpfal t` with `v` fixed and the UID at
/// `r` of `lits` not the fixed one: the jump target `t`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res matches Some(t) ==>
            (*a matches Op::LoadVar(v) && fixed(*fx, v))
            && (*b matches Op::PushRef(tag, _) && tag == TAG_UID)
            && (*c matches Op::Eq)
            && (*d matches Op::JmpFalse(t2) && t2 == t),
))]
fn window_at(
    a: &Op,
    b: &Op,
    c: &Op,
    d: &Op,
    lits: &Vec<u8>,
    rq0: &Vec<u8>,
    vars0: &Vars,
    fx: &SliceFix,
) -> Option<u32> {
    match a {
        Op::LoadVar(v) => match b {
            Op::PushRef(tag, r) => match c {
                Op::Eq => match d {
                    Op::JmpFalse(t) => {
                        if fixed_var(fx, *v) && *tag == TAG_UID {
                            let e: Vec<u8> = Vec::new();
                            let same = cell_eq(
                                &e,
                                rq0,
                                lits,
                                &e,
                                cref(TAG_UID, var_addr(vars0, *v)),
                                cref(TAG_UID, *r),
                            );
                            if same { None } else { Some(*t) }
                        } else {
                            None
                        }
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// The pinned ancestors of the fixed variable `v` (the empty list for the context).
#[inline(always)]
fn pin_of(pin: &Pin, v: Var) -> &Vec<u32> {
    match v {
        Var::Principal => &pin.principal,
        Var::Action => &pin.action,
        Var::Resource => &pin.resource,
        Var::Context => &pin.principal,
    }
}

/// Can the test `u in g` be true under the pin: is `g` (a UID literal at `g` of `lits`) the fixed UID
/// at `u` of `rq0`, or one of the pinned ancestors `pins` (addresses in `rq0`)? `op_in` is true on
/// exactly these (`uid_eq`, then the ancestors of the entity of `u`).
fn may_hold(rq0: &Vec<u8>, lits: &Vec<u8>, u: u32, pins: &Vec<u32>, g: u32) -> bool {
    let e: Vec<u8> = Vec::new();
    if cell_eq(&e, rq0, lits, &e, cref(TAG_UID, u), cref(TAG_UID, g)) {
        return true;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= pins.len(),
        decreases pins.len() - i
    ))]
    while i < pins.len() {
        if cell_eq(&e, rq0, lits, &e, cref(TAG_UID, pins[i]), cref(TAG_UID, g)) {
            return true;
        }
        i += 1;
    }
    false
}

/// The run of `pshref uid g` from `s` of `ops`: its length `j`, and whether no `g` in it is the
/// fixed UID at `u` of `rq0` or one of its pinned ancestors `pins` (`may_hold` is false on each).
/// The run stops at the first instruction that is not a `pshref uid`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s <= ops.len(),
    ensures
        s + r.0 <= ops.len(),
        forall|k: int| 0 <= k < r.0 ==> is_uid_ref(#[trigger] ops@[s as int + k]),
))]
fn ref_run(
    ops: &Vec<Op>,
    s: usize,
    lits: &Vec<u8>,
    rq0: &Vec<u8>,
    u: u32,
    pins: &Vec<u32>,
) -> (usize, bool) {
    let n = ops.len();
    let mut j: usize = 0;
    let mut out = true;
    let mut go = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == ops.len(), s + j <= n,
            forall|k: int| 0 <= k < j ==> is_uid_ref(#[trigger] ops@[s as int + k]),
        decreases 2 * (n - s - j) + if go { 1int } else { 0int }
    ))]
    while go && s + j < n {
        match &ops[s + j] {
            Op::PushRef(tag, g) => {
                if *tag == TAG_UID {
                    if may_hold(rq0, lits, u, pins, *g) {
                        out = false;
                    }
                    j += 1;
                } else {
                    go = false;
                }
            }
            _ => {
                go = false;
            }
        }
    }
    (j, out)
}

/// The `in` window at `pc` (`ldvar_ v; pshref uid a; in; jmpfal t`, or the set form with `n` refs and
/// `mkset n`) with `v` fixed, and no group tested is the fixed UID or one of its pinned ancestors:
/// the jump target `t`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pc < ops.len(),
    ensures
        res matches Some(t) ==> in_single(ops@, pc as int, *fx, t)
            || exists|n: int| in_set(ops@, pc as int, *fx, n, t),
))]
fn in_window_at(
    ops: &Vec<Op>,
    pc: usize,
    lits: &Vec<u8>,
    rq0: &Vec<u8>,
    vars0: &Vars,
    pin: &Pin,
    fx: &SliceFix,
) -> Option<u32> {
    if !pin.hier {
        return None;
    }
    let n = ops.len();
    let v = match &ops[pc] {
        Op::LoadVar(v) => *v,
        _ => return None,
    };
    if !fixed_var(fx, v) {
        return None;
    }
    let u = var_addr(vars0, v);
    let pins = pin_of(pin, v);
    let (j, out) = ref_run(ops, pc + 1, lits, rq0, u, pins);
    proof! {
        assert forall|k: int| 1 <= k <= j implies is_uid_ref(#[trigger] ops@[pc as int + k]) by {
            assert(ops@[pc as int + k] == ops@[(pc + 1) as int + (k - 1)]);
        }
    }
    if !out || j == 0 {
        return None;
    }
    let p = pc + 1 + j;
    if n - p < 2 {
        return None;
    }
    match &ops[p] {
        Op::In => {
            if j == 1 {
                match &ops[p + 1] {
                    Op::JmpFalse(t) => {
                        proof! { assert(in_single(ops@, pc as int, *fx, *t)); }
                        Some(*t)
                    }
                    _ => None,
                }
            } else {
                None
            }
        }
        Op::MkSet(m) => {
            if *m as usize == j && n - p > 2 {
                match &ops[p + 1] {
                    Op::In => match &ops[p + 2] {
                        Op::JmpFalse(t) => {
                            proof! { assert(in_set(ops@, pc as int, *fx, j as int, *t)); }
                            Some(*t)
                        }
                        _ => None,
                    },
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The target of the table jump `op` on a fixed variable, by the VM's own search (`jmp_act`,
/// `jmp_uid`) on the fixed request.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res matches Some(t) ==> match *op {
            Op::JmpAct(tbl, d) => fx.action && table_target_of(tbl@, d, t),
            Op::JmpUid(v, tbl, d) => fixed(*fx, v) && table_target_of(tbl@, d, t),
            _ => false,
        },
))]
fn table_target(
    op: &Op,
    lits: &Vec<u8>,
    rq0: &Vec<u8>,
    vars0: &Vars,
    fx: &SliceFix,
) -> Option<u32> {
    match op {
        Op::JmpAct(tbl, d) => {
            if fx.action {
                let e: Vec<u8> = Vec::new();
                Some(jmp_act(&e, rq0, lits, &e, vars0.action, tbl, *d))
            } else {
                None
            }
        }
        Op::JmpUid(v, tbl, d) => {
            if fixed_var(fx, *v) {
                let e: Vec<u8> = Vec::new();
                Some(jmp_uid(&e, rq0, lits, &e, vars0, *v, tbl, *d))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `pc + 2`, the instruction after a two-instruction pair at `pc`, if it is a `u32`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res matches Some(u) ==> u as int == pc as int + 2,
))]
fn skip_pair(pc: usize) -> Option<u32> {
    if pc <= (u32::MAX as usize) - 2 {
        Some((pc + 2) as u32)
    } else {
        None
    }
}

/// The pair `a; b` at `pc` is `pshbool c; jmpfal t` or `pshbool c; jmptru t`: where it goes on
/// (`fold_to`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res matches Some(u) ==> fold_to(*a, *b, pc as int, u),
))]
fn fold_at(a: &Op, b: &Op, pc: usize) -> Option<u32> {
    match a {
        Op::PushBool(c) => match b {
            Op::JmpFalse(t) => {
                if *c {
                    skip_pair(pc)
                } else {
                    Some(*t)
                }
            }
            Op::JmpTrue(t) => {
                if *c {
                    Some(*t)
                } else {
                    skip_pair(pc)
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Rewrite instruction `pc` of `ops` (the window, the table jump or the constant branch), if it is one.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires pc < old(ops).len(),
    ensures
        final(ops).len() == old(ops).len(),
        forall|q: int| 0 <= q < old(ops).len() && q != pc ==> final(ops)[q] == old(ops)[q],
        rewrite_at_ok(old(ops)@, final(ops)@, pc as int, *fx),
))]
fn rewrite_at(
    ops: &mut Vec<Op>,
    pc: usize,
    lits: &Vec<u8>,
    rq0: &Vec<u8>,
    vars0: &Vars,
    pin: &Pin,
    fx: &SliceFix,
) {
    proof! { reveal(rewrite_at_ok); }
    let n = ops.len();
    let w = if n - pc > 3 {
        window_at(
            &ops[pc],
            &ops[pc + 1],
            &ops[pc + 2],
            &ops[pc + 3],
            lits,
            rq0,
            vars0,
            fx,
        )
    } else {
        None
    };
    match w {
        Some(t) => {
            ops[pc] = Op::Jmp(t);
        }
        None => match in_window_at(ops, pc, lits, rq0, vars0, pin, fx) {
            Some(t) => {
                ops[pc] = Op::Jmp(t);
            }
            None => {
                let t = table_target(&ops[pc], lits, rq0, vars0, fx);
                match t {
                    Some(t) => {
                        ops[pc] = Op::Jmp(t);
                    }
                    None => {
                        if pc + 1 < n {
                            match fold_at(&ops[pc], &ops[pc + 1], pc) {
                                Some(u) => {
                                    ops[pc] = Op::Jmp(u);
                                }
                                None => {}
                            }
                        }
                    }
                }
            }
        },
    }
}

/// Mark instruction `t`, if it exists.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(reach).len() == old(reach).len(),
))]
#[inline(always)]
fn mark_idx(reach: &mut Vec<bool>, t: usize) {
    if t < reach.len() {
        reach[t] = true;
    }
}

/// Mark the targets of the table `tbl` and its default `d`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(reach).len() == old(reach).len(),
))]
fn mark_table(reach: &mut Vec<bool>, tbl: &Vec<(u32, u32, u32)>, d: u32) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tbl.len(), reach.len() == old(reach).len(),
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        let (_, t, _) = tbl[i];
        mark_idx(reach, t as usize);
        i += 1;
    }
    mark_idx(reach, d as usize);
}

/// Mark the successors of `op` at `pc`, and the slot it writes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(reach).len() == old(reach).len(),
        final(used).len() == old(used).len(),
))]
fn mark_op(
    reach: &mut Vec<bool>,
    used: &mut Vec<bool>,
    op: &Op,
    pc: usize,
) -> Result<(), SliceError> {
    match op {
        Op::SetRes(k) | Op::SetErr(k) => {
            if (*k as usize) < used.len() {
                used[*k as usize] = true;
            } else {
                return Err(SliceError::Slot(pc, *k));
            }
        }
        _ => {}
    }
    let (jumps, t, falls) = successors(op);
    if jumps {
        mark_idx(reach, t as usize);
    }
    if falls && pc < usize::MAX {
        mark_idx(reach, pc + 1);
    }
    match op {
        Op::JmpAct(tbl, d) => mark_table(reach, tbl, *d),
        Op::JmpUid(_, tbl, d) => mark_table(reach, tbl, *d),
        _ => {}
    }
    Ok(())
}

/// Pass 1: rewrite and mark, in the order of the instructions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(reach).len() == old(ops).len(),
    ensures
        final(ops).len() == old(ops).len(),
        final(reach).len() == old(reach).len(),
        final(used).len() == old(used).len(),
        forall|q: int| 0 <= q < old(ops).len() ==> rewrite_at_ok(old(ops)@, final(ops)@, q, *fx),
))]
fn pass1(
    ops: &mut Vec<Op>,
    lits: &Vec<u8>,
    rq0: &Vec<u8>,
    vars0: &Vars,
    pin: &Pin,
    fx: &SliceFix,
    reach: &mut Vec<bool>,
    used: &mut Vec<bool>,
) -> Result<(), SliceError> {
    let n = ops.len();
    let mut pc: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc <= n, n == ops.len(), n == old(ops).len(), reach.len() == n, reach.len() == old(reach).len(),
            used.len() == old(used).len(),
            forall|q: int| pc <= q < n ==> ops@[q] == old(ops)@[q],
            forall|q: int| 0 <= q < pc ==> #[trigger] rewrite_at_ok(old(ops)@, ops@, q, *fx),
        decreases n - pc
    ))]
    while pc < n {
        if reach[pc] {
            proof_decl! { let ghost before = ops@; }
            rewrite_at(ops, pc, lits, rq0, vars0, pin, fx);
            proof! {
                reveal(rewrite_at_ok);
                assert forall|q: int| 0 <= q < pc implies #[trigger] rewrite_at_ok(old(ops)@, ops@, q, *fx) by {
                    assert(ops@[q] == before[q]);
                    assert(rewrite_at_ok(old(ops)@, before, q, *fx));
                }
                assert(before[pc as int] == old(ops)@[pc as int]);
                assert(forall|k: int| pc <= k < n ==> before[k] == old(ops)@[k]);
                assert(rewrite_at_ok(before, ops@, pc as int, *fx));
                lemma_rewrite_ok_same(before, old(ops)@, ops@, pc as int, *fx);
                assert(rewrite_at_ok(old(ops)@, ops@, pc as int, *fx));
            }
            mark_op(reach, used, &ops[pc], pc)?;
        } else {
            proof! { reveal(rewrite_at_ok); assert(rewrite_at_ok(old(ops)@, ops@, pc as int, *fx)); }
        }
        pc += 1;
    }
    Ok(())
}

/// The running counts of the marks of `s`: `r.0[k]` is the number of marks below `k`, and `r.1`
/// the total.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.len() <= u32::MAX,
    ensures
        r.0.len() == s.len(),
        forall|q: int| 0 <= q < s.len() ==> r.0[q] as int == cnt(s@, q),
        r.1 as int == cnt(s@, s.len() as int),
))]
fn prefix_counts(s: &Vec<bool>) -> (Vec<u32>, u32) {
    let n = s.len();
    let mut out: Vec<u32> = Vec::with_capacity(n);
    let mut c: u32 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n == s.len(), n <= u32::MAX, out.len() == i, c as int == cnt(s@, i as int), c <= i,
            forall|q: int| 0 <= q < i ==> out[q] as int == cnt(s@, q),
        decreases n - i
    ))]
    while i < n {
        out.push(c);
        proof! { reveal_with_fuel(cnt, 2); }
        if s[i] {
            c += 1;
        }
        i += 1;
    }
    (out, c)
}

/// The instructions to copy: the marked ones, except a marked `jmp t` to a later `t` with no
/// copied instruction in `pc..t`. The copied instruction that follows such a `jmp` in the output
/// is the first copied one at or after `t`, which is where the `jmp` leads, so a jump or a
/// fall-through into the `jmp` reaches the same instruction without it. The scan is backward: when
/// `pc` is looked at, `nxt` is the first copied instruction after `pc` (`n` if none). The emit
/// pass checks the result, so its proof does not rely on this one.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires reach.len() == ops.len(),
    ensures r.len() == ops.len(),
))]
fn elide_jumps(ops: &Vec<Op>, reach: &Vec<bool>) -> Vec<bool> {
    let n = ops.len();
    let mut kept: Vec<bool> = alloc::vec![false; n];
    let mut nxt: usize = n;
    let mut pc: usize = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pc <= n, nxt <= n, n == ops.len(), n == reach.len(), kept.len() == n,
        decreases pc
    ))]
    while pc > 0 {
        pc -= 1;
        let mut e = reach[pc];
        if e {
            match &ops[pc] {
                Op::Jmp(t) => {
                    let t = *t as usize;
                    if t > pc && t < n && t <= nxt {
                        e = false;
                    }
                }
                _ => {}
            }
        }
        kept[pc] = e;
        if e {
            nxt = pc;
        }
    }
    kept
}

/// The kept policies: their positions and effect bytes, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires used.len() == effects.len(), effects.len() <= u32::MAX,
    ensures
        r.0.len() == r.1.len(),
        r.0.len() as int == cnt(used@, used.len() as int),
        forall|j: int| 0 <= j < r.0.len() ==> r.0[j] < effects.len() && r.1[j] == effects[r.0[j] as int],
        forall|i: int, j: int| 0 <= i < j < r.0.len() ==> r.0[i] < r.0[j],
))]
fn keep_policies(used: &Vec<bool>, effects: &Vec<u8>) -> (Vec<u32>, Vec<u8>) {
    let n = used.len();
    let mut keep: Vec<u32> = Vec::new();
    let mut eff: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n, n == used.len(), n == effects.len(), n <= u32::MAX,
            keep.len() == eff.len(), keep.len() as int == cnt(used@, k as int),
            forall|j: int| 0 <= j < keep.len() ==> #[trigger] keep[j] < k && eff[j] == effects[keep[j] as int],
            forall|i: int, j: int| 0 <= i < j < keep.len() ==> keep[i] < keep[j],
        decreases n - k
    ))]
    while k < n {
        proof! { reveal_with_fuel(cnt, 2); }
        proof_decl! { let ghost keep0 = keep@; let ghost eff0 = eff@; }
        proof! {
            assert forall|j: int| 0 <= j < keep0.len() implies
                keep0[j] < k && eff0[j] == effects[keep0[j] as int] by {
                assert(keep[j] < k);
            }
            assert forall|i: int, j: int| 0 <= i < j < keep0.len() implies keep0[i] < keep0[j] by {
                assert(keep[i] < keep[j]);
            }
        }
        if used[k] {
            keep.push(k as u32);
            eff.push(effects[k]);
            proof! {
                assert forall|j: int| 0 <= j < keep.len() implies
                    keep[j] < k + 1 && eff[j] == effects[keep[j] as int] by {
                    if j < keep0.len() {
                        assert(keep[j] == keep0[j]);
                        assert(eff[j] == eff0[j]);
                    }
                }
                assert forall|i: int, j: int| 0 <= i < j < keep.len() implies keep[i] < keep[j] by {
                    if j < keep0.len() {
                        assert(keep[i] == keep0[i]);
                        assert(keep[j] == keep0[j]);
                    } else {
                        assert(keep[i] == keep0[i]);
                        assert(keep0[i] < k);
                    }
                }
            }
        } else {
            proof! {
                assert(keep@ == keep0);
                assert forall|j: int| 0 <= j < keep.len() implies
                    keep[j] < k + 1 && eff[j] == effects[keep[j] as int] by {
                    assert(keep0[j] < k);
                }
            }
        }
        k += 1;
    }
    (keep, eff)
}

/// Are all successors of `op` at `pc` marked in `reach`, in range, and is `op` not a
/// superinstruction?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pc < reach.len(),
    ensures r ==> succ_cov(*op, pc as int, reach@),
))]
fn closed_at(op: &Op, pc: usize, reach: &Vec<bool>) -> bool {
    let n = reach.len();
    match op {
        Op::Jmp(t) => (*t as usize) < n && reach[*t as usize],
        Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => {
            (*t as usize) < n && reach[*t as usize] && pc + 1 < n && reach[pc + 1]
        }
        Op::JmpAct(tbl, d) => closed_table(tbl, *d, reach),
        Op::JmpUid(_, tbl, d) => closed_table(tbl, *d, reach),
        Op::Ret | Op::Raise(_) | Op::Halt => true,
        Op::VarAttr(_, _, _, _)
        | Op::EqLit(_, _, _)
        | Op::LtInt(_, _)
        | Op::LeInt(_, _)
        | Op::SetResLit(_, _, _)
        | Op::VarEqLit(_, _, _, _) => false,
        _ => pc + 1 < n && reach[pc + 1],
    }
}

/// Are the targets of `tbl` and its default `d` marked and in range?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==>
        (forall|i: int| 0 <= i < tbl.len() ==>
            (#[trigger] tbl[i]).1 < reach.len() && reach[tbl[i].1 as int])
        && d < reach.len() && reach[d as int],
))]
fn closed_table(tbl: &Vec<(u32, u32, u32)>, d: u32, reach: &Vec<bool>) -> bool {
    let n = reach.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tbl.len(), n == reach.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] tbl[j]).1 < reach.len() && reach[tbl[j].1 as int],
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        let (_, t, _) = tbl[i];
        if (t as usize) >= n || !reach[t as usize] {
            return false;
        }
        i += 1;
    }
    (d as usize) < n && reach[d as usize]
}

/// Does `op` write a slot that is not used, or not below the number of slots?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> slot_lt(*op, used.len() as int),
))]
fn slot_ok(op: &Op, used: &Vec<bool>) -> bool {
    match op {
        Op::SetRes(k) | Op::SetErr(k) => (*k as usize) < used.len() && used[*k as usize],
        _ => true,
    }
}

/// `tbl` with each target mapped through `newpc`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|i: int| 0 <= i < tbl.len() ==> (#[trigger] tbl[i]).1 < newpc.len(),
    ensures
        r.len() == tbl.len(),
        forall|i: int| 0 <= i < tbl.len() ==>
            #[trigger] r[i] == (tbl[i].0, newpc[tbl[i].1 as int], tbl[i].2),
))]
fn retarget_table(tbl: Vec<(u32, u32, u32)>, newpc: &Vec<u32>) -> Vec<(u32, u32, u32)> {
    let mut tbl = tbl;
    proof_decl! { let ghost tbl0 = tbl@; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tbl.len(), tbl.len() == tbl0.len(),
            forall|j: int| 0 <= j < tbl0.len() ==> (#[trigger] tbl0[j]).1 < newpc.len(),
            forall|j: int| 0 <= j < i ==>
                #[trigger] tbl[j] == (tbl0[j].0, newpc[tbl0[j].1 as int], tbl0[j].2),
            forall|j: int| i <= j < tbl.len() ==> #[trigger] tbl[j] == tbl0[j],
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        let (a, t, f) = tbl[i];
        tbl[i] = (a, newpc[t as usize], f);
        i += 1;
    }
    tbl
}

/// `op` with its jump targets mapped through `newpc` and its slot through `rank`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tgt_lt(op, newpc.len() as int), slot_lt(op, rank.len() as int),
    ensures retarget_rel(op, r, newpc@, rank@),
))]
fn retarget(op: Op, newpc: &Vec<u32>, rank: &Vec<u32>) -> Op {
    match op {
        Op::Jmp(t) => Op::Jmp(newpc[t as usize]),
        Op::JmpFalse(t) => Op::JmpFalse(newpc[t as usize]),
        Op::JmpTrue(t) => Op::JmpTrue(newpc[t as usize]),
        Op::TryBeg(t) => Op::TryBeg(newpc[t as usize]),
        Op::SetRes(k) => Op::SetRes(rank[k as usize]),
        Op::SetErr(k) => Op::SetErr(rank[k as usize]),
        Op::JmpAct(tbl, d) => Op::JmpAct(retarget_table(tbl, newpc), newpc[d as usize]),
        Op::JmpUid(v, tbl, d) => Op::JmpUid(v, retarget_table(tbl, newpc), newpc[d as usize]),
        other => other,
    }
}

/// Is `op` a superinstruction?
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == is_super(*op)))]
fn is_super_op(op: &Op) -> bool {
    match op {
        Op::VarAttr(_, _, _, _)
        | Op::EqLit(_, _, _)
        | Op::LtInt(_, _)
        | Op::LeInt(_, _)
        | Op::SetResLit(_, _, _)
        | Op::VarEqLit(_, _, _, _) => true,
        _ => false,
    }
}

/// Move instruction `pc` of `ops`, which is marked, to the end of `out_ops` with its height.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        pc < old(ops).len(), heights.len() == old(ops).len(), reach.len() == old(ops).len(),
        rank.len() == used.len(), newpc.len() == reach.len(),
    ensures
        final(ops).len() == old(ops).len(),
        forall|q: int| 0 <= q < old(ops).len() && q != pc ==> final(ops)[q] == old(ops)[q],
        r is Ok ==> {
            &&& final(out_ops).len() == old(out_ops).len() + 1
            &&& final(out_hs).len() == old(out_hs).len() + 1
            &&& forall|i: int| 0 <= i < old(out_ops).len() ==> final(out_ops)[i] == old(out_ops)[i]
            &&& forall|i: int| 0 <= i < old(out_hs).len() ==> final(out_hs)[i] == old(out_hs)[i]
            &&& retarget_rel(old(ops)[pc as int], final(out_ops)[old(out_ops).len() as int], newpc@, rank@)
            &&& final(out_hs)[old(out_hs).len() as int] == heights[pc as int]
            &&& succ_cov(old(ops)[pc as int], pc as int, reach@)
        },
))]
fn emit_one(
    ops: &mut Vec<Op>,
    pc: usize,
    heights: &Vec<u32>,
    reach: &Vec<bool>,
    newpc: &Vec<u32>,
    rank: &Vec<u32>,
    used: &Vec<bool>,
    out_ops: &mut Vec<Op>,
    out_hs: &mut Vec<u32>,
) -> Result<(), SliceError> {
    if is_super_op(&ops[pc]) {
        return Err(SliceError::Fused(pc));
    }
    if !closed_at(&ops[pc], pc, reach) {
        return Err(SliceError::Internal(pc));
    }
    if !slot_ok(&ops[pc], used) {
        return Err(SliceError::Internal(pc));
    }
    proof! { lemma_cov_tgt(old(ops)[pc as int], pc as int, reach@); }
    let mut x = Op::Halt;
    core::mem::swap(&mut ops[pc], &mut x);
    let y = retarget(x, newpc, rank);
    out_ops.push(y);
    out_hs.push(heights[pc]);
    Ok(())
}

/// Is the marked `op` at `pc`, which is not kept, a `jmp t` to a later marked `t` with the same
/// image as `pc`, and is there a kept instruction at its image (below the number `m` of kept
/// instructions)?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pc < reach.len(), newpc.len() == reach.len(),
    ensures r ==> elided_rel(*op, pc as int, reach@, newpc@) && newpc[pc as int] < m,
))]
fn elided_ok(op: &Op, pc: usize, reach: &Vec<bool>, newpc: &Vec<u32>, m: usize) -> bool {
    match op {
        Op::Jmp(t) => {
            let t = *t as usize;
            t > pc
                && t < reach.len()
                && reach[t]
                && newpc[t] == newpc[pc]
                && (newpc[pc] as usize) < m
        }
        _ => false,
    }
}

/// Pass 3: move the kept instructions of `ops` to a new vector, with their heights, and check the
/// marked instructions that are not kept.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        heights.len() == old(ops).len(), reach.len() == old(ops).len(), kept.len() == old(ops).len(),
        newpc.len() == old(ops).len(),
        rank.len() == used.len(), old(ops).len() > 0,
        forall|k: int| 0 <= k < old(ops).len() ==> #[trigger] newpc[k] as int == cnt(kept@, k),
        m as int == cnt(kept@, old(ops).len() as int),
    ensures
        r matches Ok((o, h)) ==> {
            &&& o.len() == m && h.len() == m
            &&& reach[0]
            &&& forall|k: int| 0 <= k < old(ops).len() && kept[k] ==> reach[k]
            &&& forall|k: int| 0 <= k < old(ops).len() && reach[k] ==>
                #[trigger] compact_ok(old(ops)@, heights@, reach@, kept@, newpc@, rank@, o@, h@, k)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn emit(
    ops: &mut Vec<Op>,
    heights: &Vec<u32>,
    reach: &Vec<bool>,
    kept: &Vec<bool>,
    newpc: &Vec<u32>,
    rank: &Vec<u32>,
    used: &Vec<bool>,
    m: usize,
) -> Result<(Vec<Op>, Vec<u32>), SliceError> {
    if !reach[0] {
        return Err(SliceError::Internal(0));
    }
    let n = ops.len();
    let mut out_ops: Vec<Op> = Vec::with_capacity(m);
    let mut out_hs: Vec<u32> = Vec::with_capacity(m);
    let mut pc: usize = 0;
    proof! { lemma_cnt_bounds(kept@, n as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc <= n, n == ops.len(), n == old(ops).len(), n == heights.len(), n == reach.len(),
            n == kept.len(), n == newpc.len(), rank.len() == used.len(), n > 0,
            reach[0],
            forall|k: int| 0 <= k < n ==> #[trigger] newpc[k] as int == cnt(kept@, k),
            m as int == cnt(kept@, n as int),
            out_ops.len() as int == cnt(kept@, pc as int), out_hs.len() == out_ops.len(),
            forall|q: int| pc <= q < n ==> ops@[q] == old(ops)@[q],
            forall|k: int| 0 <= k < pc && kept[k] ==> reach[k],
            forall|k: int| 0 <= k < pc && reach[k] ==> #[trigger] succ_cov(old(ops)@[k], k, reach@),
            forall|k: int| 0 <= k < pc && reach[k] && kept[k] ==> {
                &&& #[trigger] newpc[k] < out_ops.len()
                &&& out_hs[newpc[k] as int] == heights[k]
                &&& retarget_rel(old(ops)@[k], out_ops[newpc[k] as int], newpc@, rank@)
            },
            forall|k: int| 0 <= k < pc && reach[k] && !kept[k] ==> {
                &&& #[trigger] elided_rel(old(ops)@[k], k, reach@, newpc@)
                &&& newpc[k] < m
            },
        decreases n - pc
    ))]
    while pc < n {
        proof! { reveal_with_fuel(cnt, 2); }
        if reach[pc] {
            if kept[pc] {
                proof_decl! { let ghost oo = out_ops@; let ghost oh = out_hs@; let ghost before = ops@; }
                emit_one(
                    ops,
                    pc,
                    heights,
                    reach,
                    newpc,
                    rank,
                    used,
                    &mut out_ops,
                    &mut out_hs,
                )?;
                proof! {
                    assert(before[pc as int] == old(ops)@[pc as int]);
                    assert(out_ops.len() as int == cnt(kept@, pc as int + 1));
                    assert forall|k: int| 0 <= k < pc + 1 && reach[k] && kept[k] implies {
                        &&& #[trigger] newpc[k] < out_ops.len()
                        &&& out_hs[newpc[k] as int] == heights[k]
                        &&& retarget_rel(old(ops)@[k], out_ops[newpc[k] as int], newpc@, rank@)
                    } by {
                        if k < pc {
                            assert(newpc[k] < oo.len());
                            assert(out_ops[newpc[k] as int] == oo[newpc[k] as int]);
                            assert(out_hs[newpc[k] as int] == oh[newpc[k] as int]);
                        } else {
                            assert(k == pc);
                            assert(newpc[k] as int == cnt(kept@, pc as int));
                            assert(newpc[k] == oo.len());
                        }
                    }
                    assert forall|k: int| 0 <= k < pc + 1 && reach[k] implies
                        #[trigger] succ_cov(old(ops)@[k], k, reach@) by {
                        if k == pc {
                            assert(succ_cov(old(ops)[pc as int], pc as int, reach@));
                        }
                    }
                    assert forall|k: int| 0 <= k < pc + 1 && reach[k] && !kept[k] implies {
                        &&& #[trigger] elided_rel(old(ops)@[k], k, reach@, newpc@)
                        &&& newpc[k] < m
                    } by {
                        assert(kept[pc as int]);
                        assert(k < pc);
                        assert(elided_rel(old(ops)@[k], k, reach@, newpc@));
                    }
                }
            } else {
                if !elided_ok(&ops[pc], pc, reach, newpc, m) {
                    return Err(SliceError::Internal(pc));
                }
                proof! {
                    let op = old(ops)@[pc as int];
                    assert(ops@[pc as int] == op);
                    assert(out_ops.len() as int == cnt(kept@, pc as int + 1));
                    assert(elided_rel(op, pc as int, reach@, newpc@));
                    match op {
                        Op::Jmp(t) => {
                            assert(succ_cov(op, pc as int, reach@));
                        },
                        _ => {},
                    }
                    assert forall|k: int| 0 <= k < pc + 1 && reach[k] implies
                        #[trigger] succ_cov(old(ops)@[k], k, reach@) by {
                        if k == pc {
                            assert(succ_cov(op, pc as int, reach@));
                        }
                    }
                    assert forall|k: int| 0 <= k < pc + 1 && reach[k] && kept[k] implies {
                        &&& #[trigger] newpc[k] < out_ops.len()
                        &&& out_hs[newpc[k] as int] == heights[k]
                        &&& retarget_rel(old(ops)@[k], out_ops[newpc[k] as int], newpc@, rank@)
                    } by {
                        assert(k < pc);
                    }
                    assert forall|k: int| 0 <= k < pc + 1 && reach[k] && !kept[k] implies {
                        &&& #[trigger] elided_rel(old(ops)@[k], k, reach@, newpc@)
                        &&& newpc[k] < m
                    } by {
                        if k == pc {
                            assert(newpc[pc as int] < m);
                            assert(elided_rel(old(ops)@[k], k, reach@, newpc@));
                        } else {
                            assert(k < pc);
                            assert(elided_rel(old(ops)@[k], k, reach@, newpc@));
                        }
                    }
                }
            }
        } else {
            if kept[pc] {
                return Err(SliceError::Internal(pc));
            }
            proof! {
                assert(out_ops.len() as int == cnt(kept@, pc as int + 1));
                assert forall|k: int| 0 <= k < pc + 1 && reach[k] implies
                    #[trigger] succ_cov(old(ops)@[k], k, reach@) by {
                    assert(k < pc);
                }
                assert forall|k: int| 0 <= k < pc + 1 && reach[k] && kept[k] implies {
                    &&& #[trigger] newpc[k] < out_ops.len()
                    &&& out_hs[newpc[k] as int] == heights[k]
                    &&& retarget_rel(old(ops)@[k], out_ops[newpc[k] as int], newpc@, rank@)
                } by {
                    assert(k < pc);
                }
                assert forall|k: int| 0 <= k < pc + 1 && reach[k] && !kept[k] implies {
                    &&& #[trigger] elided_rel(old(ops)@[k], k, reach@, newpc@)
                    &&& newpc[k] < m
                } by {
                    assert(k < pc);
                    assert(elided_rel(old(ops)@[k], k, reach@, newpc@));
                }
            }
        }
        pc += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < n && reach[k] implies
            #[trigger] compact_ok(old(ops)@, heights@, reach@, kept@, newpc@, rank@, out_ops@, out_hs@, k) by {
            if kept[k] {
                assert(newpc[k] < out_ops.len());
            } else {
                assert(elided_rel(old(ops)@[k], k, reach@, newpc@));
                assert(newpc[k] < m);
            }
        }
    }
    Ok((out_ops, out_hs))
}

/// Is the value at address `a` of the request `rq` a UID in the request segment?
#[inline(always)]
fn var_is_uid(rq: &Vec<u8>, a: u32) -> bool {
    (a >> SEG_SHIFT) == SEG_REQUEST && tag_at(rq, off(a)) == TAG_UID
}

/// Do the variable of the fixed request `rq0` at address `a0` and the one of `rq` at `a` hold the
/// same UID?
#[inline(always)]
fn var_matches(rq0: &Vec<u8>, a0: u32, rq: &Vec<u8>, a: u32) -> bool {
    var_is_uid(rq, a) && uid_eq(rq0, off(a0), rq, off(a))
}

/// The fixed variables of `fx` are UIDs in `rq0`.
fn check_vars(rq0: &Vec<u8>, vars0: &Vars, fx: &SliceFix) -> Result<(), SliceError> {
    if fx.principal && !var_is_uid(rq0, vars0.principal) {
        return Err(SliceError::Vars(0));
    }
    if fx.action && !var_is_uid(rq0, vars0.action) {
        return Err(SliceError::Vars(1));
    }
    if fx.resource && !var_is_uid(rq0, vars0.resource) {
        return Err(SliceError::Vars(2));
    }
    Ok(())
}

/// Is the UID at `a` of `rq0` equal to one of the UIDs at `l[0..i]`?
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i <= l.len(),
))]
fn pin_dup(rq0: &Vec<u8>, l: &Vec<u32>, i: usize, a: u32) -> bool {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(), j <= i,
        decreases i - j
    ))]
    while j < i {
        if uid_eq(rq0, off(l[j]), rq0, off(a)) {
            return true;
        }
        j += 1;
    }
    false
}

/// The pinned ancestors `l` of the variable `v` (0, 1 or 2) are UIDs in `rq0`, no two equal.
fn check_pin_list(rq0: &Vec<u8>, l: &Vec<u32>, v: u8) -> Result<(), SliceError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        let a = l[i];
        if !var_is_uid(rq0, a) || pin_dup(rq0, l, i, a) {
            return Err(SliceError::Pin(v));
        }
        i += 1;
    }
    Ok(())
}

/// The pinned ancestors of the fixed variables are UIDs in `rq0`, without duplicates.
fn check_pin(rq0: &Vec<u8>, pin: &Pin, fx: &SliceFix) -> Result<(), SliceError> {
    if fx.principal {
        check_pin_list(rq0, &pin.principal, 0)?;
    }
    if fx.action {
        check_pin_list(rq0, &pin.action, 1)?;
    }
    if fx.resource {
        check_pin_list(rq0, &pin.resource, 2)?;
    }
    Ok(())
}

/// Slice the program `p` of a full policy set with the effect bytes `effects` (one per policy, in
/// slot order) to the variables `fx` fixed by the request `rq0` (with the variable addresses
/// `vars0`), with the pinned ancestors `pin` of the fixed entities (addresses in `rq0`; an empty `Pin`
/// gives the result of a slice by the UIDs alone).
///
/// On `Ok`, the program satisfies `wf`, its literal arena is that of `p`, and `keep` lists the
/// slots of `p` that some kept instruction writes, in order: policy `j` of the result is policy
/// `keep[j]` of the input, with the effect `effects[keep[j]]`. A run on a request whose fixed
/// variables equal those of `rq0` (with `pin.hier`, also `HierAgrees`) writes slot `j` as the run
/// of `p` writes slot `keep[j]`, and the other slots of `p` stay 0 (`docs/SLICING_DESIGN.md` §7;
/// the Lean statement is in `CedarxProofs`). `p` must be what `decode_policy_set` returns (not fused).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(&p),
    ensures
        r matches Ok(s) ==> wf(&s.prog),
        r matches Ok(s) ==> s.prog.lits == p.lits,
        r matches Ok(s) ==> s.keep.len() == s.effects.len(),
        r matches Ok(s) ==> s.effects.len() <= effects.len(),
        r matches Ok(s) ==> forall|j: int| 0 <= j < s.keep.len() ==>
            s.keep[j] < effects.len() && s.effects[j] == effects[s.keep[j] as int],
        r matches Ok(s) ==> forall|i: int, j: int| 0 <= i < j < s.keep.len() ==> s.keep[i] < s.keep[j],
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub fn slice_program(
    p: Program,
    effects: &Vec<u8>,
    rq0: &Vec<u8>,
    vars0: &Vars,
    pin: &Pin,
    fx: &SliceFix,
) -> Result<Sliced, SliceError> {
    let n = p.ops.len();
    if n >= NO_HEIGHT as usize || effects.len() > u32::MAX as usize {
        return Err(SliceError::Size);
    }
    check_vars(rq0, vars0, fx)?;
    check_pin(rq0, pin, fx)?;
    let Program {
        ops,
        lits,
        heights,
        cap,
        find_principal: _,
        find_resource: _,
    } = p;
    let mut ops = ops;
    let mut reach: Vec<bool> = alloc::vec![false; n];
    reach[0] = true;
    let mut used: Vec<bool> = alloc::vec![false; effects.len()];
    proof_decl! { let ghost ops0 = ops@; }
    pass1(&mut ops, &lits, rq0, vars0, pin, fx, &mut reach, &mut used)?;
    proof_decl! { let ghost ops1 = ops@; }
    let kept = elide_jumps(&ops, &reach);
    if kept.len() != n {
        return Err(SliceError::Internal(0));
    }
    let (newpc, m) = prefix_counts(&kept);
    let (rank, _) = prefix_counts(&used);
    let kr = keep_policies(&used, effects);
    proof! {
        lemma_cnt_bounds(used@, used.len() as int);
        assert(forall|j: int| 0 <= j < kr.0.len() ==>
            kr.0[j] < effects.len() && kr.1[j] == effects[kr.0[j] as int]);
    }
    let (keep, eff) = kr;
    proof! {
        assert forall|j: int| 0 <= j < keep.len() implies
            #[trigger] keep[j] < effects.len() && eff[j] == effects[keep[j] as int] by {
            assert(keep[j] == kr.0[j] && eff[j] == kr.1[j]);
        }
    }
    let (ops2, hs2) = emit(
        &mut ops, &heights, &reach, &kept, &newpc, &rank, &used, m as usize,
    )?;
    proof! {
        lemma_slice_wf(ops0, ops1, heights@, cap as int, reach@, kept@, newpc@, rank@, ops2@, hs2@, *fx);
    }
    let (fp, fr) = uses_entities(&ops2);
    Ok(Sliced {
        prog: Program {
            ops: ops2,
            lits,
            heights: hs2,
            cap,
            find_principal: fp,
            find_resource: fr,
        },
        effects: eff,
        keep,
    })
}

/// 0 if every fixed variable of the request `rq` (variable addresses `vars`) holds the UID that
/// the same variable of the fixed request `rq0` holds; otherwise 1, 2 or 3 for the first fixed
/// variable that differs, in the order principal, action, resource.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= 3))]
pub fn slice_matches(rq0: &Vec<u8>, vars0: &Vars, rq: &Vec<u8>, vars: &Vars, fx: &SliceFix) -> u8 {
    if fx.principal && !var_matches(rq0, vars0.principal, rq, vars.principal) {
        1
    } else if fx.action && !var_matches(rq0, vars0.action, rq, vars.action) {
        2
    } else if fx.resource && !var_matches(rq0, vars0.resource, rq, vars.resource) {
        3
    } else {
        0
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The entity at address `a` of `rq` has, in the index `ix`, exactly the ancestors `pinned` (UIDs
/// in `rq0`): no entity data means no ancestors (`op_in` is false on such an entity), otherwise the
/// count of its ancestor ids is that of `pinned` and each pinned UID is among them. With `pinned`
/// duplicate-free (`check_pin`) and the ancestor ids of an entry strictly increasing (`check`), the
/// two sets are equal.
pub open spec fn hier_var_ok(ix: &SortedIndex, rq0: Seq<u8>, pinned: Seq<u32>, rq: Seq<u8>, a: u32) -> bool {
    let o = spec_off(a);
    match spec_entity(ix, rq, o + 1, spec_uid_len(rq, o)) {
        None => pinned.len() == 0,
        Some(id) => {
            let lo = spec_rd_at(ix.anc_start@, id as int) as int;
            let hi = spec_rd_at(ix.anc_start@, id as int + 1) as int;
            &&& lo <= hi <= ix.ancs@.len()
            &&& hi - lo == pinned.len()
            &&& forall|i: int| 0 <= i < pinned.len() ==>
                #[trigger] spec_anc_find(
                    ix, id, rq0, spec_off(pinned[i]) + 1, spec_uid_len(rq0, spec_off(pinned[i])),
                )
        }
    }
}

} // verus!

/// Does the entity at address `a` of `rq` have, in `ix`, exactly the ancestors `pinned` (addresses in
/// `rq0`)? `hier_var_ok`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> hier_var_ok(ix, rq0@, pinned@, rq@, a),
))]
pub(crate) fn hier_var_matches(
    ix: &SortedIndex,
    rq0: &Vec<u8>,
    pinned: &Vec<u32>,
    rq: &Vec<u8>,
    a: u32,
) -> bool {
    if !var_is_uid(rq, a) {
        return false;
    }
    let (k, n) = uid_key(rq, off(a));
    match ix.entity(a, rq, k, n) {
        None => pinned.len() == 0,
        Some(id) => {
            let lo = rd_at(&ix.anc_start, id as usize) as usize;
            let hi = rd_at(&ix.anc_start, id as usize + 1) as usize;
            if lo > hi || hi > ix.ancs.len() || hi - lo != pinned.len() {
                return false;
            }
            ancs_have(ix, id, rq0, pinned)
        }
    }
}

/// Is each UID at the addresses `pinned` of `rq0` an ancestor of entry `id` of `ix` (`anc_find`)?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> forall|j: int| 0 <= j < pinned.len() ==> #[trigger] spec_anc_find(
            ix, id, rq0@, spec_off(pinned@[j]) + 1, spec_uid_len(rq0@, spec_off(pinned@[j])),
        ),
))]
fn ancs_have(ix: &SortedIndex, id: u32, rq0: &Vec<u8>, pinned: &Vec<u32>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pinned.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] spec_anc_find(
                ix, id, rq0@, spec_off(pinned@[j]) + 1, spec_uid_len(rq0@, spec_off(pinned@[j])),
            ),
        decreases pinned.len() - i
    ))]
    while i < pinned.len() {
        let (kk, nn) = uid_key(rq0, off(pinned[i]));
        if !ix.anc_find(id, rq0, kk, nn) {
            return false;
        }
        i += 1;
    }
    true
}

/// 0 if, for every fixed variable of `fx`, the entity of the request `rq` (variable addresses `vars`)
/// has in `ix` exactly the ancestors that `pin` lists (`hier_var_ok`: an entity absent from the index
/// has none); otherwise 1, 2 or 3 for the first fixed variable that differs, in the order principal,
/// action, resource. The cost is `O(k log n)` for `k` pinned ancestors in an index of `n` entries.
/// `pin.hier` is not read: a caller that sliced without a hierarchy does not call it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= 3,
        r == 0 ==> (fx.principal ==> hier_var_ok(ix, rq0@, pin.principal@, rq@, vars.principal)),
        r == 0 ==> (fx.action ==> hier_var_ok(ix, rq0@, pin.action@, rq@, vars.action)),
        r == 0 ==> (fx.resource ==> hier_var_ok(ix, rq0@, pin.resource@, rq@, vars.resource)),
))]
pub fn slice_hier_matches(
    ix: &SortedIndex,
    rq0: &Vec<u8>,
    pin: &Pin,
    rq: &Vec<u8>,
    vars: &Vars,
    fx: &SliceFix,
) -> u8 {
    if fx.principal && !hier_var_matches(ix, rq0, &pin.principal, rq, vars.principal) {
        1
    } else if fx.action && !hier_var_matches(ix, rq0, &pin.action, rq, vars.action) {
        2
    } else if fx.resource && !hier_var_matches(ix, rq0, &pin.resource, rq, vars.resource) {
        3
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build_index::{KEntities, build_index};
    use crate::exec::{exec_prog, exec_prog_f};
    use crate::index::{SortedIndex, uid_fp};
    use crate::mem::SEG_LITS;
    use crate::pack::pack_uid;
    use alloc::vec;

    fn uid_in(buf: &mut Vec<u8>, seg: u32, ty: &str, id: &str) -> u32 {
        pack_uid(buf, seg, &ty.as_bytes().to_vec(), &id.as_bytes().to_vec()).unwrap()
    }

    /// A request with the three UIDs, and the addresses of its variables.
    fn request(p: &str, a: &str, r: &str) -> (Vec<u8>, Vars) {
        let mut rq = Vec::new();
        let principal = uid_in(&mut rq, SEG_REQUEST, "User", p);
        let action = uid_in(&mut rq, SEG_REQUEST, "Action", a);
        let resource = uid_in(&mut rq, SEG_REQUEST, "Doc", r);
        let vars = Vars {
            principal,
            action,
            resource,
            context: principal,
        };
        (rq, vars)
    }

    fn run(p: &Program, fuel: usize, nres: usize, rq: &Vec<u8>, vars: &Vars) -> Vec<u8> {
        run_ix(p, fuel, nres, rq, vars, &SortedIndex::default())
    }

    fn run_ix(
        p: &Program,
        fuel: usize,
        nres: usize,
        rq: &Vec<u8>,
        vars: &Vars,
        ents: &SortedIndex,
    ) -> Vec<u8> {
        let (mut wk, mut stack, mut refs, mut fields, mut res) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        exec_prog_f(
            p,
            fuel,
            nres,
            &Vec::new(),
            rq,
            &mut wk,
            &mut stack,
            &mut refs,
            &mut fields,
            vars,
            ents,
            &mut res,
        )
        .unwrap();
        // the wrapper runs the same program with the fuel of its own length
        let mut res2 = Vec::new();
        exec_prog(
            p,
            nres,
            &Vec::new(),
            rq,
            &mut wk,
            &mut stack,
            &mut refs,
            &mut fields,
            vars,
            ents,
            &mut res2,
        )
        .unwrap();
        res
    }

    fn fx(p: bool, a: bool, r: bool) -> SliceFix {
        SliceFix {
            principal: p,
            action: a,
            resource: r,
        }
    }

    /// The program of `s` is well formed as `verify` computes it, with the same heights.
    fn check_wf(s: &Sliced) {
        let q = verify(s.prog.ops.clone(), s.prog.lits.clone()).unwrap();
        assert_eq!(q.heights, s.prog.heights);
        assert_eq!(s.keep.len(), s.effects.len());
        // no jump to the next instruction is left: the elision removes it
        for (pc, op) in s.prog.ops.iter().enumerate() {
            assert!(
                !matches!(op, Op::Jmp(t) if *t as usize == pc + 1),
                "jmp to the next at {pc}"
            );
        }
    }

    /// The sliced run writes slot `j` as the original writes `keep[j]`, and the other slots of the
    /// original stay 0.
    fn same_run(p: &Program, s: &Sliced, nres: usize, rq: &Vec<u8>, vars: &Vars) {
        let a = run(p, p.ops.len(), nres, rq, vars);
        let b = run(&s.prog, p.ops.len(), s.keep.len(), rq, vars);
        for k in 0..nres {
            match s.keep.iter().position(|x| *x as usize == k) {
                Some(j) => assert_eq!(a[k], b[j], "slot {k}"),
                None => assert_eq!(a[k], 0, "dropped slot {k}"),
            }
        }
    }

    /// `permit if principal == alice` and `permit if principal == bob`, in the skip form. The jump
    /// of the first block reaches the first instruction of the second, which is also reached by
    /// falling through.
    fn two_principals() -> (Program, Vec<u8>, Vec<u8>) {
        let mut lits = Vec::new();
        let alice = uid_in(&mut lits, SEG_LITS, "User", "alice");
        let bob = uid_in(&mut lits, SEG_LITS, "User", "bob");
        let ops = vec![
            Op::LoadVar(Var::Principal), // 0
            Op::PushRef(TAG_UID, alice), // 1
            Op::Eq,                      // 2
            Op::JmpFalse(6),             // 3
            Op::PushBool(true),          // 4
            Op::SetRes(0),               // 5
            Op::LoadVar(Var::Principal), // 6
            Op::PushRef(TAG_UID, bob),   // 7
            Op::Eq,                      // 8
            Op::JmpFalse(12),            // 9
            Op::PushBool(true),          // 10
            Op::SetRes(1),               // 11
            Op::Halt,                    // 12
        ];
        (verify(ops, lits).unwrap(), vec![0, 0], Vec::new())
    }

    #[test]
    fn principal_window_is_dropped() {
        let (p, effects, _) = two_principals();
        // the jump over a dropped block is not copied: no kept instruction lies between it and its
        // target (alice: the block of bob is `jmp 12; halt`, 6 + 1; bob: 6 + `halt`; carol: `halt`)
        for (who, kept, keep) in [
            ("alice", 7usize, vec![0u32]),
            ("bob", 7, vec![1]),
            ("carol", 1, vec![]),
        ] {
            let (rq0, v0) = request(who, "view", "d1");
            let s = slice_program(
                p.clone(),
                &effects,
                &rq0,
                &v0,
                &Pin::default(),
                &fx(true, false, false),
            )
            .unwrap();
            assert_eq!(s.prog.ops.len(), kept, "{who}");
            assert_eq!(s.keep, keep, "{who}");
            assert_eq!(s.prog.lits, p.lits);
            check_wf(&s);
            // a request with the fixed principal and any other action and resource
            let (rq, v) = request(who, "edit", "d2");
            same_run(&p, &s, 2, &rq, &v);
            assert_eq!(
                slice_matches(&rq0, &v0, &rq, &v, &fx(true, false, false)),
                0
            );
            let (rq, v) = request("zed", "view", "d1");
            assert_eq!(
                slice_matches(&rq0, &v0, &rq, &v, &fx(true, false, false)),
                1
            );
        }
    }

    #[test]
    fn effects_follow_the_kept_slots() {
        let (p, _, _) = two_principals();
        let (rq0, v0) = request("bob", "view", "d1");
        let s = slice_program(
            p,
            &vec![7, 9],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        )
        .unwrap();
        assert_eq!(s.keep, vec![1]);
        assert_eq!(s.effects, vec![9]);
    }

    /// `jmpact` on a fixed action becomes the jump to its class; a default is taken for an action
    /// that is not in the table; the class of the other action is dropped.
    #[test]
    fn action_table() {
        let mut lits = Vec::new();
        let a1 = uid_in(&mut lits, SEG_LITS, "Action", "read");
        let a2 = uid_in(&mut lits, SEG_LITS, "Action", "write");
        let mut tbl = vec![
            (a1, 2u32, uid_fp(&lits, (a1 & 0x3FFF_FFFF) as usize)),
            (a2, 5u32, uid_fp(&lits, (a2 & 0x3FFF_FFFF) as usize)),
        ];
        tbl.sort_by_key(|e| e.2);
        let ops = vec![
            Op::JmpAct(tbl, 8), // 0
            Op::Halt,           // 1 (unreachable)
            Op::PushBool(true), // 2
            Op::SetRes(0),      // 3
            Op::Jmp(8),         // 4
            Op::PushBool(true), // 5
            Op::SetRes(1),      // 6
            Op::Jmp(8),         // 7
            Op::Halt,           // 8
        ];
        let p = verify(ops, lits).unwrap();
        // the `jmp` that replaces the table jump, and the `jmp 8` that ends a class, are not copied
        for (act, kept, keep) in [
            ("read", 3usize, vec![0u32]),
            ("write", 3, vec![1]),
            ("other", 1, vec![]),
        ] {
            let (rq0, v0) = request("alice", act, "d1");
            let s = slice_program(
                p.clone(),
                &vec![0, 0],
                &rq0,
                &v0,
                &Pin::default(),
                &fx(false, true, false),
            )
            .unwrap();
            assert_eq!(s.prog.ops.len(), kept, "{act}");
            assert_eq!(s.keep, keep, "{act}");
            check_wf(&s);
            same_run(&p, &s, 2, &rq0, &v0);
        }
    }

    /// A handler target of a kept `trybeg` is kept and renumbered.
    #[test]
    fn handler_is_kept() {
        let mut lits = Vec::new();
        let alice = uid_in(&mut lits, SEG_LITS, "User", "alice");
        let ops = vec![
            Op::LoadVar(Var::Principal), // 0
            Op::PushRef(TAG_UID, alice), // 1
            Op::Eq,                      // 2
            Op::JmpFalse(8),             // 3
            Op::TryBeg(7),               // 4
            Op::PushBool(true),          // 5
            Op::SetRes(0),               // 6
            Op::SetErr(1),               // 7
            Op::Halt,                    // 8
        ];
        let p = verify(ops, lits).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0, 0],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        )
        .unwrap();
        assert_eq!(s.prog.ops.len(), 9);
        assert_eq!(s.keep, vec![0, 1]);
        same_run(&p, &s, 2, &rq0, &v0);
        let (rq0, v0) = request("bob", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0, 0],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        )
        .unwrap();
        assert_eq!(s.prog.ops.len(), 1);
        assert!(matches!(s.prog.ops[0], Op::Halt));
        assert!(s.keep.is_empty());
        check_wf(&s);
    }

    #[test]
    fn fused_input_is_refused() {
        let mut lits = Vec::new();
        let alice = uid_in(&mut lits, SEG_LITS, "User", "alice");
        let ops = vec![
            Op::LoadVar(Var::Principal),  // 0
            Op::EqLit(TAG_UID, alice, 2), // 1
            Op::SetRes(0),                // 2
            Op::Halt,                     // 3
        ];
        let p = verify(ops, lits).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let r = slice_program(
            p,
            &vec![0],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        );
        assert_eq!(r.err(), Some(SliceError::Fused(1)));
    }

    #[test]
    fn slot_beyond_the_policies() {
        let ops = vec![Op::PushBool(true), Op::SetRes(5), Op::Halt];
        let p = verify(ops, Vec::new()).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let r = slice_program(
            p,
            &vec![0],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        );
        assert_eq!(r.err(), Some(SliceError::Slot(1, 5)));
    }

    #[test]
    fn fixed_variable_must_be_a_uid() {
        let (p, effects, _) = two_principals();
        let (mut rq0, mut v0) = request("alice", "view", "d1");
        v0.resource = (SEG_REQUEST << SEG_SHIFT) | rq0.len() as u32;
        rq0.push(TAG_UID + 1);
        let r = slice_program(
            p.clone(),
            &effects,
            &rq0,
            &v0,
            &Pin::default(),
            &fx(false, false, true),
        );
        assert_eq!(r.err(), Some(SliceError::Vars(2)));
        v0.principal = 0; // the store segment
        let r = slice_program(
            p,
            &effects,
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        );
        assert_eq!(r.err(), Some(SliceError::Vars(0)));
    }

    #[test]
    fn matches_each_variable() {
        let (rq0, v0) = request("alice", "view", "d1");
        let all = fx(true, true, true);
        let (rq, v) = request("alice", "view", "d1");
        assert_eq!(slice_matches(&rq0, &v0, &rq, &v, &all), 0);
        let (rq, v) = request("alic", "view", "d1");
        assert_eq!(slice_matches(&rq0, &v0, &rq, &v, &all), 1);
        let (rq, v) = request("alice", "edit", "d1");
        assert_eq!(slice_matches(&rq0, &v0, &rq, &v, &all), 2);
        let (rq, v) = request("alice", "view", "d2");
        assert_eq!(slice_matches(&rq0, &v0, &rq, &v, &all), 3);
        // a variable that is not fixed is not compared
        assert_eq!(slice_matches(&rq0, &v0, &rq, &v, &fx(true, true, false)), 0);
        // the same id with another type is another UID
        let mut rq1 = Vec::new();
        let p = uid_in(&mut rq1, SEG_REQUEST, "Admin", "alice");
        let v1 = Vars { principal: p, ..v };
        assert_eq!(
            slice_matches(&rq0, &v0, &rq1, &v1, &fx(true, false, false)),
            1
        );
    }

    #[test]
    fn nothing_kept_but_the_jumps() {
        let (p, effects, _) = two_principals();
        let (rq0, v0) = request("carol", "view", "d1");
        let s = slice_program(
            p,
            &effects,
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        )
        .unwrap();
        // the jump over the first block (pc 0) and the one over the second (pc 6) have no kept
        // instruction between them and their targets: only `halt` is copied
        assert_eq!(s.prog.ops.len(), 1);
        assert!(matches!(s.prog.ops[0], Op::Halt));
        assert!(s.keep.is_empty() && s.effects.is_empty());
        check_wf(&s);
    }

    /// The four `pshbool c; jmpfal t` and `pshbool c; jmptru t` pairs: the branch that is not taken
    /// is not marked, and the jump that remains is not copied.
    #[test]
    fn constant_branches_are_folded() {
        let ops = vec![
            Op::PushBool(false), // 0
            Op::JmpFalse(4),     // 1 taken: the policy of slot 0 is dropped
            Op::PushBool(true),  // 2
            Op::SetRes(0),       // 3
            Op::PushBool(true),  // 4
            Op::JmpFalse(8),     // 5 not taken
            Op::PushBool(true),  // 6
            Op::SetRes(1),       // 7
            Op::PushBool(true),  // 8
            Op::JmpTrue(12),     // 9 taken: slot 2 dropped
            Op::PushBool(true),  // 10
            Op::SetRes(2),       // 11
            Op::PushBool(false), // 12
            Op::JmpTrue(16),     // 13 not taken
            Op::PushBool(true),  // 14
            Op::SetRes(3),       // 15
            Op::Halt,            // 16
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0; 4],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(false, false, false),
        )
        .unwrap();
        assert_eq!(s.keep, vec![1, 3]);
        assert_eq!(
            alloc::format!("{:?}", s.prog.ops),
            alloc::format!(
                "{:?}",
                vec![
                    Op::PushBool(true),
                    Op::SetRes(0),
                    Op::PushBool(true),
                    Op::SetRes(1),
                    Op::Halt
                ]
            )
        );
        check_wf(&s);
        same_run(&p, &s, 4, &rq0, &v0);
    }

    /// A `jmp` with a kept instruction between it and its target is copied.
    #[test]
    fn jump_over_kept_code_is_copied() {
        let ops = vec![
            Op::LoadVar(Var::Context), // 0
            Op::JmpFalse(5),           // 1
            Op::PushBool(true),        // 2
            Op::SetRes(0),             // 3
            Op::Jmp(7),                // 4 jumps over 5 and 6, which are kept
            Op::PushBool(true),        // 5
            Op::SetRes(1),             // 6
            Op::Halt,                  // 7
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0; 2],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(false, false, false),
        )
        .unwrap();
        assert_eq!(
            alloc::format!("{:?}", s.prog.ops),
            alloc::format!("{:?}", p.ops)
        );
        check_wf(&s);
    }

    /// A chain of jumps, each with nothing kept between it and its target, is not copied.
    #[test]
    fn chain_of_jumps_is_elided() {
        let ops = vec![
            Op::Jmp(2),         // 0
            Op::Halt,           // 1 unreachable
            Op::Jmp(4),         // 2
            Op::Halt,           // 3 unreachable
            Op::PushBool(true), // 4
            Op::SetRes(0),      // 5
            Op::Halt,           // 6
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(false, false, false),
        )
        .unwrap();
        assert_eq!(
            alloc::format!("{:?}", s.prog.ops),
            alloc::format!("{:?}", vec![Op::PushBool(true), Op::SetRes(0), Op::Halt])
        );
        check_wf(&s);
        same_run(&p, &s, 1, &rq0, &v0);
    }

    /// The handler of a kept `trybeg` is a `jmp` that is not copied: the handler address is that of
    /// the instruction the `jmp` leads to, and the handler still runs.
    #[test]
    fn handler_that_is_a_jump() {
        let ops = vec![
            Op::TryBeg(6),         // 0
            Op::PushInt(i64::MAX), // 1
            Op::PushInt(1),        // 2
            Op::Add,               // 3 overflows: the handler runs
            Op::TryEnd,            // 4
            Op::Halt,              // 5
            Op::Jmp(7),            // 6 the handler
            Op::SetErr(0),         // 7
            Op::Halt,              // 8
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let (rq0, v0) = request("alice", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(false, false, false),
        )
        .unwrap();
        assert_eq!(s.prog.ops.len(), 8);
        assert!(matches!(s.prog.ops[0], Op::TryBeg(6)));
        assert!(matches!(s.prog.ops[6], Op::SetErr(0)));
        check_wf(&s);
        let a = run(&p, p.ops.len(), 1, &rq0, &v0);
        assert_ne!(a[0], 0, "the handler writes the error slot");
        same_run(&p, &s, 1, &rq0, &v0);
    }

    /// A table entry that is a `jmp` with nothing kept before its target is renumbered to the target.
    #[test]
    fn table_entry_that_is_a_jump() {
        let mut lits = Vec::new();
        let a1 = uid_in(&mut lits, SEG_LITS, "Action", "read");
        let a2 = uid_in(&mut lits, SEG_LITS, "Action", "write");
        let mut tbl = vec![
            (a1, 2u32, uid_fp(&lits, (a1 & 0x3FFF_FFFF) as usize)),
            (a2, 5u32, uid_fp(&lits, (a2 & 0x3FFF_FFFF) as usize)),
        ];
        tbl.sort_by_key(|e| e.2);
        let ops = vec![
            Op::JmpAct(tbl, 7), // 0
            Op::Halt,           // 1 unreachable
            Op::Jmp(3),         // 2 the entry of `read`
            Op::PushBool(true), // 3
            Op::SetRes(0),      // 4
            Op::PushBool(true), // 5
            Op::SetRes(1),      // 6
            Op::Halt,           // 7
        ];
        let p = verify(ops, lits).unwrap();
        for act in ["read", "write", "other"] {
            let (rq0, v0) = request("alice", act, "d1");
            // the action is not fixed: the table stays, and its entry for `read` is renumbered
            let s = slice_program(
                p.clone(),
                &vec![0, 0],
                &rq0,
                &v0,
                &Pin::default(),
                &fx(false, false, false),
            )
            .unwrap();
            assert_eq!(s.prog.ops.len(), 6);
            match &s.prog.ops[0] {
                Op::JmpAct(t, d) => {
                    assert_eq!(*d, 5);
                    assert!(t.iter().any(|e| e.1 == 1) && t.iter().any(|e| e.1 == 3));
                }
                other => panic!("{other:?}"),
            }
            check_wf(&s);
            same_run(&p, &s, 2, &rq0, &v0);
        }
    }
    /// The key bytes of a UID, as `uid_key` reads them after the tag byte.
    fn key(ty: &str, id: &str) -> Vec<u8> {
        let mut b = Vec::new();
        uid_in(&mut b, SEG_REQUEST, ty, id);
        b[1..].to_vec()
    }

    /// An index of the entities `(type, id, parents)`, the parents given as `(type, id)`; the loaders
    /// give the transitive closure, which `build_index` computes.
    fn index(es: &[(&str, &str, &[(&str, &str)])]) -> SortedIndex {
        let mut keys: Vec<Vec<u8>> = es.iter().map(|e| key(e.0, e.1)).collect();
        let mut pst = Vec::new();
        for e in es {
            pst.push(keys.len() as u32);
            keys.extend(e.2.iter().map(|p| key(p.0, p.1)));
        }
        pst.push(keys.len() as u32);
        let mut buf = Vec::new();
        let mut off = vec![0u32];
        for k in &keys {
            buf.extend_from_slice(k);
            off.push(buf.len() as u32);
        }
        let n = es.len();
        let ix = build_index(KEntities {
            buf,
            off,
            pst,
            attrs: vec![0; n],
            tags: vec![0; n],
        })
        .unwrap();
        assert!(ix.check());
        ix
    }

    /// The fixed request for `p`, with the groups `ancs` pinned as the principal's ancestors.
    fn pinned(p: &str, ancs: &[&str]) -> (Vec<u8>, Vars, Pin) {
        let (mut rq0, v0) = request(p, "view", "d1");
        let mut pin = Pin {
            hier: true,
            ..Pin::default()
        };
        for g in ancs {
            pin.principal
                .push(uid_in(&mut rq0, SEG_REQUEST, "Group", g));
        }
        (rq0, v0, pin)
    }

    /// The shapes `cedarc` emits for `in` (`docs/SLICING_DESIGN.md` §13.1), in the
    /// skip form: `principal in Group::"admins"`, `principal in [Group::"a", Group::"b"]`,
    /// `principal in User::"alice"`, and a last policy in the value form
    /// (`principal in Group::"admins"` as the only test).
    fn in_policies() -> Program {
        let mut lits = Vec::new();
        let admins = uid_in(&mut lits, SEG_LITS, "Group", "admins");
        let a = uid_in(&mut lits, SEG_LITS, "Group", "a");
        let b = uid_in(&mut lits, SEG_LITS, "Group", "b");
        let alice = uid_in(&mut lits, SEG_LITS, "User", "alice");
        let ops = vec![
            Op::LoadVar(Var::Principal),  // 0
            Op::PushRef(TAG_UID, admins), // 1
            Op::In,                       // 2
            Op::JmpFalse(6),              // 3
            Op::PushBool(true),           // 4
            Op::SetRes(0),                // 5
            Op::LoadVar(Var::Principal),  // 6
            Op::PushRef(TAG_UID, a),      // 7
            Op::PushRef(TAG_UID, b),      // 8
            Op::MkSet(2),                 // 9
            Op::In,                       // 10
            Op::JmpFalse(14),             // 11
            Op::PushBool(true),           // 12
            Op::SetRes(1),                // 13
            Op::LoadVar(Var::Principal),  // 14
            Op::PushRef(TAG_UID, alice),  // 15
            Op::In,                       // 16
            Op::JmpFalse(20),             // 17
            Op::PushBool(true),           // 18
            Op::SetRes(2),                // 19
            Op::LoadVar(Var::Principal),  // 20
            Op::PushRef(TAG_UID, admins), // 21
            Op::In,                       // 22
            Op::SetRes(3),                // 23
            Op::Halt,                     // 24
        ];
        verify(ops, lits).unwrap()
    }

    #[test]
    fn in_windows_under_a_pin() {
        let p = in_policies();
        let effects = vec![0, 0, 0, 0];
        let p1 = fx(true, false, false);
        for (who, ancs, keep) in [
            // the `admins` window is kept (an ancestor), the set window is dropped, the window on
            // `alice` is kept (the fixed UID itself); the value form is never rewritten
            ("alice", vec!["admins"], vec![0u32, 2, 3]),
            // the set form is kept when one element is pinned
            ("alice", vec!["b", "c"], vec![1, 2, 3]),
            ("alice", vec![], vec![2, 3]),
            ("bob", vec!["admins", "b"], vec![0, 1, 3]),
        ] {
            let (rq0, v0, pin) = pinned(who, &ancs);
            let s = slice_program(p.clone(), &effects, &rq0, &v0, &pin, &p1).unwrap();
            check_wf(&s);
            assert_eq!(s.keep, keep, "{who} {ancs:?}");
            // on a store in which `who` has exactly the pinned ancestors, and on one without `who`
            // when the pin is empty, the sliced run writes the slots the original writes
            let pars: Vec<(&str, &str)> = ancs.iter().map(|g| ("Group", *g)).collect();
            let mut stores = vec![index(&[("User", who, &pars[..])])];
            if ancs.is_empty() {
                stores.push(SortedIndex::default());
            }
            for ix in &stores {
                let a = run_ix(&p, p.ops.len(), 4, &rq0, &v0, ix);
                let b = run_ix(&s.prog, p.ops.len(), s.keep.len(), &rq0, &v0, ix);
                for k in 0..4 {
                    match s.keep.iter().position(|x| *x as usize == k) {
                        Some(j) => assert_eq!(a[k], b[j], "slot {k}"),
                        None => assert_eq!(a[k], 0, "dropped slot {k}"),
                    }
                }
            }
        }
    }

    #[test]
    fn default_pin_keeps_in_windows() {
        let p = in_policies();
        let (rq0, v0) = request("alice", "view", "d1");
        let s = slice_program(
            p.clone(),
            &vec![0; 4],
            &rq0,
            &v0,
            &Pin::default(),
            &fx(true, false, false),
        )
        .unwrap();
        assert_eq!(
            alloc::format!("{:?}", s.prog.ops),
            alloc::format!("{:?}", p.ops)
        );
        assert_eq!(s.keep, vec![0, 1, 2, 3]);
        // a fixed variable that is not the one of the windows: nothing changes either
        let (rq0, v0, mut pin) = pinned("alice", &[]);
        pin.resource = pin.principal.clone();
        let s = slice_program(
            p.clone(),
            &vec![0; 4],
            &rq0,
            &v0,
            &pin,
            &fx(false, false, true),
        )
        .unwrap();
        assert_eq!(
            alloc::format!("{:?}", s.prog.ops),
            alloc::format!("{:?}", p.ops)
        );
    }

    #[test]
    fn pin_must_hold_distinct_uids() {
        let p = in_policies();
        let (rq0, v0, mut pin) = pinned("alice", &["admins", "b"]);
        pin.principal.push(pin.principal[0]);
        let r = slice_program(
            p.clone(),
            &vec![0; 4],
            &rq0,
            &v0,
            &pin,
            &fx(true, false, false),
        );
        assert_eq!(r.err(), Some(SliceError::Pin(0)));
        let (rq0, v0, mut pin) = pinned("alice", &["admins"]);
        pin.principal.push(0); // the store segment
        let r = slice_program(p, &vec![0; 4], &rq0, &v0, &pin, &fx(true, false, false));
        assert_eq!(r.err(), Some(SliceError::Pin(0)));
    }

    #[test]
    fn hierarchy_matches_each_case() {
        let (rq0, _, pin) = pinned("alice", &["admins", "staff"]);
        let p1 = fx(true, false, false);
        let (rq, v) = request("alice", "view", "d1");
        let both: &[(&str, &str)] = &[("Group", "admins"), ("Group", "staff")];
        // exact closure (the parent `admins` of `staff` gives the same closure)
        let ix = index(&[("User", "alice", both)]);
        assert_eq!(slice_hier_matches(&ix, &rq0, &pin, &rq, &v, &p1), 0);
        let ix = index(&[
            ("User", "alice", &[("Group", "staff")]),
            ("Group", "staff", &[("Group", "admins")]),
        ]);
        assert_eq!(slice_hier_matches(&ix, &rq0, &pin, &rq, &v, &p1), 0);
        // an extra ancestor
        let ix = index(&[(
            "User",
            "alice",
            &[("Group", "admins"), ("Group", "staff"), ("Group", "x")],
        )]);
        assert_eq!(slice_hier_matches(&ix, &rq0, &pin, &rq, &v, &p1), 1);
        // a missing ancestor
        let ix = index(&[("User", "alice", &[("Group", "admins")])]);
        assert_eq!(slice_hier_matches(&ix, &rq0, &pin, &rq, &v, &p1), 1);
        // the same count, another ancestor
        let ix = index(&[("User", "alice", &[("Group", "admins"), ("Group", "x")])]);
        assert_eq!(slice_hier_matches(&ix, &rq0, &pin, &rq, &v, &p1), 1);
        // absent entity: matches only the empty closure
        let ix = index(&[("User", "bob", both)]);
        assert_eq!(slice_hier_matches(&ix, &rq0, &pin, &rq, &v, &p1), 1);
        let (rq0e, _, empty) = pinned("alice", &[]);
        assert_eq!(slice_hier_matches(&ix, &rq0e, &empty, &rq, &v, &p1), 0);
        assert_eq!(
            slice_hier_matches(&SortedIndex::default(), &rq0e, &empty, &rq, &v, &p1),
            0
        );
        // an entity with ancestors against the empty closure
        let ix = index(&[("User", "alice", &[("Group", "admins")])]);
        assert_eq!(slice_hier_matches(&ix, &rq0e, &empty, &rq, &v, &p1), 1);
        // the first variable that differs is named; a variable not fixed is not compared
        let (mut rq0r, _) = request("alice", "view", "d1");
        let g = uid_in(&mut rq0r, SEG_REQUEST, "Group", "public");
        let pr = Pin {
            hier: true,
            principal: Vec::new(),
            action: Vec::new(),
            resource: vec![g],
        };
        let ix = index(&[
            ("User", "alice", &[("Group", "admins")]),
            ("Doc", "d1", &[("Group", "public")]),
        ]);
        assert_eq!(
            slice_hier_matches(&ix, &rq0r, &pr, &rq, &v, &fx(false, false, true)),
            0
        );
        assert_eq!(
            slice_hier_matches(&ix, &rq0r, &pr, &rq, &v, &fx(true, false, true)),
            1
        );
        let ix = index(&[("Doc", "d1", &[])]);
        assert_eq!(
            slice_hier_matches(&ix, &rq0r, &pr, &rq, &v, &fx(true, true, true)),
            3
        );
    }
}
