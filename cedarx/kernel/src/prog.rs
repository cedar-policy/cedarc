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

//! Instructions, stack cells, and the load-time program check.
//!
//! [`verify`] checks once what the VM loop relies on:
//!
//! - the program is not empty, and every successor of an instruction is a
//!   later instruction of the program (jumps go forward, and no instruction
//!   falls off the end); `trybeg t` has two successors, the next instruction
//!   and its handler `t`, and is at height 0 (compiled programs install
//!   handlers at the top of a block), so a caught error resumes at `t` with an
//!   empty stack;
//! - the stack height before each reachable instruction is the same on every
//!   path to it and is at least what the instruction pops; `cap` bounds it;
//!   `pickst d` reads a cell below the height (`d < height`).
//!
//! The Verus specification of these facts is `wf` (`verus_spec` of `verify`
//! and `requires` of `exec`).

use alloc::boxed::Box;
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A Cedar evaluation error (`Cedar.Spec.Error`).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq, Hash))]
pub enum CedarError {
    EntityDoesNotExist,
    AttrDoesNotExist,
    TagDoesNotExist,
    TypeError,
    ArithBoundsError,
    ExtensionError,
}

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Display for CedarError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CedarError::EntityDoesNotExist => write!(f, "entity does not exist"),
            CedarError::AttrDoesNotExist => write!(f, "attribute does not exist"),
            CedarError::TagDoesNotExist => write!(f, "tag does not exist"),
            CedarError::TypeError => write!(f, "type error"),
            CedarError::ArithBoundsError => write!(f, "arithmetic overflow"),
            CedarError::ExtensionError => write!(f, "extension function error"),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl core::error::Error for CedarError {}

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Var {
    Principal,
    Action,
    Resource,
    Context,
}

/// An element of a `like` pattern; a character is a Unicode scalar value.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum PatElem {
    Star,
    Char(u32),
}

/// `mkrec_`: `n` stack cells; field `i` has the key at literal address
/// `keys[i]` and the value of cell `idx[i]`, counted from the bottom of the
/// `n`. Keys are sorted by bytes, without duplicates; `idx[i] < n`.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct MkRec {
    pub n: u32,
    pub keys: Vec<u32>,
    pub idx: Vec<u32>,
}

/// A decoded instruction. The names follow `PInstr` (`spec/CedarxSpec/Exec/VM.lean`).
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum Op {
    PushBool(bool),
    PushInt(i64),
    /// `pshnum t i`: a decimal, datetime or duration literal; the decoder
    /// checks that `t` is `TAG_DEC`, `TAG_DT` or `TAG_DUR`.
    PushNum(u8, i64),
    PushRef(u8, u32),
    LoadVar(Var),
    Jmp(u32),
    JmpFalse(u32),
    JmpTrue(u32),
    /// `jmpact tbl d`: jump to the target of the entry of `tbl` whose UID
    /// literal (an address in the literal segment) is the request's action, else
    /// to `d`. An entry is (literal, target, `index::uid_fp` of the literal). The
    /// decoder checks that the UIDs are strictly increasing in the key order of
    /// the index (`decode::act_sorted`), and `exec::jmp_act` searches the table
    /// by bisection on the third field.
    JmpAct(Vec<(u32, u32, u32)>, u32),
    /// `jmpuid v tbl d`: `jmpact` on the UID of the request variable `v` (the
    /// principal or the resource) instead of the action. The decoder checks
    /// `v` and the order of the table as for `jmpact`.
    JmpUid(Var, Vec<(u32, u32, u32)>, u32),
    Ret,
    Not,
    Neg,
    IsEmpty,
    IsType(Vec<u8>),
    Like(Vec<PatElem>),
    Eq,
    Lt,
    Le,
    Add,
    Sub,
    Mul,
    In,
    Contains,
    ContainsAll,
    ContainsAny,
    HasTag,
    GetTag,
    /// The attribute, and the position the compiler guesses for it in the
    /// record (`rec_find_at`); `u32::MAX` for no guess.
    GetAttr(Vec<u8>, u32),
    HasAttr(Vec<u8>),
    HasAttrs(Vec<Vec<u8>>),
    MkSet(u32),
    /// Boxed, so that `Op` is not as large as a `MkRec` (40 bytes, not 56).
    MkRec(Box<MkRec>),
    DtOffset,
    DtSince,
    DecLt,
    DecLe,
    DecGt,
    DecGe,
    DurMs,
    DurSecs,
    DurMins,
    DurHours,
    DurDays,
    DtTime,
    DtDate,
    IpV4,
    IpV6,
    IpLoopback,
    IpMulticast,
    IpRange(u32),
    Raise(CedarError),
    // The program structure (`spec/CedarxSpec/Semantics/ProgSem.lean`). Only the program loop
    // (`exec::run_prog`) executes these; `exec_step` faults on them.
    /// `setres k`: pop a boolean into result slot `k`.
    SetRes(u32),
    /// `seterr k`: result slot `k` := the status of the last caught error.
    SetErr(u32),
    /// `trybeg t`: install the error handler `t` at the current height.
    TryBeg(u32),
    /// `tryend`: remove the handler.
    TryEnd,
    /// `pickst d`: push a copy of stack cell `d`, counted from the bottom.
    Pick(u32),
    /// `dupcel k`: push a copy of the cell `k` below the top (`0` is the top).
    Dup(u32),
    /// `nipcel`: remove the cell below the top.
    Nip,
    /// `haltpg`: end the program with the result slots.
    Halt,
    // Superinstructions. The compiler does not emit them and the compiled policy set has no
    // opcode for them: `fuse` writes one over the first of two instructions of a
    // decoded program (and `fuse_var_eq` one over the first of three). The other
    // instructions stay where they are, since a jump may reach them, and `t` is the
    // instruction after the last one (the first one's position + 2, or + 3).
    /// `ldvar_ v; getatr a g`, then continue at `t`.
    VarAttr(Var, Vec<u8>, u32, u32),
    /// `pshref tag a; eqcell`, then continue at `t`.
    EqLit(u8, u32, u32),
    /// `pshint k; lssint`, then continue at `t`.
    LtInt(i64, u32),
    /// `pshint k; leqint`, then continue at `t`.
    LeInt(i64, u32),
    /// `pshbol b; setres k`, then continue at `t`.
    SetResLit(u32, bool, u32),
    /// `ldvar_ v; pshref tag a; eqcell`, then continue at `t` (the first one's position + 3;
    /// `fuse_var_eq`).
    VarEqLit(Var, u8, u32, u32),
    // `pshbol b; jmpfal t` and `pshbol b; jmptru t` become a `jmpalw` to the instruction the
    // pair goes to: `t`, or the instruction after the pair.
}

/// A stack cell. `bool` and `int` cells hold the value in `pay` (a bool as 0
/// or 1, an int as its two's complement bits); other cells hold an address.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Default, Debug, PartialEq, Eq))]
pub struct Cell {
    pub tag: u8,
    pub pay: u64,
}

/// A checked program: its instructions, the literal segment, the stack height
/// before each instruction (`NO_HEIGHT` if unreachable) and the largest height,
/// and whether a run should look up the principal's and the resource's entity
/// before it starts (`exec::Resolved`; `uses_entities`).
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Program {
    pub ops: Vec<Op>,
    pub lits: Vec<u8>,
    pub heights: Vec<u32>,
    pub cap: u32,
    pub find_principal: bool,
    pub find_resource: bool,
}

/// Does `ops` read an entity (`in`, a tag, an attribute) and load the
/// principal, and does it read an entity and load the resource? Then a run is
/// likely to look up the entity of that variable, and `exec_prog` does it once,
/// before the run. One pass for both, which stops once all three facts hold.
/// The answers only affect speed.
pub fn uses_entities(ops: &Vec<Op>) -> (bool, bool) {
    let mut reads = false;
    let mut lp = false;
    let mut lr = false;
    let mut i: usize = 0;
    // `&` and `|`, not `&&` and `||`: Aeneas translates each of those to a branch,
    // and a branch in the loop condition to a copy of the loop body.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ops.len(),
        decreases ops.len() - i
    ))]
    while (i < ops.len()) & !(reads & lp & lr) {
        let r = reads_entity(&ops[i]);
        let p = loads_var(&ops[i], Var::Principal);
        let q = loads_var(&ops[i], Var::Resource);
        reads = reads | r;
        lp = lp | p;
        lr = lr | q;
        i += 1;
    }
    (reads & lp, reads & lr)
}

/// Does `op` read an entity: `in`, a tag or an attribute?
fn reads_entity(op: &Op) -> bool {
    match op {
        Op::In
        | Op::HasTag
        | Op::GetTag
        | Op::GetAttr(_, _)
        | Op::HasAttr(_)
        | Op::HasAttrs(_)
        | Op::VarAttr(_, _, _, _) => true,
        _ => false,
    }
}

/// Is `op` `LoadVar(v)`?
fn loads_var(op: &Op, v: Var) -> bool {
    match op {
        Op::LoadVar(w) | Op::VarAttr(w, _, _, _) => var_eq(*w, v),
        _ => false,
    }
}

fn var_eq(a: Var, b: Var) -> bool {
    match (a, b) {
        (Var::Principal, Var::Principal) => true,
        (Var::Action, Var::Action) => true,
        (Var::Resource, Var::Resource) => true,
        (Var::Context, Var::Context) => true,
        _ => false,
    }
}

#[cfg(not(verus_keep_ghost))]
impl Program {
    /// The instructions.
    pub fn ops(&self) -> &[Op] {
        &self.ops
    }

    /// The largest stack height.
    pub fn max_stack(&self) -> usize {
        self.cap as usize
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const NO_HEIGHT: u32 = u32::MAX;

/// (cells popped, cells pushed) of an instruction.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(spec_effect)))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns spec_effect(op)))]
#[inline(always)]
pub fn effect(op: &Op) -> (u32, u32) {
    match op {
        Op::PushBool(_)
        | Op::PushInt(_)
        | Op::PushNum(_, _)
        | Op::PushRef(_, _)
        | Op::LoadVar(_)
        | Op::Pick(_)
        | Op::Dup(_)
        | Op::VarAttr(_, _, _, _)
        | Op::VarEqLit(_, _, _, _) => (0, 1),
        Op::Nip => (2, 1),
        Op::Not
        | Op::Neg
        | Op::IsEmpty
        | Op::IsType(_)
        | Op::Like(_)
        | Op::GetAttr(_, _)
        | Op::HasAttr(_)
        | Op::HasAttrs(_)
        | Op::DurMs
        | Op::DurSecs
        | Op::DurMins
        | Op::DurHours
        | Op::DurDays
        | Op::DtTime
        | Op::DtDate
        | Op::IpV4
        | Op::IpV6
        | Op::IpLoopback
        | Op::IpMulticast
        | Op::EqLit(_, _, _)
        | Op::LtInt(_, _)
        | Op::LeInt(_, _) => (1, 1),
        Op::Eq
        | Op::Lt
        | Op::Le
        | Op::Add
        | Op::Sub
        | Op::Mul
        | Op::In
        | Op::Contains
        | Op::ContainsAll
        | Op::ContainsAny
        | Op::HasTag
        | Op::GetTag
        | Op::DtOffset
        | Op::DtSince
        | Op::DecLt
        | Op::DecLe
        | Op::DecGt
        | Op::DecGe => (2, 1),
        Op::MkSet(n) => (*n, 1),
        Op::MkRec(m) => (m.n, 1),
        Op::IpRange(n) => (*n, 1),
        Op::Jmp(_) | Op::JmpAct(_, _) | Op::JmpUid(_, _, _) => (0, 0),
        Op::JmpFalse(_) | Op::JmpTrue(_) => (1, 0),
        Op::Ret => (1, 0),
        Op::Raise(_) => (0, 0),
        Op::SetRes(_) => (1, 0),
        Op::SetErr(_) | Op::TryBeg(_) | Op::TryEnd | Op::Halt | Op::SetResLit(_, _, _) => (0, 0),
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The successors of instruction `pc` all exist, are later, and have height
/// `h2`, where `h2` is the height after the instruction.
pub open spec fn succ_ok(ops: Seq<Op>, hs: Seq<u32>, pc: int, h2: int) -> bool {
    match ops[pc] {
        Op::Jmp(t) | Op::VarAttr(_, _, _, t) | Op::EqLit(_, _, t) | Op::LtInt(_, t) | Op::LeInt(_, t)
        | Op::SetResLit(_, _, t) | Op::VarEqLit(_, _, _, t) =>
            pc < t < ops.len() && hs[t as int] == h2,
        Op::JmpAct(tbl, d) =>
            (forall|i: int| 0 <= i < tbl.len() ==>
                pc < #[trigger] tbl[i].1 < ops.len() && hs[tbl[i].1 as int] == h2)
            && pc < d < ops.len() && hs[d as int] == h2,
        Op::JmpUid(_, tbl, d) =>
            (forall|i: int| 0 <= i < tbl.len() ==>
                pc < #[trigger] tbl[i].1 < ops.len() && hs[tbl[i].1 as int] == h2)
            && pc < d < ops.len() && hs[d as int] == h2,
        Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) =>
            pc < t < ops.len() && hs[t as int] == h2 && pc + 1 < ops.len() && hs[pc + 1] == h2,
        Op::Ret | Op::Raise(_) | Op::Halt => true,
        _ => pc + 1 < ops.len() && hs[pc + 1] == h2,
    }
}

/// The fields of an `mkrec_` refer to its operands: one index per key, each
/// below `n`.
pub open spec fn mkrec_wf(m: MkRec) -> bool {
    &&& m.keys.len() == m.idx.len()
    &&& forall|i: int| 0 <= i < m.idx.len() ==> #[trigger] m.idx[i] < m.n
}

/// What `verify` establishes about a reachable instruction.
pub open spec fn wf_at(ops: Seq<Op>, hs: Seq<u32>, cap: int, pc: int) -> bool {
    hs[pc] != NO_HEIGHT ==> {
        let (pop, push) = spec_effect(&ops[pc]);
        &&& hs[pc] <= cap
        &&& pop <= hs[pc]
        &&& hs[pc] - pop + push <= cap
        &&& succ_ok(ops, hs, pc, hs[pc] - pop + push)
        &&& (ops[pc] matches Op::IpRange(n) ==> n >= 1)
        &&& (ops[pc] matches Op::MkRec(m) ==> mkrec_wf(*m))
        &&& (ops[pc] matches Op::HasAttrs(c) ==> c.len() > 0)
        &&& (ops[pc] matches Op::Pick(d) ==> d < hs[pc])
        &&& (ops[pc] matches Op::Dup(k) ==> k < hs[pc])
        &&& (ops[pc] matches Op::TryBeg(_) ==> hs[pc] == 0)
    }
}

/// What other modules need of `spec_effect`, whose body they do not see.
pub proof fn lemma_effect(op: &Op)
    ensures
        match *op {
            Op::Jmp(_) | Op::JmpAct(_, _) | Op::JmpUid(_, _, _) | Op::Raise(_) | Op::SetErr(_) | Op::TryBeg(_) | Op::TryEnd
            | Op::Halt | Op::SetResLit(_, _, _) => spec_effect(op) == (0u32, 0u32),
            Op::JmpFalse(_) | Op::JmpTrue(_) | Op::Ret | Op::SetRes(_) => spec_effect(op) == (1u32, 0u32),
            Op::PushBool(_) | Op::PushInt(_) | Op::PushNum(_, _) | Op::PushRef(_, _) | Op::LoadVar(_)
            | Op::Pick(_) | Op::Dup(_) | Op::VarAttr(_, _, _, _) | Op::VarEqLit(_, _, _, _) =>
                spec_effect(op) == (0u32, 1u32),
            Op::MkSet(n) | Op::IpRange(n) => spec_effect(op) == (n, 1u32),
            Op::MkRec(m) => spec_effect(op) == (m.n, 1u32),
            Op::Not | Op::Neg | Op::IsEmpty | Op::IsType(_) | Op::Like(_) | Op::GetAttr(_, _)
            | Op::HasAttr(_) | Op::HasAttrs(_) | Op::DurMs | Op::DurSecs | Op::DurMins | Op::DurHours
            | Op::DurDays | Op::DtTime | Op::DtDate | Op::IpV4 | Op::IpV6 | Op::IpLoopback
            | Op::IpMulticast | Op::EqLit(_, _, _) | Op::LtInt(_, _) | Op::LeInt(_, _) =>
                spec_effect(op) == (1u32, 1u32),
            _ => spec_effect(op) == (2u32, 1u32),
        },
{
}

/// `wf_at` is preserved by raising `cap` and by filling in successor heights
/// that were `NO_HEIGHT`.
pub proof fn lemma_wf_at_mono(ops: Seq<Op>, hs1: Seq<u32>, hs2: Seq<u32>, cap1: int, cap2: int, q: int)
    requires
        0 <= q < ops.len(), hs1.len() == ops.len(), hs2.len() == ops.len(),
        wf_at(ops, hs1, cap1, q), cap1 <= cap2, cap1 < NO_HEIGHT, hs2[q] == hs1[q],
        forall|k: int| 0 <= k < ops.len() && hs1[k] != NO_HEIGHT ==> #[trigger] hs2[k] == hs1[k],
    ensures
        wf_at(ops, hs2, cap2, q),
{
}

pub open spec fn wf(p: &Program) -> bool {
    &&& p.ops.len() > 0
    &&& p.heights.len() == p.ops.len()
    &&& p.heights[0] == 0
    &&& p.cap < NO_HEIGHT
    &&& forall|pc: int| 0 <= pc < p.ops.len() ==> #[trigger] wf_at(p.ops@, p.heights@, p.cap as int, pc)
}

}

/// Record height `h` for instruction `t`, a successor of `pc`, unless `t` is
/// not a later instruction or already has another height.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(hs).len() == n,
    ensures
        final(hs).len() == n,
        r is Ok ==> pc < t < n && final(hs)[t as int] == h,
        forall|k: int| 0 <= k < n && old(hs)[k] != NO_HEIGHT ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k < n && k != t ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k <= pc && k < n ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k < n && final(hs)[k] != old(hs)[k] ==> final(hs)[k] == h,
))]
fn join(hs: &mut Vec<u32>, n: usize, pc: usize, t: usize, h: u32) -> Result<(), VerifyError> {
    if t <= pc || t >= n {
        return Err(VerifyError::Successor(pc));
    }
    let cur = hs[t];
    if cur == NO_HEIGHT {
        hs[t] = h;
        Ok(())
    } else if cur == h {
        Ok(())
    } else {
        Err(VerifyError::Height(t))
    }
}

/// Why `verify` rejected a program; `pc` is the instruction.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum VerifyError {
    /// No instructions, or more than `NO_HEIGHT - 1`.
    Size,
    /// `isInRange` with no operand.
    NoRange(usize),
    /// Pops more cells than the stack has.
    Underflow(usize),
    /// The stack height would reach `NO_HEIGHT`.
    TooHigh(usize),
    /// A successor is not a later instruction (a backward jump, or falling
    /// off the end).
    Successor(usize),
    /// A successor is reached with two different stack heights.
    Height(usize),
    /// `mkrec_` with not one index per key, or an index not below `n`.
    Record(usize),
    /// `hasatc` with no attribute.
    EmptyChain(usize),
    /// `pickst d` with `d` not below the stack height.
    Pick(usize),
    /// `dupcel k` with `k` not below the stack height.
    Dup(usize),
    /// `trybeg` above stack height 0.
    Handler(usize),
}

/// `mkrec_wf(m)`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == mkrec_wf(*m)
))]
fn mkrec_ok(m: &MkRec) -> bool {
    if m.keys.len() != m.idx.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= m.idx.len(), forall|k: int| 0 <= k < i ==> #[trigger] m.idx[k] < m.n,
        decreases m.idx.len() - i
    ))]
    while i < m.idx.len() {
        if m.idx[i] >= m.n {
            return false;
        }
        i += 1;
    }
    true
}

/// `n` copies of `NO_HEIGHT`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == n, forall|j: int| 0 <= j < n ==> r[j] == NO_HEIGHT
))]
fn no_heights(n: usize) -> Vec<u32> {
    alloc::vec![NO_HEIGHT; n]
}

/// The successors of `op`: (has a jump target, the target, falls through).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match *op {
            Op::Jmp(t) | Op::VarAttr(_, _, _, t) | Op::EqLit(_, _, t) | Op::LtInt(_, t) | Op::LeInt(_, t)
            | Op::SetResLit(_, _, t) | Op::VarEqLit(_, _, _, t) => r == (true, t, false),
            Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => r == (true, t, true),
            Op::Ret | Op::Raise(_) | Op::Halt | Op::JmpAct(_, _) | Op::JmpUid(_, _, _) => r == (false, 0u32, false),
            _ => r == (false, 0u32, true),
        }
))]
#[inline(always)]
pub fn successors(op: &Op) -> (bool, u32, bool) {
    match op {
        Op::Jmp(t)
        | Op::VarAttr(_, _, _, t)
        | Op::EqLit(_, _, t)
        | Op::LtInt(_, t)
        | Op::LeInt(_, t)
        | Op::SetResLit(_, _, t)
        | Op::VarEqLit(_, _, _, t) => (true, *t, false),
        Op::JmpFalse(t) | Op::JmpTrue(t) | Op::TryBeg(t) => (true, *t, true),
        Op::Ret | Op::Raise(_) | Op::Halt | Op::JmpAct(_, _) | Op::JmpUid(_, _, _) => {
            (false, 0, false)
        }
        _ => (false, 0, true),
    }
}

/// Record height `h` for every target of a `jmpact` table and for its
/// default `d` (`join`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(hs).len() == n, h != NO_HEIGHT,
    ensures
        final(hs).len() == n,
        r is Ok ==> pc < d < n && final(hs)[d as int] == h,
        r is Ok ==> forall|i: int| 0 <= i < tbl.len() ==>
            pc < #[trigger] tbl[i].1 < n && final(hs)[tbl[i].1 as int] == h,
        forall|k: int| 0 <= k < n && old(hs)[k] != NO_HEIGHT ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k <= pc && k < n ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k < n && final(hs)[k] != NO_HEIGHT && old(hs)[k] == NO_HEIGHT ==>
            final(hs)[k] == h,
))]
fn join_table(
    hs: &mut Vec<u32>,
    n: usize,
    pc: usize,
    tbl: &Vec<(u32, u32, u32)>,
    d: u32,
    h: u32,
) -> Result<(), VerifyError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hs.len() == n, i <= tbl.len(), h != NO_HEIGHT,
            forall|j: int| 0 <= j < i ==> pc < #[trigger] tbl[j].1 < n && hs[tbl[j].1 as int] == h,
            forall|k: int| 0 <= k < n && old(hs)[k] != NO_HEIGHT ==> hs[k] == old(hs)[k],
            forall|k: int| 0 <= k <= pc && k < n ==> hs[k] == old(hs)[k],
            forall|k: int| 0 <= k < n && hs[k] != NO_HEIGHT && old(hs)[k] == NO_HEIGHT ==> hs[k] == h,
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        let (_, t, _) = tbl[i];
        join(hs, n, pc, t as usize, h)?;
        i += 1;
    }
    join(hs, n, pc, d as usize, h)
}

/// The joins of an instruction beyond its jump target and fall-through: the
/// targets of a `jmpact` (`join_table`); none for the others.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(hs).len() == n, h != NO_HEIGHT,
    ensures
        final(hs).len() == n,
        r is Ok ==> match *op {
            Op::JmpAct(tbl, d) =>
                (forall|i: int| 0 <= i < tbl.len() ==>
                    pc < #[trigger] tbl[i].1 < n && final(hs)[tbl[i].1 as int] == h)
                && pc < d < n && final(hs)[d as int] == h,
            Op::JmpUid(_, tbl, d) =>
                (forall|i: int| 0 <= i < tbl.len() ==>
                    pc < #[trigger] tbl[i].1 < n && final(hs)[tbl[i].1 as int] == h)
                && pc < d < n && final(hs)[d as int] == h,
            _ => true,
        },
        forall|k: int| 0 <= k < n && old(hs)[k] != NO_HEIGHT ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k <= pc && k < n ==> final(hs)[k] == old(hs)[k],
        forall|k: int| 0 <= k < n && final(hs)[k] != NO_HEIGHT && old(hs)[k] == NO_HEIGHT ==>
            final(hs)[k] == h,
))]
fn join_extra(hs: &mut Vec<u32>, n: usize, pc: usize, op: &Op, h: u32) -> Result<(), VerifyError> {
    match op {
        Op::JmpAct(tbl, d) => join_table(hs, n, pc, tbl, *d, h),
        Op::JmpUid(_, tbl, d) => join_table(hs, n, pc, tbl, *d, h),
        _ => Ok(()),
    }
}

/// The pass of `verify` over the instructions: fill in `hs`, and return the
/// largest height, or the first check that fails.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        0 < ops.len() < NO_HEIGHT, old(hs).len() == ops.len(), old(hs)[0] == 0,
        forall|k: int| 1 <= k < ops.len() ==> old(hs)[k] == NO_HEIGHT,
    ensures
        final(hs).len() == ops.len(), final(hs)[0] == 0,
        r matches Ok(cap) ==> cap < NO_HEIGHT &&
            forall|q: int| 0 <= q < ops.len() ==> #[trigger] wf_at(ops@, final(hs)@, cap as int, q),
))]
fn heights(ops: &Vec<Op>, hs: &mut Vec<u32>) -> Result<u32, VerifyError> {
    let n = ops.len();
    let mut cap: u32 = 0;
    let mut pc: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc <= n, n == ops.len(), n < NO_HEIGHT, hs.len() == n, hs[0] == 0, cap < NO_HEIGHT,
            forall|q: int| 0 <= q < pc ==> #[trigger] wf_at(ops@, hs@, cap as int, q),
            forall|q: int| pc <= q < n && #[trigger] hs[q] != NO_HEIGHT ==> hs[q] <= cap,
        decreases n - pc
    ))]
    while pc < n {
        let h = hs[pc];
        if h != NO_HEIGHT {
            proof_decl! { let ghost hs0 = hs@; let ghost cap0 = cap; }
            let op = &ops[pc];
            if let Op::IpRange(0) = op {
                return Err(VerifyError::NoRange(pc));
            }
            if let Op::MkRec(m) = op {
                if !mkrec_ok(m) {
                    return Err(VerifyError::Record(pc));
                }
            }
            if let Op::HasAttrs(c) = op {
                if c.len() == 0 {
                    return Err(VerifyError::EmptyChain(pc));
                }
            }
            if let Op::Pick(d) = op {
                if *d >= h {
                    return Err(VerifyError::Pick(pc));
                }
            }
            if let Op::Dup(k) = op {
                if *k >= h {
                    return Err(VerifyError::Dup(pc));
                }
            }
            if let Op::TryBeg(_) = op {
                if h != 0 {
                    return Err(VerifyError::Handler(pc));
                }
            }
            let (pop, push) = effect(op);
            if h < pop {
                return Err(VerifyError::Underflow(pc));
            }
            let h2 = h - pop;
            if h2 >= NO_HEIGHT - 1 || push > NO_HEIGHT - 1 - h2 {
                return Err(VerifyError::TooHigh(pc));
            }
            let h2 = h2 + push;
            join_extra(hs, n, pc, op, h2)?;
            proof_decl! { let ghost hsj = hs@; }
            // (has a jump target, the target, falls through)
            let (jumps, t, falls) = successors(op);
            if jumps {
                join(hs, n, pc, t as usize, h2)?;
            }
            proof_decl! { let ghost hs1 = hs@; }
            if falls {
                join(hs, n, pc, pc + 1, h2)?;
            }
            if h2 > cap {
                cap = h2;
            }
            proof! {
                assert forall|k: int| 0 <= k < n && hs0[k] != NO_HEIGHT implies #[trigger] hs@[k] == hs0[k] by {
                    assert(hsj[k] == hs0[k]);
                    assert(hs1[k] == hs0[k]);
                }
                assert forall|q: int| 0 <= q < pc implies #[trigger] wf_at(ops@, hs@, cap as int, q) by {
                    assert(wf_at(ops@, hs0, cap0 as int, q));
                    assert(hsj[q] == hs0[q]);
                    assert(hs1[q] == hs0[q]);
                    lemma_wf_at_mono(ops@, hs0, hs@, cap0 as int, cap as int, q);
                }
                assert(hsj[pc as int] == hs0[pc as int]);
                assert(hs1[pc as int] == hs0[pc as int]);
                assert(wf_at(ops@, hs@, cap as int, pc as int));
                assert forall|q: int| pc + 1 <= q < n && #[trigger] hs[q] != NO_HEIGHT implies hs[q] <= cap by {
                    if hs0[q] != NO_HEIGHT {
                        assert(hsj[q] == hs0[q]);
                        assert(hs1[q] == hs0[q]);
                    } else if hsj[q] != NO_HEIGHT {
                        assert(hsj[q] == h2);
                        assert(hs1[q] == h2);
                    } else if hs1[q] != NO_HEIGHT {
                        assert(hs1[q] == h2);
                    }
                }
            }
        }
        pc += 1;
    }
    Ok(cap)
}

/// Check `ops` (see the module documentation) and build the program.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(p) ==> wf(&p)
))]
pub fn verify(ops: Vec<Op>, lits: Vec<u8>) -> Result<Program, VerifyError> {
    let n = ops.len();
    if n == 0 || n >= NO_HEIGHT as usize {
        return Err(VerifyError::Size);
    }
    let mut hs = no_heights(n);
    hs[0] = 0;
    let cap = heights(&ops, &mut hs)?;
    let (find_principal, find_resource) = uses_entities(&ops);
    Ok(Program {
        ops,
        lits,
        heights: hs,
        cap,
        find_principal,
        find_resource,
    })
}

#[cfg(verus_keep_ghost)]
verus! {

/// `f` is the superinstruction of `a` followed by `b`, continuing at `t` (`fused_at`).
pub open spec fn fused_spec(a: Op, b: Op, t: u32, f: Op) -> bool {
    ||| (a matches Op::LoadVar(_) && b matches Op::GetAttr(_, _) && f matches Op::VarAttr(_, _, _, t2) && t2 == t)
    ||| (a matches Op::PushRef(_, _) && b matches Op::Eq && f matches Op::EqLit(_, _, t2) && t2 == t)
    ||| (a matches Op::PushInt(_) && b matches Op::Lt && f matches Op::LtInt(_, t2) && t2 == t)
    ||| (a matches Op::PushInt(_) && b matches Op::Le && f matches Op::LeInt(_, t2) && t2 == t)
    ||| (a matches Op::PushBool(_) && b matches Op::SetRes(_) && f matches Op::SetResLit(_, _, t2) && t2 == t)
    ||| (a matches Op::PushBool(c) && b matches Op::JmpFalse(t1) && f == Op::Jmp(if c { t } else { t1 }))
    ||| (a matches Op::PushBool(c) && b matches Op::JmpTrue(t1) && f == Op::Jmp(if c { t1 } else { t }))
}

/// Instruction `q` of `ops` is instruction `q` of `ops0`, or the superinstruction of
/// instructions `q` and `q + 1` of `ops0`.
pub open spec fn fuse_at_ok(ops0: Seq<Op>, ops: Seq<Op>, q: int) -> bool {
    ||| ops[q] == ops0[q]
    ||| (q + 1 < ops0.len() && q + 2 < NO_HEIGHT && fused_spec(ops0[q], ops0[q + 1], (q + 2) as u32, ops[q]))
}

/// Instruction `q` of `ops` is instruction `q` of `ops1`, or `VarEqLit` for a `ldvar_` at `q`
/// followed by an `EqLit` (`fuse_var_eq`).
pub open spec fn fuse_var_eq_ok(ops1: Seq<Op>, ops: Seq<Op>, q: int) -> bool {
    ||| ops[q] == ops1[q]
    ||| (q + 1 < ops1.len() && (ops1[q] matches Op::LoadVar(_))
        && (ops1[q + 1] matches Op::EqLit(_, _, t) && ops[q] matches Op::VarEqLit(_, _, _, t2) && t2 == t))
}

/// `VarEqLit` over `ldvar_ v; EqLit tag a t` has the effect of the two, `(0, 1)`, and
/// continues at `t` with the height after `EqLit`, which is the height after `ldvar_`.
pub proof fn lemma_fuse_var_eq_wf_at(ops1: Seq<Op>, ops: Seq<Op>, hs: Seq<u32>, cap: int, q: int)
    requires
        0 <= q < ops1.len(), ops.len() == ops1.len(), hs.len() == ops1.len(), cap < NO_HEIGHT,
        wf_at(ops1, hs, cap, q),
        q + 1 < ops1.len() ==> wf_at(ops1, hs, cap, q + 1),
        fuse_var_eq_ok(ops1, ops, q),
    ensures
        wf_at(ops, hs, cap, q),
{
    lemma_effect(&ops1[q]);
    lemma_effect(&ops[q]);
    if q + 1 < ops1.len() {
        lemma_effect(&ops1[q + 1]);
    }
}

/// A superinstruction where `verify` accepted the two instructions it stands for has
/// what `wf_at` asks with the same heights: its effect is the effect of the pair, and its
/// successor `t` is the successor of the second instruction.
pub proof fn lemma_fuse_wf_at(ops0: Seq<Op>, ops: Seq<Op>, hs: Seq<u32>, cap: int, q: int)
    requires
        0 <= q < ops0.len(), ops.len() == ops0.len(), hs.len() == ops0.len(), cap < NO_HEIGHT,
        wf_at(ops0, hs, cap, q),
        q + 1 < ops0.len() ==> wf_at(ops0, hs, cap, q + 1),
        fuse_at_ok(ops0, ops, q),
    ensures
        wf_at(ops, hs, cap, q),
{
    lemma_effect(&ops0[q]);
    lemma_effect(&ops[q]);
    if q + 1 < ops0.len() {
        lemma_effect(&ops0[q + 1]);
    }
}

}

/// The superinstruction for the instruction `a` followed by `b`, which continues at
/// `t`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==> fused_spec(*a, *b, t, f)
))]
fn fused_at(a: &Op, b: &Op, t: u32) -> Option<Op> {
    match a {
        Op::LoadVar(v) => match b {
            Op::GetAttr(n, g) => Some(Op::VarAttr(*v, n.clone(), *g, t)),
            _ => None,
        },
        Op::PushRef(tag, r) => match b {
            Op::Eq => Some(Op::EqLit(*tag, *r, t)),
            _ => None,
        },
        Op::PushInt(k) => match b {
            Op::Lt => Some(Op::LtInt(*k, t)),
            Op::Le => Some(Op::LeInt(*k, t)),
            _ => None,
        },
        Op::PushBool(c) => match b {
            Op::SetRes(k) => Some(Op::SetResLit(*k, *c, t)),
            Op::JmpFalse(t1) => Some(Op::Jmp(if *c { t } else { *t1 })),
            Op::JmpTrue(t1) => Some(Op::Jmp(if *c { *t1 } else { t })),
            _ => None,
        },
        _ => None,
    }
}

/// Write a superinstruction over the first of each pair of instructions that has
/// one (`fused_at`). The instructions keep their positions: instruction `pc + 1`
/// is unchanged, and the superinstruction at `pc` continues at `pc + 2`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.len() == ops.len(),
        forall|q: int| 0 <= q < ops.len() ==> #[trigger] fuse_at_ok(ops@, r@, q),
))]
pub fn fuse(ops: Vec<Op>) -> Vec<Op> {
    let mut ops = ops;
    proof_decl! { let ghost ops0 = ops@; }
    let n = ops.len();
    let mut pc: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc <= n, n == ops.len(), n == ops0.len(),
            forall|q: int| pc <= q < n ==> ops@[q] == ops0[q],
            forall|q: int| 0 <= q < pc ==> #[trigger] fuse_at_ok(ops0, ops@, q),
        decreases n - pc
    ))]
    while pc < n {
        if pc + 1 < n && pc + 2 < NO_HEIGHT as usize {
            match fused_at(&ops[pc], &ops[pc + 1], (pc + 2) as u32) {
                Some(f) => {
                    proof_decl! { let ghost before = ops@; }
                    ops[pc] = f;
                    proof! {
                        assert forall|q: int| 0 <= q < pc implies #[trigger] fuse_at_ok(ops0, ops@, q) by {
                            assert(fuse_at_ok(ops0, before, q));
                            assert(ops@[q] == before[q]);
                        }
                        assert(fuse_at_ok(ops0, ops@, pc as int));
                    }
                }
                None => {
                    proof! { assert(fuse_at_ok(ops0, ops@, pc as int)); }
                }
            }
        } else {
            proof! { assert(fuse_at_ok(ops0, ops@, pc as int)); }
        }
        pc += 1;
    }
    ops
}

/// The superinstruction for `ldvar_ v` followed by `EqLit tag a t`, if `a` and `b` are those.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(f) ==>
        a matches Op::LoadVar(_) && b matches Op::EqLit(_, _, t) && f matches Op::VarEqLit(_, _, _, t2) && t2 == t
))]
fn var_eq_at(a: &Op, b: &Op) -> Option<Op> {
    match a {
        Op::LoadVar(v) => match b {
            Op::EqLit(tag, r, t) => Some(Op::VarEqLit(*v, *tag, *r, *t)),
            _ => None,
        },
        _ => None,
    }
}

/// The second pass of `fuse_program`: `VarEqLit` over each `ldvar_` followed by an `EqLit`,
/// that is, over `ldvar_ v; pshref tag a; eqcell`, which continues at the position of the
/// `ldvar_` plus 3. As in `fuse`, the instructions keep their positions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.len() == ops.len(),
        forall|q: int| 0 <= q < ops.len() ==> #[trigger] fuse_var_eq_ok(ops@, r@, q),
))]
pub fn fuse_var_eq(ops: Vec<Op>) -> Vec<Op> {
    let mut ops = ops;
    proof_decl! { let ghost ops1 = ops@; }
    let n = ops.len();
    let mut pc: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc <= n, n == ops.len(), n == ops1.len(),
            forall|q: int| pc <= q < n ==> ops@[q] == ops1[q],
            forall|q: int| 0 <= q < pc ==> #[trigger] fuse_var_eq_ok(ops1, ops@, q),
        decreases n - pc
    ))]
    while pc < n {
        if pc + 1 < n {
            match var_eq_at(&ops[pc], &ops[pc + 1]) {
                Some(f) => {
                    proof_decl! { let ghost before = ops@; }
                    ops[pc] = f;
                    proof! {
                        assert forall|q: int| 0 <= q < pc implies #[trigger] fuse_var_eq_ok(ops1, ops@, q) by {
                            assert(fuse_var_eq_ok(ops1, before, q));
                            assert(ops@[q] == before[q]);
                        }
                        assert(fuse_var_eq_ok(ops1, ops@, pc as int));
                    }
                }
                None => {
                    proof! { assert(fuse_var_eq_ok(ops1, ops@, pc as int)); }
                }
            }
        } else {
            proof! { assert(fuse_var_eq_ok(ops1, ops@, pc as int)); }
        }
        pc += 1;
    }
    ops
}

/// `p` with superinstructions (`fuse`, then `fuse_var_eq`). The heights, the stack bound
/// and the lookup flags stay those of `p`: the superinstruction at `pc` has the effect of
/// the instructions it stands for and continues where the last one does
/// (`lemma_fuse_wf_at`, `lemma_fuse_var_eq_wf_at`), so the program is checked without
/// running `verify` again.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(&p),
    ensures wf(&r),
))]
pub fn fuse_program(p: Program) -> Program {
    let Program {
        ops,
        lits,
        heights,
        cap,
        find_principal,
        find_resource,
    } = p;
    proof_decl! { let ghost ops0 = ops@; }
    let ops = fuse(ops);
    proof! {
        assert forall|q: int| 0 <= q < ops.len() implies #[trigger] wf_at(ops@, heights@, cap as int, q) by {
            assert(wf_at(ops0, heights@, cap as int, q));
            if q + 1 < ops0.len() {
                assert(wf_at(ops0, heights@, cap as int, q + 1));
            }
            assert(fuse_at_ok(ops0, ops@, q));
            lemma_fuse_wf_at(ops0, ops@, heights@, cap as int, q);
        }
    }
    proof_decl! { let ghost ops1 = ops@; }
    let ops = fuse_var_eq(ops);
    proof! {
        assert forall|q: int| 0 <= q < ops.len() implies #[trigger] wf_at(ops@, heights@, cap as int, q) by {
            assert(wf_at(ops1, heights@, cap as int, q));
            if q + 1 < ops1.len() {
                assert(wf_at(ops1, heights@, cap as int, q + 1));
            }
            assert(fuse_var_eq_ok(ops1, ops@, q));
            lemma_fuse_var_eq_wf_at(ops1, ops@, heights@, cap as int, q);
        }
    }
    Program {
        ops,
        lits,
        heights,
        cap,
        find_principal,
        find_resource,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mem::TAG_UID;
    use alloc::vec;

    /// The pairs that have a superinstruction are fused in place, the second instruction
    /// keeps its position, and `verify` accepts the result too.
    #[test]
    fn fuse_in_place() {
        let ops = vec![
            Op::LoadVar(Var::Context),         // 0
            Op::GetAttr(vec![b'n'], 0),        // 1
            Op::PushInt(3),                    // 2
            Op::Lt,                            // 3
            Op::JmpFalse(9),                   // 4
            Op::LoadVar(Var::Principal),       // 5
            Op::PushRef(TAG_UID, 0x8000_0000), // 6
            Op::Eq,                            // 7
            Op::Ret,                           // 8
            Op::PushBool(false),               // 9
            Op::Ret,                           // 10
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let q = fuse_program(p.clone());
        assert_eq!(q.ops.len(), p.ops.len());
        assert!(matches!(q.ops[0], Op::VarAttr(Var::Context, _, 0, 2)));
        assert!(matches!(q.ops[1], Op::GetAttr(_, 0)));
        assert!(matches!(q.ops[2], Op::LtInt(3, 4)));
        assert!(matches!(q.ops[3], Op::Lt));
        assert!(matches!(
            q.ops[5],
            Op::VarEqLit(Var::Principal, TAG_UID, 0x8000_0000, 8)
        ));
        assert!(matches!(q.ops[6], Op::EqLit(TAG_UID, 0x8000_0000, 8)));
        // the heights are those `verify` computed for the program without them
        assert_eq!(q.heights, p.heights);
        assert!(verify(q.ops.clone(), Vec::new()).is_ok());
    }

    /// A boolean literal before `setres`, `jmpfal` or `jmptru`.
    #[test]
    fn fuse_bool_literal() {
        let ops = vec![
            Op::PushBool(false), // 0
            Op::SetRes(0),       // 1
            Op::PushBool(true),  // 2
            Op::JmpFalse(9),     // 3
            Op::PushBool(false), // 4
            Op::JmpFalse(9),     // 5
            Op::PushBool(true),  // 6
            Op::JmpTrue(9),      // 7
            Op::Halt,            // 8
            Op::Halt,            // 9
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let q = fuse_program(p.clone());
        assert!(matches!(q.ops[0], Op::SetResLit(0, false, 2)));
        assert!(matches!(q.ops[1], Op::SetRes(0)));
        assert!(matches!(q.ops[2], Op::Jmp(4)));
        assert!(matches!(q.ops[4], Op::Jmp(9)));
        assert!(matches!(q.ops[6], Op::Jmp(9)));
        assert_eq!(q.heights, p.heights);
        assert!(verify(q.ops.clone(), Vec::new()).is_ok());
    }

    /// The second instruction of a pair that a jump reaches is still reached.
    #[test]
    fn fuse_keeps_jump_targets() {
        let ops = vec![
            Op::PushInt(5),     // 0
            Op::PushInt(7),     // 1
            Op::PushBool(true), // 2
            Op::JmpTrue(6),     // 3
            Op::Nip,            // 4
            Op::PushInt(9),     // 5
            Op::Lt,             // 6: after 5, and the target of 3
            Op::Ret,            // 7
        ];
        let p = verify(ops, Vec::new()).unwrap();
        let q = fuse_program(p);
        assert!(matches!(q.ops[5], Op::LtInt(9, 7)));
        assert!(matches!(q.ops[6], Op::Lt));
        assert_eq!(verify(q.ops.clone(), Vec::new()).unwrap().heights[6], 2);
    }
}
