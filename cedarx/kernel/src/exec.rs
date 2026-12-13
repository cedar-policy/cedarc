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

//! The VM loop.
//!
//! The semantics is that of `go` in `spec/CedarxSpec/Exec/VM.lean`, instruction by
//! instruction, with these differences, which change how values are reached,
//! not what an instruction computes:
//!
//! - Addresses select a segment (`mem.rs`), so `ldvar_`, `pshref` and
//!   `getatr`/`gettag` push the address of the value where it is; the Lean VM
//!   copies request variables and store values into its one arena.
//! - Records are sorted by key, so `getatr`/`hasatr` binary-search and record
//!   equality compares fields pairwise.
//! - There is no fuel: `verify` checked that jumps go forward, so the loop runs
//!   each instruction at most once.
//! - Each instruction checks the tags of its operands; a mismatch is
//!   [`VmFailure::Fault`].
//!
//! Every instruction pops its operands from `stack[base..sp]`, where
//! `base = sp - pop`, writes its result (if any) to `stack[base]`, and leaves
//! `sp = base + push` (`effect`).

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::ext::*;
use crate::mem::*;
use crate::prog::*;

/// The entity store, as the VM sees it. A UID is given by its key bytes
/// `s[o..o+n]` (`mem::uid_key`).
pub trait Entities {
    /// The id of the entity with this UID, if the store has it. `a` is the
    /// address the UID was read from; the key bytes are those of the UID at
    /// `a`. The index ignores it; [`Resolved`] uses it to answer the
    /// principal and the resource without a search.
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32>;
    /// The address of the attribute record of entity `id`: in the store segment, or in the
    /// request segment for an entity of an overlay (`overlay::Overlaid`).
    fn attrs(&self, id: u32) -> u32;
    /// The address of the tag record of entity `id`: in the store segment, or in the request
    /// segment for an entity of an overlay.
    fn tags(&self, id: u32) -> u32;
    /// Is the UID with these key bytes an ancestor of entity `id`?
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool;
    /// Is a lookup costly enough that `exec_prog` should look up the
    /// principal and the resource once per run, before it starts? Only
    /// affects speed.
    fn large(&self) -> bool;
}

/// The addresses (request segment) of the four request variables.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default, PartialEq, Eq))]
pub struct Vars {
    pub principal: u32,
    pub action: u32,
    pub resource: u32,
    pub context: u32,
}

/// A failure of the VM itself. None is a Cedar outcome. `OutOfFuel` is returned only by
/// `run_prog`; the authorization functions of the crate return `Fault` or `OutOfMemory`.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
#[cfg_attr(not(verus_keep_ghost), non_exhaustive)]
pub enum VmFailure {
    /// An operand had the wrong tag.
    Fault,
    /// The working arena exceeded `SEG_MAX` bytes.
    OutOfMemory,
    /// A program ran for more steps than its fuel (`run_prog`).
    OutOfFuel,
}

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Display for VmFailure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VmFailure::Fault => write!(f, "VM fault"),
            VmFailure::OutOfMemory => write!(f, "VM out of memory"),
            VmFailure::OutOfFuel => write!(f, "VM out of fuel"),
        }
    }
}

/// How a run ended.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Outcome {
    /// `retval`: the top cell.
    Value(Cell),
    /// A Cedar evaluation error.
    Error(CedarError),
    /// `haltpg`: the program ended with its result slots (`run_prog`).
    Halted,
}

/// How an instruction that does not complete normally stops the run.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Stop {
    Cedar(CedarError),
    Vm(VmFailure),
}

#[cfg(verus_keep_ghost)]
verus! {

/// The operand condition of `in`: a UID, then a UID or a set of UIDs. Whether
/// the elements of a set are UIDs depends on the memory (`set_elems_uid`).
pub open spec fn in_ok(c1: Cell, c2: Cell, st: Seq<u8>, rq: Seq<u8>, li: Seq<u8>, wk: Seq<u8>) -> bool {
    &&& c1.tag == TAG_UID
    &&& (c2.tag == TAG_UID || (c2.tag == TAG_SET && set_elems_uid(st, rq, li, wk, c2.pay as u32)))
}

/// The tags an instruction requires of its operand cells `cells` (the popped
/// cells, bottom first). `st`, `rq`, `li`, `wk` is the memory, which only the
/// condition of `in` on a set reads.
pub open spec fn operands_ok(op: Op, cells: Seq<Cell>, st: Seq<u8>, rq: Seq<u8>, li: Seq<u8>, wk: Seq<u8>) -> bool {
    match op {
        Op::Not | Op::JmpFalse(_) | Op::JmpTrue(_) => cells[0].tag == TAG_BOOL,
        Op::Neg => cells[0].tag == TAG_INT,
        Op::DurMs | Op::DurSecs | Op::DurMins | Op::DurHours | Op::DurDays => cells[0].tag == TAG_DUR,
        Op::DtTime | Op::DtDate => cells[0].tag == TAG_DT,
        Op::Lt | Op::Le => cmp_ok(cells[0].tag, cells[1].tag),
        Op::LtInt(_, _) | Op::LeInt(_, _) => cmp_ok(cells[0].tag, TAG_INT),
        Op::Add | Op::Sub | Op::Mul => cells[0].tag == TAG_INT && cells[1].tag == TAG_INT,
        Op::DtOffset => cells[0].tag == TAG_DT && cells[1].tag == TAG_DUR,
        Op::DtSince => cells[0].tag == TAG_DT && cells[1].tag == TAG_DT,
        Op::DecLt | Op::DecLe | Op::DecGt | Op::DecGe => cells[0].tag == TAG_DEC && cells[1].tag == TAG_DEC,
        Op::IsEmpty => cells[0].tag == TAG_SET,
        Op::IsType(_) => cells[0].tag == TAG_UID,
        Op::Like(_) => cells[0].tag == TAG_STR,
        Op::IpV4 | Op::IpV6 | Op::IpLoopback | Op::IpMulticast => cells[0].tag == TAG_IP,
        Op::IpRange(_) => forall|i: int| 0 <= i < cells.len() ==> #[trigger] cells[i].tag == TAG_IP,
        Op::In => in_ok(cells[0], cells[1], st, rq, li, wk),
        Op::Contains => cells[0].tag == TAG_SET,
        Op::ContainsAll | Op::ContainsAny => cells[0].tag == TAG_SET && cells[1].tag == TAG_SET,
        Op::HasTag | Op::GetTag => cells[0].tag == TAG_UID && cells[1].tag == TAG_STR,
        // the program structure is not executed by `exec_step`
        Op::SetRes(_) | Op::SetErr(_) | Op::TryBeg(_) | Op::TryEnd | Op::Pick(_) | Op::Halt
        | Op::SetResLit(_, _, _) => false,
        _ => true,
    }
}

/// The program-structure instructions (`run_prog`).
pub open spec fn is_prog_op(op: Op) -> bool {
    match op {
        Op::SetRes(_) | Op::SetErr(_) | Op::TryBeg(_) | Op::TryEnd | Op::Pick(_) | Op::Halt
        | Op::SetResLit(_, _, _) => true,
        _ => false,
    }
}

/// The most bytes instruction `op` appends to the working arena.
pub open spec fn op_bytes(op: Op) -> int {
    match op {
        Op::MkSet(n) => 5 + 13 * n,
        Op::MkRec(m) => 5 + 17 * m.keys.len(),
        _ => 0,
    }
}

/// `op_bytes` summed over the reachable instructions before `k`.
pub open spec fn wk_bound(ops: Seq<Op>, hs: Seq<u32>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        wk_bound(ops, hs, k - 1) + if hs[k - 1] == NO_HEIGHT { 0 } else { op_bytes(ops[k - 1]) }
    }
}

pub proof fn lemma_wk_bound_mono(ops: Seq<Op>, hs: Seq<u32>, i: int, j: int)
    requires 0 <= i <= j,
    ensures wk_bound(ops, hs, i) <= wk_bound(ops, hs, j),
    decreases j - i,
{
    if i < j {
        lemma_wk_bound_mono(ops, hs, i, j - 1);
    }
}

/// Every `mkrec_` has at most `cap` fields.
pub open spec fn rec_widths_ok(p: &Program) -> bool {
    forall|i: int| 0 <= i < p.ops.len() ==> match #[trigger] p.ops[i] {
        Op::MkRec(m) => m.keys.len() <= p.cap,
        _ => true,
    }
}

/// On a checked program whose records have at most `cap` fields, an
/// instruction appends at most `5 + 17 * cap` bytes.
pub proof fn lemma_wk_bound_cap(p: &Program, k: int)
    requires wf(p), rec_widths_ok(p), 0 <= k <= p.ops.len(),
    ensures wk_bound(p.ops@, p.heights@, k) <= k * (5 + 17 * p.cap),
    decreases k,
{
    if k > 0 {
        let q = k - 1;
        lemma_wk_bound_cap(p, q);
        assert(wf_at(p.ops@, p.heights@, p.cap as int, q));
        lemma_effect(&p.ops[q]);
        let c = 5 + 17 * p.cap;
        assert(p.heights[q] != NO_HEIGHT ==> op_bytes(p.ops[q]) <= c);
        assert(k * c == q * c + c) by (nonlinear_arith) requires q == k - 1;
    }
}

}

#[inline(always)]
pub fn cbool(b: bool) -> Cell {
    Cell {
        tag: TAG_BOOL,
        pay: if b { 1 } else { 0 },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.tag == TAG_INT))]
#[inline(always)]
pub fn cint(i: i64) -> Cell {
    Cell {
        tag: TAG_INT,
        pay: i as u64,
    }
}

/// A number cell of tag `tag` (`is_num`).
#[inline(always)]
pub fn cnum(tag: u8, i: i64) -> Cell {
    Cell { tag, pay: i as u64 }
}

/// The operand tags of `<` and `<=`: two integers, two datetimes or two
/// durations.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(spec_cmp_ok)))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns spec_cmp_ok(t1, t2)))]
#[inline(always)]
pub fn cmp_ok(t1: u8, t2: u8) -> bool {
    t1 == t2 && (t1 == TAG_INT || t1 == TAG_DT || t1 == TAG_DUR)
}

#[inline(always)]
pub fn cref(tag: u8, a: u32) -> Cell {
    Cell { tag, pay: a as u64 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == c.pay as u32))]
#[inline(always)]
pub fn addr_of(c: Cell) -> u32 {
    c.pay as u32
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == Err::<T, Stop>(Stop::Vm(VmFailure::Fault))))]
#[cold]
fn fault<T>() -> Result<T, Stop> {
    Err(Stop::Vm(VmFailure::Fault))
}

/// The cell for the value at `a`: scalars inline, others by address.
#[inline(always)]
pub fn cell_from(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, a: u32) -> Cell {
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    let t = tag_at(s, o);
    if t == TAG_BOOL {
        cbool(read_bool(s, o))
    } else if is_num(t) {
        cnum(t, read_int(s, o))
    } else {
        cref(t, a)
    }
}

/// Cedar `==` on two cells.
#[inline(always)]
pub fn cell_eq(st: &Vec<u8>, rq: &Vec<u8>, li: &Vec<u8>, wk: &Vec<u8>, c1: Cell, c2: Cell) -> bool {
    if c1.tag != c2.tag {
        false
    } else if c1.tag == TAG_BOOL {
        (c1.pay != 0) == (c2.pay != 0)
    } else if is_num(c1.tag) {
        c1.pay == c2.pay
    } else {
        ref_eq_fast(st, rq, li, wk, addr_of(c1), addr_of(c2))
    }
}

/// Cedar `==` on a cell and the value at an address.
#[inline(always)]
pub fn cell_eq_ref(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    c: Cell,
    a: u32,
) -> bool {
    if c.tag == TAG_BOOL || is_num(c.tag) {
        let s = seg(st, rq, li, wk, a);
        let o = off(a);
        if tag_at(s, o) != c.tag {
            false
        } else if c.tag == TAG_BOOL {
            read_bool(s, o) == (c.pay != 0)
        } else {
            read_int(s, o) as u64 == c.pay
        }
    } else {
        ref_eq(st, rq, li, wk, addr_of(c), a)
    }
}

/// The address the next value written to the working arena gets.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && wk.len() >= SEG_MAX
))]
#[inline(always)]
fn next_addr(wk: &Vec<u8>) -> Result<u32, Stop> {
    if wk.len() < SEG_MAX {
        Ok((SEG_WORK << SEG_SHIFT) | (wk.len() as u32))
    } else {
        Err(Stop::Vm(VmFailure::OutOfMemory))
    }
}

/// The address of the value of cell `c`: a scalar is written to the working
/// arena; other cells already hold an address.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(wk).len() <= old(wk).len() + 9,
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() >= SEG_MAX,
))]
#[inline(always)]
pub fn ensure_ref(wk: &mut Vec<u8>, c: Cell) -> Result<u32, Stop> {
    if c.tag == TAG_BOOL {
        let a = next_addr(wk)?;
        wk.push(TAG_BOOL);
        wk.push(if c.pay != 0 { 1 } else { 0 });
        Ok(a)
    } else if is_num(c.tag) {
        let a = next_addr(wk)?;
        wk.push(c.tag);
        push_u64(wk, c.pay);
        Ok(a)
    } else {
        Ok(addr_of(c))
    }
}

/// Write a set with these element addresses to the working arena.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(wk).len() <= old(wk).len() + 5 + 4 * elems.len(),
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() >= SEG_MAX,
))]
pub fn push_set(wk: &mut Vec<u8>, elems: &Vec<u32>) -> Result<u32, Stop> {
    let a = next_addr(wk)?;
    wk.push(TAG_SET);
    push_u32(wk, elems.len() as u32);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= elems.len(), wk.len() == old(wk).len() + 5 + 4 * i,
        decreases elems.len() - i
    ))]
    while i < elems.len() {
        push_u32(wk, elems[i]);
        i += 1;
    }
    Ok(a)
}

/// Write a record with these (key address, value address) fields.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(wk).len() <= old(wk).len() + 5 + 8 * fields.len(),
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() >= SEG_MAX,
))]
pub fn push_rec(wk: &mut Vec<u8>, fields: &Vec<(u32, u32)>) -> Result<u32, Stop> {
    let a = next_addr(wk)?;
    wk.push(TAG_REC);
    push_u32(wk, fields.len() as u32);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fields.len(), wk.len() == old(wk).len() + 5 + 8 * i,
        decreases fields.len() - i
    ))]
    while i < fields.len() {
        let (k, v) = fields[i];
        push_u32(wk, k);
        push_u32(wk, v);
        i += 1;
    }
    Ok(a)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r is Ok <==> c.tag == t, r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault)
))]
#[inline(always)]
fn need(c: Cell, t: u8) -> Result<(), Stop> {
    if c.tag == t { Ok(()) } else { fault() }
}

/// Cedar's `in` on a UID cell and a UID or set cell.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && !in_ok(c1, c2, st@, rq@, li@, wk@)
))]
pub fn op_in<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    c1: Cell,
    c2: Cell,
) -> Result<bool, Stop> {
    need(c1, TAG_UID)?;
    let a1 = addr_of(c1);
    let s1 = seg(st, rq, li, wk, a1);
    let (k1, n1) = uid_key(s1, off(a1));
    if c2.tag == TAG_UID {
        let a2 = addr_of(c2);
        let s2 = seg(st, rq, li, wk, a2);
        if uid_eq(s1, off(a1), s2, off(a2)) {
            return Ok(true);
        }
        match ents.entity(a1, s1, k1, n1) {
            Some(id) => {
                let (k2, n2) = uid_key(s2, off(a2));
                Ok(ents.is_ancestor(id, s2, k2, n2))
            }
            None => Ok(false),
        }
    } else if c2.tag == TAG_SET {
        let ent = ents.entity(a1, s1, k1, n1);
        let a2 = addr_of(c2);
        let s2 = seg(st, rq, li, wk, a2);
        let o2 = off(a2);
        let n = count(s2, o2);
        let mut j: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= n, o2 < SEG_MAX, c2.tag == TAG_SET, a2 == c2.pay as u32,
                s2@ == spec_seg(st@, rq@, li@, wk@, a2), o2 == spec_off(a2),
                n == spec_rd_u32(s2@, o2 + 1),
            decreases n - j
        ))]
        while j < n {
            let e = set_elem(s2, o2, j);
            let se = seg(st, rq, li, wk, e);
            let oe = off(e);
            if tag_at(se, oe) != TAG_UID {
                proof! { assert(set_elem_tag(st@, rq@, li@, wk@, a2, j) != TAG_UID); }
                return fault();
            }
            if uid_eq(s1, off(a1), se, oe) {
                return Ok(true);
            }
            if let Some(id) = ent {
                let (k2, n2) = uid_key(se, oe);
                if ents.is_ancestor(id, se, k2, n2) {
                    return Ok(true);
                }
            }
            j += 1;
        }
        Ok(false)
    } else {
        fault()
    }
}

/// `contains`: is the value of `c2` an element of the set `c1`?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && c1.tag != TAG_SET
))]
pub fn op_contains(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    c1: Cell,
    c2: Cell,
) -> Result<bool, Stop> {
    need(c1, TAG_SET)?;
    let a = addr_of(c1);
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    let n = count(s, o);
    if c2.tag == TAG_STR || c2.tag == TAG_UID {
        return Ok(contains_ref(st, rq, li, wk, addr_of(c2), s, o, n));
    }
    let mut j: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, o < SEG_MAX,
        decreases n - j
    ))]
    while j < n {
        if cell_eq_ref(st, rq, li, wk, c2, set_elem(s, o, j)) {
            return Ok(true);
        }
        j += 1;
    }
    Ok(false)
}

/// Is the value at `a2` equal to one of the first `n` elements of the set at `o` in `s`?
#[cfg_attr(verus_keep_ghost, verus_spec(requires o < SEG_MAX))]
#[inline(never)]
fn contains_ref(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    a2: u32,
    s: &Vec<u8>,
    o: usize,
    n: u32,
) -> bool {
    let mut j: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, o < SEG_MAX,
        decreases n - j
    ))]
    while j < n {
        if ref_eq_fast(st, rq, li, wk, a2, set_elem(s, o, j)) {
            return true;
        }
        j += 1;
    }
    false
}

/// `containsAll` (`all`) or `containsAny`: is every (some) element of the set
/// `c2` an element of the set `c1`?
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && !(c1.tag == TAG_SET && c2.tag == TAG_SET)
))]
pub fn op_contains_set(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    c1: Cell,
    c2: Cell,
    all: bool,
) -> Result<bool, Stop> {
    need(c1, TAG_SET)?;
    need(c2, TAG_SET)?;
    let a1 = addr_of(c1);
    let a2 = addr_of(c2);
    let s2 = seg(st, rq, li, wk, a2);
    let o2 = off(a2);
    let n = count(s2, o2);
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, o2 < SEG_MAX,
        decreases n - i
    ))]
    while i < n {
        let m = set_mem(st, rq, li, wk, set_elem(s2, o2, i), a1);
        if all && !m {
            return Ok(false);
        }
        if !all && m {
            return Ok(true);
        }
        i += 1;
    }
    Ok(all)
}

/// `hasTag` (`get` false) or `getTag` (`get` true).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(Stop::Vm(f)) ==> f == VmFailure::Fault && !(c1.tag == TAG_UID && c2.tag == TAG_STR)
))]
pub fn op_tag<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    c1: Cell,
    c2: Cell,
    get: bool,
) -> Result<Cell, Stop> {
    need(c1, TAG_UID)?;
    need(c2, TAG_STR)?;
    let a1 = addr_of(c1);
    let s1 = seg(st, rq, li, wk, a1);
    let (k1, n1) = uid_key(s1, off(a1));
    let a2 = addr_of(c2);
    let s2 = seg(st, rq, li, wk, a2);
    let (ko, kl) = str_view(s2, off(a2));
    match ents.entity(a1, s1, k1, n1) {
        None => {
            if get {
                Err(Stop::Cedar(CedarError::EntityDoesNotExist))
            } else {
                Ok(cbool(false))
            }
        }
        Some(id) => match rec_find(st, rq, li, wk, ents.tags(id), s2, ko, kl) {
            None => {
                if get {
                    Err(Stop::Cedar(CedarError::TagDoesNotExist))
                } else {
                    Ok(cbool(false))
                }
            }
            Some(v) => {
                if get {
                    Ok(cell_from(st, rq, li, wk, v))
                } else {
                    Ok(cbool(true))
                }
            }
        },
    }
}

/// The record a `getatr`/`hasatr` reads from a record or UID cell:
/// `Ok(Some(r))`, `Ok(None)` for an entity not in the store, or a type error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures !(r matches Err(Stop::Vm(_)))
))]
#[inline(always)]
fn attr_record<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    t: u8,
    a: u32,
) -> Result<Option<u32>, Stop> {
    if t == TAG_REC {
        Ok(Some(a))
    } else if t == TAG_UID {
        let s = seg(st, rq, li, wk, a);
        let (k, n) = uid_key(s, off(a));
        match ents.entity(a, s, k, n) {
            Some(id) => Ok(Some(ents.attrs(id))),
            None => Ok(None),
        }
    } else {
        Err(Stop::Cedar(CedarError::TypeError))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures !(r matches Err(Stop::Vm(_)))
))]
#[inline(always)]
pub fn op_get_attr<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    c: Cell,
    attr: &Vec<u8>,
    g: u32,
) -> Result<Cell, Stop> {
    match attr_record(st, rq, li, wk, ents, c.tag, addr_of(c))? {
        None => Err(Stop::Cedar(CedarError::EntityDoesNotExist)),
        Some(r) => match rec_find_at(st, rq, li, wk, r, attr, 0, attr.len(), g) {
            Some(v) => Ok(cell_from(st, rq, li, wk, v)),
            None => Err(Stop::Cedar(CedarError::AttrDoesNotExist)),
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures !(r matches Err(Stop::Vm(_)))
))]
pub fn op_has_attr<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    c: Cell,
    attr: &Vec<u8>,
) -> Result<bool, Stop> {
    match attr_record(st, rq, li, wk, ents, c.tag, addr_of(c))? {
        None => Ok(false),
        Some(r) => Ok(rec_find(st, rq, li, wk, r, attr, 0, attr.len()).is_some()),
    }
}

/// `hasatc a as`: `has a`, then `has` each of `as` on the attribute value.
/// A value that is neither a record nor an entity ends the chain with `false`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures !(r matches Err(Stop::Vm(_)))
))]
#[inline(never)]
fn op_has_attrs<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    c: Cell,
    chain: &Vec<Vec<u8>>,
) -> Result<bool, Stop> {
    let mut t = c.tag;
    let mut a = addr_of(c);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= chain.len(),
        decreases chain.len() - i
    ))]
    while i < chain.len() {
        let r = match attr_record(st, rq, li, wk, ents, t, a) {
            Ok(r) => r,
            Err(Stop::Cedar(_)) => return Ok(false),
            Err(e) => return Err(e),
        };
        let r = match r {
            Some(r) => r,
            None => return Ok(false),
        };
        let attr = &chain[i];
        match rec_find(st, rq, li, wk, r, attr, 0, attr.len()) {
            Some(v) => {
                t = tag_at(seg(st, rq, li, wk, v), off(v));
                a = v;
            }
            None => return Ok(false),
        }
        i += 1;
    }
    Ok(true)
}

/// Push the addresses of the values of `stack[base..sp]` to `refs`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= sp, sp <= stack.len(),
    ensures
        final(wk).len() <= old(wk).len() + 9 * (sp - base),
        final(refs).len() <= old(refs).len() + (sp - base),
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() + 9 * (sp - base) > SEG_MAX,
))]
fn collect_refs(
    wk: &mut Vec<u8>,
    stack: &Vec<Cell>,
    base: usize,
    sp: usize,
    refs: &mut Vec<u32>,
) -> Result<(), Stop> {
    let mut i = base;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base <= i, i <= sp, sp <= stack.len(),
            wk.len() <= old(wk).len() + 9 * (i - base),
            refs.len() == old(refs).len() + (i - base),
        decreases sp - i
    ))]
    while i < sp {
        let a = ensure_ref(wk, stack[i])?;
        refs.push(a);
        i += 1;
    }
    Ok(())
}

/// `mkset_`: the set of the values of `stack[base..sp]`, without duplicates.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= sp, sp <= stack.len(),
    ensures
        final(wk).len() <= old(wk).len() + 5 + 13 * (sp - base),
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() + 5 + 13 * (sp - base) > SEG_MAX,
))]
#[inline(never)]
pub fn op_mkset(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &Vec<Cell>,
    base: usize,
    sp: usize,
    refs: &mut Vec<u32>,
) -> Result<Cell, Stop> {
    refs.clear();
    collect_refs(wk, stack, base, sp, refs)?;
    dedup(st, rq, li, wk, refs);
    let a = push_set(wk, refs)?;
    Ok(cref(TAG_SET, a))
}

/// Push the fields of `m` to `fields`, with values from `stack[base..sp]`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= sp, sp <= stack.len(), mkrec_wf(*m), m.n == sp - base,
    ensures
        final(wk).len() <= old(wk).len() + 9 * m.keys.len(),
        final(fields).len() <= old(fields).len() + m.keys.len(),
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() + 9 * m.keys.len() > SEG_MAX,
))]
fn collect_fields(
    wk: &mut Vec<u8>,
    stack: &Vec<Cell>,
    base: usize,
    sp: usize,
    m: &MkRec,
    fields: &mut Vec<(u32, u32)>,
) -> Result<(), Stop> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= m.keys.len(), mkrec_wf(*m), m.n == sp - base, base <= sp, sp <= stack.len(),
            wk.len() <= old(wk).len() + 9 * i,
            fields.len() == old(fields).len() + i,
        decreases m.keys.len() - i
    ))]
    while i < m.keys.len() {
        let j = m.idx[i] as usize;
        if j >= sp - base {
            proof! { assert(false); }
            return fault();
        }
        let v = ensure_ref(wk, stack[base + j])?;
        fields.push((m.keys[i], v));
        i += 1;
    }
    Ok(())
}

/// `mkrec_`: the record with key `m.keys[i]` and the value of
/// `stack[base + m.idx[i]]` for each `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= sp, sp <= stack.len(), mkrec_wf(*m), m.n == sp - base,
    ensures
        final(wk).len() <= old(wk).len() + 5 + 17 * m.keys.len(),
        r matches Err(e) ==> e == Stop::Vm(VmFailure::OutOfMemory) && old(wk).len() + 5 + 17 * m.keys.len() > SEG_MAX,
))]
#[inline(never)]
pub fn op_mkrec(
    wk: &mut Vec<u8>,
    stack: &Vec<Cell>,
    base: usize,
    sp: usize,
    m: &MkRec,
    fields: &mut Vec<(u32, u32)>,
) -> Result<Cell, Stop> {
    if m.keys.len() != m.idx.len() {
        proof! { assert(false); }
        return fault();
    }
    fields.clear();
    collect_fields(wk, stack, base, sp, m, fields)?;
    let a = push_rec(wk, fields)?;
    Ok(cref(TAG_REC, a))
}

/// Every cell of `stack[base..sp]` is an IP value.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= sp, sp <= stack.len(),
    ensures r == forall|k: int| base <= k < sp ==> #[trigger] stack[k].tag == TAG_IP,
))]
fn all_ip(stack: &Vec<Cell>, base: usize, sp: usize) -> bool {
    let mut i = base;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base <= i, i <= sp, sp <= stack.len(),
            forall|k: int| base <= k < i ==> #[trigger] stack[k].tag == TAG_IP,
        decreases sp - i
    ))]
    while i < sp {
        if stack[i].tag != TAG_IP {
            return false;
        }
        i += 1;
    }
    true
}

/// Is `target` in the range of one of the IP values of `stack[from..sp]`?
#[cfg_attr(verus_keep_ghost, verus_spec(requires from <= sp, sp <= stack.len()))]
fn any_in_range(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    stack: &Vec<Cell>,
    from: usize,
    sp: usize,
    target: (bool, u8, u64, u64),
) -> bool {
    let mut j = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= j, j <= sp, sp <= stack.len(),
        decreases sp - j
    ))]
    while j < sp {
        let a = addr_of(stack[j]);
        if ip_in_range(target, ip_fields(seg(st, rq, li, wk, a), off(a))) {
            return true;
        }
        j += 1;
    }
    false
}

/// `isInRange` with `stack[base]` the target and `stack[base+1..sp]` the
/// ranges.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base < sp, sp <= stack.len(),
    ensures
        r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault)
            && !(forall|k: int| base <= k < sp ==> #[trigger] stack[k].tag == TAG_IP),
))]
#[inline(never)]
pub fn op_ip_range(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    stack: &Vec<Cell>,
    base: usize,
    sp: usize,
) -> Result<bool, Stop> {
    if sp <= base || !all_ip(stack, base, sp) {
        // `sp <= base` is unreachable (`requires base < sp`): only the tag
        // check can fault.
        proof! { assert(sp > base); }
        return fault();
    }
    let at = addr_of(stack[base]);
    let target = ip_fields(seg(st, rq, li, wk, at), off(at));
    Ok(any_in_range(st, rq, li, wk, stack, base + 1, sp, target))
}

#[inline(always)]
pub fn int_of(c: Cell) -> i64 {
    c.pay as i64
}

/// `i + j` with tag `t`, or `e` on overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Err(e) ==> e is Cedar))]
#[inline(always)]
pub fn add_or(i: i64, j: i64, t: u8, e: CedarError) -> Result<Cell, Stop> {
    match i.checked_add(j) {
        Some(r) => Ok(cnum(t, r)),
        None => Err(Stop::Cedar(e)),
    }
}

/// `i - j` with tag `t`, or `e` on overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Err(e) ==> e is Cedar))]
#[inline(always)]
pub fn sub_or(i: i64, j: i64, t: u8, e: CedarError) -> Result<Cell, Stop> {
    match i.checked_sub(j) {
        Some(r) => Ok(cnum(t, r)),
        None => Err(Stop::Cedar(e)),
    }
}

/// `i * j`, or an overflow error.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Err(e) ==> e is Cedar))]
#[inline(always)]
pub fn mul_or(i: i64, j: i64) -> Result<Cell, Stop> {
    match i.checked_mul(j) {
        Some(r) => Ok(cint(r)),
        None => Err(Stop::Cedar(CedarError::ArithBoundsError)),
    }
}

/// `-v`, or an overflow error.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Err(e) ==> e is Cedar))]
#[inline(always)]
pub fn neg_or(v: i64) -> Result<Cell, Stop> {
    if v == i64::MIN {
        Err(Stop::Cedar(CedarError::ArithBoundsError))
    } else {
        Ok(cint(-v))
    }
}

/// `toDate`, or an extension error.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Err(e) ==> e is Cedar))]
#[inline(always)]
pub fn date_or(v: i64) -> Result<Cell, Stop> {
    match date_floor(v) {
        Some(r) => Ok(cnum(TAG_DT, r)),
        None => Err(Stop::Cedar(CedarError::ExtensionError)),
    }
}

/// The two operands of a number instruction, of tags `t1` and `t2`, or a
/// fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && !(c1.tag == t1 && c2.tag == t2)
))]
#[inline(always)]
pub fn nums(c1: Cell, c2: Cell, t1: u8, t2: u8) -> Result<(i64, i64), Stop> {
    if c1.tag == t1 && c2.tag == t2 {
        Ok((int_of(c1), int_of(c2)))
    } else {
        fault()
    }
}

/// The two operands of an integer instruction, or a fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && !(c1.tag == TAG_INT && c2.tag == TAG_INT)
))]
#[inline(always)]
pub fn ints(c1: Cell, c2: Cell) -> Result<(i64, i64), Stop> {
    nums(c1, c2, TAG_INT, TAG_INT)
}

/// The two operands of `<` or `<=`, or a fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && !spec_cmp_ok(c1.tag, c2.tag)
))]
#[inline(always)]
pub fn cmps(c1: Cell, c2: Cell) -> Result<(i64, i64), Stop> {
    if cmp_ok(c1.tag, c2.tag) {
        Ok((int_of(c1), int_of(c2)))
    } else {
        fault()
    }
}

/// The operand of a one-operand number instruction, of tag `t`, or a fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && c.tag != t
))]
#[inline(always)]
pub fn num1(c: Cell, t: u8) -> Result<i64, Stop> {
    if c.tag == t { Ok(int_of(c)) } else { fault() }
}

/// The operand of a one-operand integer instruction, or a fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && c.tag != TAG_INT
))]
#[inline(always)]
pub fn int1(c: Cell) -> Result<i64, Stop> {
    num1(c, TAG_INT)
}

/// The operand of `isEmpty`, `is`, `like` or an IP test: its segment and
/// offset, or a fault if its tag is not `t`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Ok((_, o)) ==> o < SEG_MAX,
        r matches Err(e) ==> e == Stop::Vm(VmFailure::Fault) && c.tag != t,
))]
#[inline(always)]
pub fn val_of<'a>(
    st: &'a Vec<u8>,
    rq: &'a Vec<u8>,
    li: &'a Vec<u8>,
    wk: &'a Vec<u8>,
    c: Cell,
    t: u8,
) -> Result<(&'a Vec<u8>, usize), Stop> {
    if c.tag == t {
        let a = addr_of(c);
        Ok((seg(st, rq, li, wk, a), off(a)))
    } else {
        fault()
    }
}

/// What the loop does after one instruction.
pub enum Next {
    /// Continue at `pc` with stack height `sp`.
    Go(usize, usize),
    /// Stop with this result.
    Done(Result<Outcome, VmFailure>),
    /// A program-structure instruction, which `exec_step` does not execute
    /// (`run_prog` does; `run_loop` faults).
    Prog,
}

/// Push `c` (an instruction with no operand).
#[cfg_attr(verus_keep_ghost, verus_spec(nx =>
    requires sp < old(stack).len(), pc < usize::MAX,
    ensures
        final(stack).len() == old(stack).len(),
        nx matches Next::Go(pc2, sp2) && pc2 == pc + 1 && sp2 == sp + 1,
))]
#[inline(always)]
fn push(stack: &mut Vec<Cell>, sp: usize, pc: usize, c: Cell) -> Next {
    stack[sp] = c;
    Next::Go(pc + 1, sp + 1)
}

/// The result of an instruction whose operands start at `base`: write it to
/// `stack[base]`, or stop.
#[cfg_attr(verus_keep_ghost, verus_spec(nx =>
    requires base < old(stack).len(), pc < usize::MAX,
    ensures
        final(stack).len() == old(stack).len(),
        match r {
            Ok(_) => nx matches Next::Go(pc2, sp2) && pc2 == pc + 1 && sp2 == base + 1,
            Err(Stop::Cedar(e)) => nx == Next::Done(Ok(Outcome::Error(e))),
            Err(Stop::Vm(f)) => nx == Next::Done(Err(f)),
        },
))]
#[inline(always)]
fn put_at(stack: &mut Vec<Cell>, base: usize, pc: usize, r: Result<Cell, Stop>) -> Next {
    match r {
        Ok(c) => {
            stack[base] = c;
            Next::Go(pc + 1, base + 1)
        }
        Err(Stop::Cedar(e)) => Next::Done(Ok(Outcome::Error(e))),
        Err(Stop::Vm(f)) => Next::Done(Err(f)),
    }
}

/// `put_at` for a one-operand instruction.
#[cfg_attr(verus_keep_ghost, verus_spec(nx =>
    requires 1 <= sp <= old(stack).len(), pc < usize::MAX,
    ensures
        final(stack).len() == old(stack).len(),
        match r {
            Ok(_) => nx matches Next::Go(pc2, sp2) && pc2 == pc + 1 && sp2 == sp - 1 + 1,
            Err(Stop::Cedar(e)) => nx == Next::Done(Ok(Outcome::Error(e))),
            Err(Stop::Vm(f)) => nx == Next::Done(Err(f)),
        },
))]
#[inline(always)]
fn put1(stack: &mut Vec<Cell>, sp: usize, pc: usize, r: Result<Cell, Stop>) -> Next {
    put_at(stack, sp - 1, pc, r)
}

/// `put_at` for a two-operand instruction.
#[cfg_attr(verus_keep_ghost, verus_spec(nx =>
    requires 2 <= sp <= old(stack).len(), pc < usize::MAX,
    ensures
        final(stack).len() == old(stack).len(),
        match r {
            Ok(_) => nx matches Next::Go(pc2, sp2) && pc2 == pc + 1 && sp2 == sp - 2 + 1,
            Err(Stop::Cedar(e)) => nx == Next::Done(Ok(Outcome::Error(e))),
            Err(Stop::Vm(f)) => nx == Next::Done(Err(f)),
        },
))]
#[inline(always)]
fn put2(stack: &mut Vec<Cell>, sp: usize, pc: usize, r: Result<Cell, Stop>) -> Next {
    put_at(stack, sp - 2, pc, r)
}

/// The result of a superinstruction whose operands start at `base`: write it to
/// `stack[base]` and continue at `t`, or stop.
#[cfg_attr(verus_keep_ghost, verus_spec(nx =>
    requires base < old(stack).len(),
    ensures
        final(stack).len() == old(stack).len(),
        match r {
            Ok(_) => nx matches Next::Go(pc2, sp2) && pc2 == t && sp2 == base + 1,
            Err(Stop::Cedar(e)) => nx == Next::Done(Ok(Outcome::Error(e))),
            Err(Stop::Vm(f)) => nx == Next::Done(Err(f)),
        },
))]
#[inline(always)]
fn put_to(stack: &mut Vec<Cell>, base: usize, t: u32, r: Result<Cell, Stop>) -> Next {
    match r {
        Ok(c) => {
            stack[base] = c;
            Next::Go(t as usize, base + 1)
        }
        Err(Stop::Cedar(e)) => Next::Done(Ok(Outcome::Error(e))),
        Err(Stop::Vm(f)) => Next::Done(Err(f)),
    }
}

/// The cell of the request variable `v`.
#[inline(always)]
pub fn var_cell(vars: &Vars, v: Var) -> Cell {
    match v {
        Var::Principal => cref(TAG_UID, vars.principal),
        Var::Action => cref(TAG_UID, vars.action),
        Var::Resource => cref(TAG_UID, vars.resource),
        Var::Context => cref(TAG_REC, vars.context),
    }
}

/// A boolean result as a cell.
#[cfg_attr(verus_keep_ghost, verus_spec(rr =>
    ensures
        match r {
            Ok(_) => rr is Ok,
            Err(e) => rr == Err::<Cell, Stop>(e),
        }
))]
#[inline(always)]
pub fn bool_res(r: Result<bool, Stop>) -> Result<Cell, Stop> {
    match r {
        Ok(b) => Ok(cbool(b)),
        Err(e) => Err(e),
    }
}

/// The target of `jmpact tbl d` for the UID at `a` (the request's action), `d`
/// if no entry's UID is equal. The decoder checked that the keys of the
/// table's UIDs are strictly increasing in the order of the index
/// (`index::key_cmp`: fingerprint, length, words; `decode::act_sorted`), so
/// the high halves of their fingerprints (`index::uid_fp`, stored in the
/// entries) do not decrease. The bisection compares the request's half with
/// the stored one, and reads the entry's key (`key_cmp`) only when they are
/// equal. Out of line: in the loop it slowed every other instruction
/// (BYTECODE_DESIGN.md §6.7).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == d || exists|i: int| 0 <= i < tbl.len() && r == #[trigger] tbl[i].1
))]
#[inline(never)]
#[cold]
pub fn jmp_act(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    a: u32,
    tbl: &Vec<(u32, u32, u32)>,
    d: u32,
) -> u32 {
    let sa = seg(st, rq, li, wk, a);
    let o = off(a);
    let (ka, na) = uid_key(sa, o);
    let fa = crate::index::uid_fp(sa, o);
    let mut lo: usize = 0;
    let mut hi: usize = tbl.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= hi, hi <= tbl.len(),
        decreases hi - lo
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let (r, t, f) = tbl[mid];
        if f < fa {
            lo = mid + 1;
        } else if f > fa {
            hi = mid;
        } else {
            let (kr, nr) = uid_key(li, off(r));
            let c = crate::index::key_cmp(li, kr, nr, sa, ka, na);
            if c == 1 {
                return t;
            } else if c == 0 {
                lo = mid + 1;
            } else if c == 2 {
                hi = mid;
            } else {
                return d;
            }
        }
    }
    d
}

/// The target of `jmpuid v tbl d`: `jmp_act` on the UID of the request
/// variable `v`. Out of line, like `jmp_act`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == d || exists|i: int| 0 <= i < tbl.len() && r == #[trigger] tbl[i].1
))]
#[inline(never)]
#[cold]
pub fn jmp_uid(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    vars: &Vars,
    v: Var,
    tbl: &Vec<(u32, u32, u32)>,
    d: u32,
) -> u32 {
    let a = match v {
        Var::Principal => vars.principal,
        Var::Action => vars.action,
        Var::Resource => vars.resource,
        Var::Context => return d,
    };
    jmp_act(st, rq, li, wk, a, tbl, d)
}

/// One iteration of the loop: run `p.ops[pc]` with stack height `sp`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        wf(p), old(stack).len() >= p.cap, pc < p.ops.len(),
        p.heights[pc as int] != NO_HEIGHT, sp == p.heights[pc as int],
    ensures
        final(stack).len() == old(stack).len(),
        r matches Next::Go(pc2, sp2) ==>
            pc < pc2 < p.ops.len() && p.heights[pc2 as int] != NO_HEIGHT && sp2 == p.heights[pc2 as int],
        // A fault means an operand has the wrong tag.
        r matches Next::Done(Err(VmFailure::Fault)) ==>
            !operands_ok(p.ops[pc as int], old(stack)@.subrange(sp - spec_effect(&p.ops[pc as int]).0, sp as int),
                st@, rq@, p.lits@, old(wk)@),
        // The growth of the working arena; out of memory only if it could
        // pass `SEG_MAX`.
        final(wk).len() <= old(wk).len() + op_bytes(p.ops[pc as int]),
        r matches Next::Done(Err(VmFailure::OutOfMemory)) ==> old(wk).len() + op_bytes(p.ops[pc as int]) > SEG_MAX,
        r is Prog ==> is_prog_op(p.ops[pc as int]),
))]
#[inline(always)]
pub fn exec_step<E: Entities>(
    p: &Program,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
    pc: usize,
    sp: usize,
) -> Next {
    let op = &p.ops[pc];
    proof! { assert(wf_at(p.ops@, p.heights@, p.cap as int, pc as int)); }
    proof! { lemma_effect(op); }
    let li = &p.lits;
    // One- and two-operand instructions write their result over their first
    // operand: `put1` at `sp - 1`, `put2` at `sp - 2`.
    match op {
        Op::PushBool(b) => push(stack, sp, pc, cbool(*b)),
        Op::PushInt(i) => push(stack, sp, pc, cint(*i)),
        Op::PushNum(t, i) => push(stack, sp, pc, cnum(*t, *i)),
        Op::PushRef(t, a) => push(stack, sp, pc, cref(*t, *a)),
        Op::LoadVar(v) => push(
            stack,
            sp,
            pc,
            match v {
                Var::Principal => cref(TAG_UID, vars.principal),
                Var::Action => cref(TAG_UID, vars.action),
                Var::Resource => cref(TAG_UID, vars.resource),
                Var::Context => cref(TAG_REC, vars.context),
            },
        ),
        Op::Jmp(t) => Next::Go(*t as usize, sp),
        Op::JmpAct(tbl, d) => Next::Go(jmp_act(st, rq, li, wk, vars.action, tbl, *d) as usize, sp),
        Op::JmpUid(v, tbl, d) => Next::Go(jmp_uid(st, rq, li, wk, vars, *v, tbl, *d) as usize, sp),
        Op::JmpFalse(t) => {
            let c = stack[sp - 1];
            if c.tag != TAG_BOOL {
                Next::Done(Err(VmFailure::Fault))
            } else if c.pay == 0 {
                Next::Go(*t as usize, sp - 1)
            } else {
                Next::Go(pc + 1, sp - 1)
            }
        }
        Op::JmpTrue(t) => {
            let c = stack[sp - 1];
            if c.tag != TAG_BOOL {
                Next::Done(Err(VmFailure::Fault))
            } else if c.pay == 1 {
                Next::Go(*t as usize, sp - 1)
            } else {
                Next::Go(pc + 1, sp - 1)
            }
        }
        Op::Ret => Next::Done(Ok(Outcome::Value(stack[sp - 1]))),
        Op::Raise(e) => Next::Done(Ok(Outcome::Error(*e))),
        Op::Dup(k) => {
            let c = stack[sp - 1 - *k as usize];
            push(stack, sp, pc, c)
        }
        Op::Nip => {
            stack[sp - 2] = stack[sp - 1];
            Next::Go(pc + 1, sp - 1)
        }
        Op::SetRes(_)
        | Op::SetErr(_)
        | Op::TryBeg(_)
        | Op::TryEnd
        | Op::Pick(_)
        | Op::Halt
        | Op::SetResLit(_, _, _) => Next::Prog,
        Op::Not => {
            let c = stack[sp - 1];
            let r = if c.tag == TAG_BOOL {
                Ok(cbool(c.pay == 0))
            } else {
                fault()
            };
            put1(stack, sp, pc, r)
        }
        Op::Neg => put1(
            stack,
            sp,
            pc,
            match int1(stack[sp - 1]) {
                Ok(v) => neg_or(v),
                Err(e) => Err(e),
            },
        ),
        Op::DurMs => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DUR) {
                Ok(v) => Ok(cint(v)),
                Err(e) => Err(e),
            },
        ),
        Op::DurSecs => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DUR) {
                Ok(v) => Ok(cint(v / 1000)),
                Err(e) => Err(e),
            },
        ),
        Op::DurMins => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DUR) {
                Ok(v) => Ok(cint(v / 60_000)),
                Err(e) => Err(e),
            },
        ),
        Op::DurHours => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DUR) {
                Ok(v) => Ok(cint(v / 3_600_000)),
                Err(e) => Err(e),
            },
        ),
        Op::DurDays => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DUR) {
                Ok(v) => Ok(cint(v / MS_PER_DAY)),
                Err(e) => Err(e),
            },
        ),
        Op::DtTime => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DT) {
                Ok(v) => Ok(cnum(TAG_DUR, time_of_day(v))),
                Err(e) => Err(e),
            },
        ),
        Op::DtDate => put1(
            stack,
            sp,
            pc,
            match num1(stack[sp - 1], TAG_DT) {
                Ok(v) => date_or(v),
                Err(e) => Err(e),
            },
        ),
        Op::IsEmpty => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_SET) {
                Ok((s, o)) => Ok(cbool(count(s, o) == 0)),
                Err(e) => Err(e),
            },
        ),
        Op::IsType(ety) => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_UID) {
                Ok((s, o)) => {
                    let (q, n) = uid_ty(s, o);
                    Ok(cbool(n == ety.len() && bytes_eq(s, q, ety, 0, n)))
                }
                Err(e) => Err(e),
            },
        ),
        Op::Like(pat) => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_STR) {
                Ok((s, o)) => {
                    let (q, n) = str_view(s, o);
                    Ok(cbool(wildcard(s, q, n, pat)))
                }
                Err(e) => Err(e),
            },
        ),
        Op::IpV4 => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_IP) {
                Ok((s, o)) => Ok(cbool(!ip_fields(s, o).0)),
                Err(e) => Err(e),
            },
        ),
        Op::IpV6 => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_IP) {
                Ok((s, o)) => Ok(cbool(ip_fields(s, o).0)),
                Err(e) => Err(e),
            },
        ),
        Op::IpLoopback => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_IP) {
                Ok((s, o)) => Ok(cbool(ip_is_loopback(ip_fields(s, o)))),
                Err(e) => Err(e),
            },
        ),
        Op::IpMulticast => put1(
            stack,
            sp,
            pc,
            match val_of(st, rq, li, wk, stack[sp - 1], TAG_IP) {
                Ok((s, o)) => Ok(cbool(ip_is_multicast(ip_fields(s, o)))),
                Err(e) => Err(e),
            },
        ),
        Op::GetAttr(a, g) => {
            let r = op_get_attr(st, rq, li, wk, ents, stack[sp - 1], a, *g);
            put1(stack, sp, pc, r)
        }
        Op::HasAttr(a) => {
            let r = op_has_attr(st, rq, li, wk, ents, stack[sp - 1], a);
            put1(stack, sp, pc, bool_res(r))
        }
        Op::HasAttrs(chain) => {
            let r = op_has_attrs(st, rq, li, wk, ents, stack[sp - 1], chain);
            put1(stack, sp, pc, bool_res(r))
        }
        Op::Eq => {
            let b = cell_eq(st, rq, li, wk, stack[sp - 2], stack[sp - 1]);
            put2(stack, sp, pc, Ok(cbool(b)))
        }
        Op::Lt => put2(
            stack,
            sp,
            pc,
            match cmps(stack[sp - 2], stack[sp - 1]) {
                Ok((i, j)) => Ok(cbool(i < j)),
                Err(e) => Err(e),
            },
        ),
        Op::Le => put2(
            stack,
            sp,
            pc,
            match cmps(stack[sp - 2], stack[sp - 1]) {
                Ok((i, j)) => Ok(cbool(i <= j)),
                Err(e) => Err(e),
            },
        ),
        Op::DecLt => put2(
            stack,
            sp,
            pc,
            match nums(stack[sp - 2], stack[sp - 1], TAG_DEC, TAG_DEC) {
                Ok((i, j)) => Ok(cbool(i < j)),
                Err(e) => Err(e),
            },
        ),
        Op::DecLe => put2(
            stack,
            sp,
            pc,
            match nums(stack[sp - 2], stack[sp - 1], TAG_DEC, TAG_DEC) {
                Ok((i, j)) => Ok(cbool(i <= j)),
                Err(e) => Err(e),
            },
        ),
        Op::DecGt => put2(
            stack,
            sp,
            pc,
            match nums(stack[sp - 2], stack[sp - 1], TAG_DEC, TAG_DEC) {
                Ok((i, j)) => Ok(cbool(i > j)),
                Err(e) => Err(e),
            },
        ),
        Op::DecGe => put2(
            stack,
            sp,
            pc,
            match nums(stack[sp - 2], stack[sp - 1], TAG_DEC, TAG_DEC) {
                Ok((i, j)) => Ok(cbool(i >= j)),
                Err(e) => Err(e),
            },
        ),
        Op::Add => put2(
            stack,
            sp,
            pc,
            match ints(stack[sp - 2], stack[sp - 1]) {
                Ok((i, j)) => add_or(i, j, TAG_INT, CedarError::ArithBoundsError),
                Err(e) => Err(e),
            },
        ),
        Op::Sub => put2(
            stack,
            sp,
            pc,
            match ints(stack[sp - 2], stack[sp - 1]) {
                Ok((i, j)) => sub_or(i, j, TAG_INT, CedarError::ArithBoundsError),
                Err(e) => Err(e),
            },
        ),
        Op::Mul => put2(
            stack,
            sp,
            pc,
            match ints(stack[sp - 2], stack[sp - 1]) {
                Ok((i, j)) => mul_or(i, j),
                Err(e) => Err(e),
            },
        ),
        Op::DtOffset => put2(
            stack,
            sp,
            pc,
            match nums(stack[sp - 2], stack[sp - 1], TAG_DT, TAG_DUR) {
                Ok((i, j)) => add_or(i, j, TAG_DT, CedarError::ExtensionError),
                Err(e) => Err(e),
            },
        ),
        Op::DtSince => put2(
            stack,
            sp,
            pc,
            match nums(stack[sp - 2], stack[sp - 1], TAG_DT, TAG_DT) {
                Ok((i, j)) => sub_or(i, j, TAG_DUR, CedarError::ExtensionError),
                Err(e) => Err(e),
            },
        ),
        Op::In => {
            let r = op_in(st, rq, li, wk, ents, stack[sp - 2], stack[sp - 1]);
            put2(stack, sp, pc, bool_res(r))
        }
        Op::Contains => {
            let r = op_contains(st, rq, li, wk, stack[sp - 2], stack[sp - 1]);
            put2(stack, sp, pc, bool_res(r))
        }
        Op::ContainsAll => {
            let r = op_contains_set(st, rq, li, wk, stack[sp - 2], stack[sp - 1], true);
            put2(stack, sp, pc, bool_res(r))
        }
        Op::ContainsAny => {
            let r = op_contains_set(st, rq, li, wk, stack[sp - 2], stack[sp - 1], false);
            put2(stack, sp, pc, bool_res(r))
        }
        Op::HasTag => {
            let r = op_tag(st, rq, li, wk, ents, stack[sp - 2], stack[sp - 1], false);
            put2(stack, sp, pc, r)
        }
        Op::GetTag => {
            let r = op_tag(st, rq, li, wk, ents, stack[sp - 2], stack[sp - 1], true);
            put2(stack, sp, pc, r)
        }
        Op::MkSet(n) => {
            let base = sp - *n as usize;
            let r = op_mkset(st, rq, li, wk, stack, base, sp, refs);
            put_at(stack, base, pc, r)
        }
        Op::MkRec(m) => {
            let base = sp - m.n as usize;
            let r = op_mkrec(wk, stack, base, sp, m, fields);
            put_at(stack, base, pc, r)
        }
        // The superinstructions (`prog::fuse`, `prog::fuse_var_eq`): the instructions in one
        // step, with the operand of the first one in place of the cell it would push.
        Op::VarAttr(v, a, g, t) => {
            let r = op_get_attr(st, rq, li, wk, ents, var_cell(vars, *v), a, *g);
            put_to(stack, sp, *t, r)
        }
        Op::EqLit(tag, a, t) => {
            let b = cell_eq(st, rq, li, wk, stack[sp - 1], cref(*tag, *a));
            put_to(stack, sp - 1, *t, Ok(cbool(b)))
        }
        Op::VarEqLit(v, tag, a, t) => {
            let b = cell_eq(st, rq, li, wk, var_cell(vars, *v), cref(*tag, *a));
            put_to(stack, sp, *t, Ok(cbool(b)))
        }
        Op::LtInt(k, t) => put_to(
            stack,
            sp - 1,
            *t,
            match cmps(stack[sp - 1], cint(*k)) {
                Ok((i, j)) => Ok(cbool(i < j)),
                Err(e) => Err(e),
            },
        ),
        Op::LeInt(k, t) => put_to(
            stack,
            sp - 1,
            *t,
            match cmps(stack[sp - 1], cint(*k)) {
                Ok((i, j)) => Ok(cbool(i <= j)),
                Err(e) => Err(e),
            },
        ),
        Op::IpRange(n) => {
            let base = sp - *n as usize;
            let r = op_ip_range(st, rq, li, wk, stack, base, sp);
            proof! {
                let cells = stack@.subrange(base as int, sp as int);
                if forall|i: int| 0 <= i < cells.len() ==> #[trigger] cells[i].tag == TAG_IP {
                    assert forall|k: int| base <= k < sp implies #[trigger] stack[k].tag == TAG_IP by {
                        assert(cells[k - base].tag == TAG_IP);
                    }
                }
            }
            put_at(stack, base, pc, bool_res(r))
        }
    }
}

/// The loop: `exec_step` from `pc`, `sp` until the run stops.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        wf(p), old(stack).len() >= p.cap, pc < p.ops.len(),
        p.heights[pc as int] != NO_HEIGHT, sp == p.heights[pc as int],
        old(wk).len() <= wk_bound(p.ops@, p.heights@, pc as int),
    ensures
        final(wk).len() <= wk_bound(p.ops@, p.heights@, p.ops.len() as int),
        r matches Err(VmFailure::OutOfMemory) ==> wk_bound(p.ops@, p.heights@, p.ops.len() as int) > SEG_MAX,
))]
pub fn run_loop<E: Entities>(
    p: &Program,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
    pc: usize,
    sp: usize,
) -> Result<Outcome, VmFailure> {
    let mut pc = pc;
    let mut sp = sp;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            wf(p), stack.len() >= p.cap,
            pc < p.ops.len(), p.heights[pc as int] != NO_HEIGHT, sp == p.heights[pc as int],
            wk.len() <= wk_bound(p.ops@, p.heights@, pc as int),
        decreases p.ops.len() - pc
    ))]
    loop {
        proof_decl! { let ghost pc0 = pc as int; }
        match exec_step(p, st, rq, wk, stack, refs, fields, vars, ents, pc, sp) {
            Next::Go(pc2, sp2) => {
                proof! { lemma_wk_bound_mono(p.ops@, p.heights@, pc0 + 1, pc2 as int); }
                pc = pc2;
                sp = sp2;
            }
            Next::Done(r) => {
                proof! { lemma_wk_bound_mono(p.ops@, p.heights@, pc0 + 1, p.ops.len() as int); }
                return r;
            }
            Next::Prog => {
                proof! { lemma_wk_bound_mono(p.ops@, p.heights@, pc0 + 1, p.ops.len() as int); }
                return Err(VmFailure::Fault);
            }
        }
    }
}

/// Grow `stack` to at least `cap` cells.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(stack).len() >= cap
))]
fn fill_stack(stack: &mut Vec<Cell>, cap: usize) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant true,
        decreases cap - stack.len()
    ))]
    while stack.len() < cap {
        stack.push(Cell { tag: 0, pay: 0 });
    }
}

/// Run `p` on the store segment `st`, the request segment `rq` with variables
/// `vars`, and the entities `ents`. `wk`, `stack`, `refs` and `fields` are
/// scratch buffers, reused across runs.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p),
    ensures
        final(wk).len() <= wk_bound(p.ops@, p.heights@, p.ops.len() as int),
        // Out of memory only if the reachable instructions could append more
        // than `SEG_MAX` bytes in total ...
        wk_bound(p.ops@, p.heights@, p.ops.len() as int) <= SEG_MAX ==> !(r matches Err(VmFailure::OutOfMemory)),
        // ... so never if each appends at most `5 + 17 * cap` and there are
        // few enough of them.
        rec_widths_ok(p) && p.ops.len() * (5 + 17 * p.cap) <= SEG_MAX ==> !(r matches Err(VmFailure::OutOfMemory)),
))]
pub fn exec<E: Entities>(
    p: &Program,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
) -> Result<Outcome, VmFailure> {
    fill_stack(stack, p.cap as usize);
    wk.clear();
    proof! {
        if rec_widths_ok(p) {
            lemma_wk_bound_cap(p, p.ops.len() as int);
        }
    }
    run_loop(p, st, rq, wk, stack, refs, fields, vars, ents, 0, 0)
}

/// The status byte of a Cedar error, as `seterr` stores it (`errStatus` in
/// `spec/CedarxSpec/Exec/Bytecode.lean`): a result slot holds 0 (false), 1 (true) or this.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures 2 <= r <= 7))]
#[inline(always)]
pub fn err_status(e: CedarError) -> u8 {
    match e {
        CedarError::EntityDoesNotExist => 2,
        CedarError::AttrDoesNotExist => 3,
        CedarError::TagDoesNotExist => 4,
        CedarError::TypeError => 5,
        CedarError::ArithBoundsError => 6,
        CedarError::ExtensionError => 7,
    }
}

/// The state of the program loop besides the stack and the result slots:
/// the program counter, the stack height, the error handler (`hnd = 0` for
/// none, `t + 1` for the target `t`; `verify` puts every `trybeg` at height
/// 0), and the status of the last caught error.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub struct PState {
    pub pc: usize,
    pub sp: usize,
    pub hnd: usize,
    pub err: u8,
}

/// What the program loop does after one instruction.
pub enum PNext {
    Go(PState),
    Done(Result<Outcome, VmFailure>),
}

#[cfg(verus_keep_ghost)]
verus! {

/// What the program loop keeps of a state: `exec_step`'s condition on `pc`
/// and `sp`, and a handler whose target has height 0.
pub open spec fn pstate_ok(p: &Program, s: PState) -> bool {
    &&& s.pc < p.ops.len()
    &&& p.heights[s.pc as int] != NO_HEIGHT
    &&& s.sp == p.heights[s.pc as int]
    &&& (s.hnd != 0 ==> s.hnd - 1 < p.ops.len() && p.heights[s.hnd - 1] == 0)
}

}

/// A program-structure instruction at `s` (`pstepInstr` in
/// `spec/CedarxSpec/Semantics/PackedSem.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p), old(stack).len() >= p.cap, pstate_ok(p, s),
    ensures
        final(stack).len() == old(stack).len(), final(res).len() == old(res).len(),
        r matches PNext::Go(s2) ==> pstate_ok(p, s2),
))]
#[inline(always)]
fn prog_op(p: &Program, stack: &mut Vec<Cell>, res: &mut Vec<u8>, s: PState) -> PNext {
    let pc = s.pc;
    let sp = s.sp;
    proof! {
        assert(wf_at(p.ops@, p.heights@, p.cap as int, pc as int));
        lemma_effect(&p.ops[pc as int]);
    }
    match &p.ops[pc] {
        Op::SetRes(k) => {
            let k = *k as usize;
            let c = stack[sp - 1];
            if c.tag != TAG_BOOL || k >= res.len() {
                return PNext::Done(Err(VmFailure::Fault));
            }
            res[k] = if c.pay != 0 { 1 } else { 0 };
            PNext::Go(PState {
                pc: pc + 1,
                sp: sp - 1,
                hnd: s.hnd,
                err: s.err,
            })
        }
        Op::SetErr(k) => {
            let k = *k as usize;
            if k >= res.len() {
                return PNext::Done(Err(VmFailure::Fault));
            }
            res[k] = s.err;
            PNext::Go(PState {
                pc: pc + 1,
                sp,
                hnd: s.hnd,
                err: s.err,
            })
        }
        Op::TryBeg(t) => {
            if s.hnd != 0 {
                return PNext::Done(Err(VmFailure::Fault));
            }
            PNext::Go(PState {
                pc: pc + 1,
                sp,
                hnd: *t as usize + 1,
                err: s.err,
            })
        }
        Op::TryEnd => PNext::Go(PState {
            pc: pc + 1,
            sp,
            hnd: 0,
            err: s.err,
        }),
        Op::Pick(d) => {
            let c = stack[*d as usize];
            stack[sp] = c;
            PNext::Go(PState {
                pc: pc + 1,
                sp: sp + 1,
                hnd: s.hnd,
                err: s.err,
            })
        }
        Op::Halt => PNext::Done(Ok(Outcome::Halted)),
        // `pshbol b; setres k` (`prog::fuse`)
        Op::SetResLit(k, b, t) => {
            let k = *k as usize;
            if k >= res.len() {
                return PNext::Done(Err(VmFailure::Fault));
            }
            res[k] = if *b { 1 } else { 0 };
            PNext::Go(PState {
                pc: *t as usize,
                sp,
                hnd: s.hnd,
                err: s.err,
            })
        }
        _ => PNext::Done(Err(VmFailure::Fault)),
    }
}

/// One step of the program loop at `s`: `exec_step`, then a Cedar error goes
/// to the handler if one is installed (the run resumes at its target with an
/// empty stack and an empty working arena, the error's status recorded, and
/// no handler); the program-structure instructions are `prog_op`. Clearing the
/// arena is sound because the handler was installed at height 0: no cell
/// refers to it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p), old(stack).len() >= p.cap, pstate_ok(p, s),
    ensures
        final(stack).len() == old(stack).len(), final(res).len() == old(res).len(),
        r matches PNext::Go(s2) ==> pstate_ok(p, s2),
))]
// Without the attribute LLVM stops inlining this into the loop of `exec_prog`
// once `exec_step` (inlined here) has every number opcode, and each step becomes
// a call.
#[inline(always)]
pub fn prog_step<E: Entities>(
    p: &Program,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
    res: &mut Vec<u8>,
    s: PState,
) -> PNext {
    match exec_step(p, st, rq, wk, stack, refs, fields, vars, ents, s.pc, s.sp) {
        Next::Go(pc2, sp2) => PNext::Go(PState {
            pc: pc2,
            sp: sp2,
            hnd: s.hnd,
            err: s.err,
        }),
        Next::Done(Ok(Outcome::Error(e))) => {
            if s.hnd != 0 {
                wk.clear();
                PNext::Go(PState {
                    pc: s.hnd - 1,
                    sp: 0,
                    hnd: 0,
                    err: err_status(e),
                })
            } else {
                PNext::Done(Ok(Outcome::Error(e)))
            }
        }
        Next::Done(r) => PNext::Done(r),
        Next::Prog => prog_op(p, stack, res, s),
    }
}

/// The program loop (`pexec` in `spec/CedarxSpec/Semantics/PackedSem.lean`, the program
/// machine of `spec/CedarxSpec/Semantics/ProgSem.lean`): `prog_step` from instruction 0 with
/// an empty stack and no handler, for at most `fuel` steps.
///
/// - `setres k` pops a boolean into `res[k]`; `seterr k` stores the status of
///   the last caught error;
/// - `trybeg t` installs the handler `t` (a fault if one is installed; it is
///   at height 0), `tryend` removes it;
/// - a Cedar error raised by an instruction while the handler is installed
///   resumes at `t` with an empty stack and an empty working arena, records
///   the error's status, and removes the handler; otherwise the run ends with
///   the error;
/// - `pickst d` pushes a copy of stack cell `d`; `haltpg` ends the run with
///   [`Outcome::Halted`].
///
/// A caught error may jump back (a handler before the instruction that
/// raised), so the loop is bounded by `fuel` steps, not by the program
/// counter; [`VmFailure::OutOfFuel`] when it runs out. A compiled program
/// halts within as many steps as it has instructions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p), old(stack).len() >= p.cap,
    ensures final(res).len() == old(res).len(),
))]
pub fn run_prog<E: Entities>(
    p: &Program,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
    res: &mut Vec<u8>,
    fuel: usize,
) -> Result<Outcome, VmFailure> {
    let mut s = PState {
        pc: 0,
        sp: 0,
        hnd: 0,
        err: 0,
    };
    let mut fuel = fuel;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            wf(p), stack.len() >= p.cap, res.len() == old(res).len(), pstate_ok(p, s),
        decreases fuel
    ))]
    loop {
        if fuel == 0 {
            return Err(VmFailure::OutOfFuel);
        }
        fuel -= 1;
        match prog_step(p, st, rq, wk, stack, refs, fields, vars, ents, res, s) {
            PNext::Go(s2) => s = s2,
            PNext::Done(r) => return r,
        }
    }
}

/// The entity store of one run, with the entity of the principal and of the
/// resource looked up once, before the run (`exec_prog`): `entity` on the
/// address of either variable returns what `inner` returned for it, and every
/// other call goes to `inner`. The request segment does not change during a
/// run, so the UID at that address, and its entity, do not either.
pub struct Resolved<'a, E: Entities> {
    pub inner: &'a E,
    pub pa: u32,
    pub pid: Option<Option<u32>>,
    pub ra: u32,
    pub rid: Option<Option<u32>>,
}

impl<'a, E: Entities> Entities for Resolved<'a, E> {
    #[inline]
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        if a == self.pa {
            if let Some(r) = self.pid {
                return r;
            }
        }
        if a == self.ra {
            if let Some(r) = self.rid {
                return r;
            }
        }
        self.inner.entity(a, s, o, n)
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        self.inner.attrs(id)
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        self.inner.tags(id)
    }

    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        self.inner.is_ancestor(id, s, o, n)
    }

    #[inline]
    fn large(&self) -> bool {
        self.inner.large()
    }
}

/// The entity of the UID at `a`, if `find` (`Some`), else `None`: the
/// lookup `Resolved` keeps.
#[inline(always)]
fn resolve<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ents: &E,
    a: u32,
    find: bool,
) -> Option<Option<u32>> {
    if find {
        let s = seg(st, rq, li, wk, a);
        let (k, n) = uid_key(s, off(a));
        Some(ents.entity(a, s, k, n))
    } else {
        None
    }
}

/// Run the program `p` with `nres` result slots on fresh buffers, for at most
/// `p.ops.len()` steps: `Ok(())` with the slots in `res` if it halts, a
/// [`VmFailure`] otherwise (a program that returns a value or a Cedar error is
/// [`VmFailure::Fault`]: compiled programs do neither).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p),
    ensures r is Ok ==> final(res).len() == nres,
))]
pub fn exec_prog<E: Entities>(
    p: &Program,
    nres: usize,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
    res: &mut Vec<u8>,
) -> Result<(), VmFailure> {
    fill_stack(stack, p.cap as usize);
    wk.clear();
    // One `memset`, not a `push` per slot (the full program has one slot per policy).
    res.clear();
    res.resize(nres, 0);
    // Two copies of the loop: on a small store, the loop on `ents` itself
    // (looking the variables up before the run costs more than it saves).
    let out = if ents.large() {
        let r = Resolved {
            inner: ents,
            pa: vars.principal,
            pid: resolve(st, rq, &p.lits, wk, ents, vars.principal, p.find_principal),
            ra: vars.resource,
            rid: resolve(st, rq, &p.lits, wk, ents, vars.resource, p.find_resource),
        };
        run_prog(
            p,
            st,
            rq,
            wk,
            stack,
            refs,
            fields,
            vars,
            &r,
            res,
            p.ops.len(),
        )
    } else {
        run_prog(
            p,
            st,
            rq,
            wk,
            stack,
            refs,
            fields,
            vars,
            ents,
            res,
            p.ops.len(),
        )
    };
    match out {
        Ok(Outcome::Halted) => Ok(()),
        Ok(_) => Err(VmFailure::Fault),
        Err(f) => Err(f),
    }
}

/// Run the program `p` with `nres` result slots on fresh buffers, for at most
/// `fuel` steps: `Ok(())` with the slots in `res` if it halts, a
/// [`VmFailure`] otherwise (a program that returns a value or a Cedar error is
/// [`VmFailure::Fault`]: compiled programs do neither). `exec_prog` is the same
/// function with `fuel = p.ops.len()`, kept as a separate body so that the request path does not
/// go through a wrapper.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p),
    ensures r is Ok ==> final(res).len() == nres,
))]
pub fn exec_prog_f<E: Entities>(
    p: &Program,
    fuel: usize,
    nres: usize,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    vars: &Vars,
    ents: &E,
    res: &mut Vec<u8>,
) -> Result<(), VmFailure> {
    fill_stack(stack, p.cap as usize);
    wk.clear();
    // One `memset`, not a `push` per slot (the full program has one slot per policy).
    res.clear();
    res.resize(nres, 0);
    // Two copies of the loop: on a small store, the loop on `ents` itself
    // (looking the variables up before the run costs more than it saves).
    let out = if ents.large() {
        let r = Resolved {
            inner: ents,
            pa: vars.principal,
            pid: resolve(st, rq, &p.lits, wk, ents, vars.principal, p.find_principal),
            ra: vars.resource,
            rid: resolve(st, rq, &p.lits, wk, ents, vars.resource, p.find_resource),
        };
        run_prog(p, st, rq, wk, stack, refs, fields, vars, &r, res, fuel)
    } else {
        run_prog(p, st, rq, wk, stack, refs, fields, vars, ents, res, fuel)
    };
    match out {
        Ok(Outcome::Halted) => Ok(()),
        Ok(_) => Err(VmFailure::Fault),
        Err(f) => Err(f),
    }
}
