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

//! The assembler (`CedarcSpec/Exec/Assemble.lean`): IR `Code` to flat bytecode. A table of
//! `jmpAct` is a `Vec<(usize, usize)>` of (literal, target); a `Nat` sum that does not fit
//! in a `usize` is `CompileErr::Overflow`.

use crate::arena::*;
use crate::bytecode::*;
use crate::clone::*;
use crate::compiler::*;
use crate::eq::*;
use crate::err::CompileErr;
use crate::ir::*;
use crate::sort::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `internUids` (`Assemble.lean:61`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn intern_uids(lits: Vec<Lit>, us: &Vec<Uid>) -> (Vec<Lit>, Vec<usize>) {
    let mut lits = lits;
    let mut rs = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        let (l1, r) = intern_lit_a(lits, Lit::Uid(clone_uid(&us[i])));
        lits = l1;
        rs.push(r);
        i += 1;
    }
    (lits, rs)
}

/// `uidKey` (`Assemble.lean:73`): `[u32 len][type][u32 len][eid]`, the type as `encName`.
pub fn uid_key(u: &Uid) -> Vec<u8> {
    let tb = enc_name(&u.ty);
    let b = push_u32(Vec::new(), tb.len() as u32);
    let b = push_bytes(b, &tb);
    let b = push_u32(b, u.eid.len() as u32);
    push_bytes(b, &u.eid)
}

/// `le64 (l.drop off)` (`Assemble.lean:80`): the little-endian value of the (at most 8)
/// bytes of `l` from `off`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires off <= l.len()
))]
pub fn le64(l: &Vec<u8>, off: usize) -> u64 {
    let mut n: u64 = 0;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant off <= l.len(), k <= 8,
        decreases 8 - k
    ))]
    while k < 8 && k < l.len() - off {
        n = n | ((l[off + k] as u64) << (8 * k as u64));
        k += 1;
    }
    n
}

/// `words64` (`Assemble.lean:84`): the full 8-byte words of `l`, little-endian.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn words64(l: &Vec<u8>) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while 8 <= l.len() - i {
        out.push(le64(l, i));
        i += 8;
    }
    out
}

/// `keyView` (`Assemble.lean:92`): the fingerprint (the `u64` of the last 8 bytes, 0 with
/// fewer), the length, then the full words.
pub fn key_view(l: &Vec<u8>) -> Vec<u64> {
    let mut out = Vec::new();
    if 8 <= l.len() {
        out.push(le64(l, l.len() - 8));
    } else {
        out.push(0);
    }
    out.push(l.len() as u64);
    let ws = words64(l);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ws.len(),
        decreases ws.len() - i
    ))]
    while i < ws.len() {
        out.push(ws[i]);
        i += 1;
    }
    out
}

/// `natsLe` (`Assemble.lean:96`): lexicographic order, a prefix first.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn nats_le(a: &Vec<u64>, b: &Vec<u64>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if i >= b.len() {
            return false;
        }
        if a[i] < b[i] {
            return true;
        }
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `entryUid` (`Assemble.lean:103`).
pub fn entry_uid<'a>(lits: &'a Vec<Lit>, e: &(usize, usize)) -> Option<&'a Uid> {
    if e.0 < lits.len() {
        match &lits[e.0] {
            Lit::Uid(u) => Some(u),
            _ => None,
        }
    } else {
        None
    }
}

/// `u ∈ seen`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uid_mem(u: &Uid, seen: &Vec<Uid>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= seen.len(),
        decreases seen.len() - i
    ))]
    while i < seen.len() {
        if uid_eq(u, &seen[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// One step of `firstEntries`: keep `e` unless its UID is in `seen`, and add the UID.
pub fn first_entry(
    lits: &Vec<Lit>,
    seen: Vec<Uid>,
    out: Vec<(usize, usize)>,
    e: (usize, usize),
) -> (Vec<Uid>, Vec<(usize, usize)>) {
    let mut seen = seen;
    let mut out = out;
    match entry_uid(lits, &e) {
        Some(u) => {
            if !uid_mem(u, &seen) {
                seen.push(clone_uid(u));
                out.push(e);
            }
        }
        None => out.push(e),
    }
    (seen, out)
}

/// `firstEntries lits [] es` (`Assemble.lean:109`). `seen` holds the UIDs met so far in
/// order of appearance; Lean conses them, and membership does not depend on the order.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn first_entries(lits: &Vec<Lit>, es: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let mut seen: Vec<Uid> = Vec::new();
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= es.len(),
        decreases es.len() - i
    ))]
    while i < es.len() {
        let (s1, o1) = first_entry(lits, seen, out, es[i]);
        seen = s1;
        out = o1;
        i += 1;
    }
    out
}

/// `entryKey` (`Assemble.lean:117`).
pub fn entry_key(lits: &Vec<Lit>, e: &(usize, usize)) -> Vec<u8> {
    match entry_uid(lits, e) {
        Some(u) => uid_key(u),
        None => Vec::new(),
    }
}

/// The comparator of `canonTbl` on entries decorated with their `keyView`.
pub struct KeyLe;

impl Le<(Vec<u64>, (usize, usize))> for KeyLe {
    fn le(&self, x: &(Vec<u64>, (usize, usize)), y: &(Vec<u64>, (usize, usize))) -> bool {
        nats_le(&x.0, &y.0)
    }
    fn dup(&self, x: &(Vec<u64>, (usize, usize))) -> (Vec<u64>, (usize, usize)) {
        (clone_u64s(&x.0), x.1)
    }
}

/// A copy of a `Vec<u64>`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_u64s(xs: &Vec<u64>) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(xs[i]);
        i += 1;
    }
    out
}

/// A copy of a table.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_tbl(xs: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(xs[i]);
        i += 1;
    }
    out
}

/// `(entryUid lits e).isSome`.
pub fn is_uid_entry(lits: &Vec<Lit>, e: &(usize, usize)) -> bool {
    match entry_uid(lits, e) {
        Some(_) => true,
        None => false,
    }
}

/// `tbl.all fun e => (entryUid lits e).isSome`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn all_uids(lits: &Vec<Lit>, tbl: &Vec<(usize, usize)>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tbl.len(),
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        if !is_uid_entry(lits, &tbl[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `(firstEntries lits [] tbl).mergeSort fun x y => natsLe (keyView (entryKey lits x))
/// (keyView (entryKey lits y))`, as `map (·.2)` of the sort of the entries paired with
/// their key views by `natsLe` on the first component (`List.map_mergeSort`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn sort_tbl(lits: &Vec<Lit>, tbl: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let fe = first_entries(lits, tbl);
    let mut keyed = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fe.len(),
        decreases fe.len() - i
    ))]
    while i < fe.len() {
        keyed.push((key_view(&entry_key(lits, &fe[i])), fe[i]));
        i += 1;
    }
    let sorted = merge_sort(&KeyLe, &keyed);
    let mut out = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= sorted.len(),
        decreases sorted.len() - j
    ))]
    while j < sorted.len() {
        out.push(sorted[j].1);
        j += 1;
    }
    out
}

/// `canonTbl` (`Assemble.lean:126`).
pub fn canon_tbl(lits: &Vec<Lit>, tbl: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    if all_uids(lits, tbl) {
        sort_tbl(lits, tbl)
    } else {
        clone_tbl(tbl)
    }
}

/// `headLen` (`Assemble.lean:134`).
pub fn head_len(c: &Code) -> usize {
    match c {
        Code::UidIn(..) => 1,
        _ => 0,
    }
}

/// `headVar e == some v` (`Assemble.lean:140`).
pub fn head_var_is(e: &Code, v: &Var) -> bool {
    match e {
        Code::UidIn(w, _, _, _) => var_eq(w, v),
        _ => false,
    }
}

/// `withHead` (`Assemble.lean:147`).
pub fn with_head(
    lits: &Vec<Lit>,
    c: &Code,
    tbl: &Vec<(usize, usize)>,
    d: usize,
    body: Vec<Instr>,
) -> Vec<Instr> {
    match c {
        Code::UidIn(v, _, _, _) => {
            let out = push_instr(
                Vec::new(),
                Instr::JmpAct(clone_var(v), canon_tbl(lits, tbl), d),
            );
            push_instrs(out, body)
        }
        _ => body,
    }
}

/// `ur.map (·, b) ++ et`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn tbl_of(ur: &Vec<usize>, b: usize, et: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ur.len(),
        decreases ur.len() - i
    ))]
    while i < ur.len() {
        out.push((ur[i], b));
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= et.len(),
        decreases et.len() - j
    ))]
    while j < et.len() {
        out.push(et[j]);
        j += 1;
    }
    out
}

/// What `asmX` returns: the literal table, the table and default of the head, and the
/// instructions. The `_acc` functions append the body to the `out` they are given.
pub type Asm = (Vec<Lit>, Vec<(usize, usize)>, usize, Vec<Instr>);

/// `out ++ withHead (asmX lits (b + headLen c) c)`, with `b = off + out.len()`. Every
/// recursive call of `asmX` but the one on a joined `els` branch has this shape, and so
/// does `asm`. The head of a `uidIn` is pushed as a placeholder and set once the table and
/// default are known.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*c), 2int))]
pub fn asm_head_acc(
    lits: Vec<Lit>,
    off: usize,
    c: &Code,
    out: Vec<Instr>,
) -> Result<(Vec<Lit>, Vec<Instr>), CompileErr> {
    match c {
        Code::UidIn(v, _, _, _) => {
            let p = out.len();
            let out = push_instr(out, Instr::Halt);
            match asm_x_acc(lits, off, c, out) {
                Ok((lits, t, d, out)) => {
                    let h = Instr::JmpAct(clone_var(v), canon_tbl(&lits, &t), d);
                    match set_instr(out, p, h) {
                        Ok(out) => Ok((lits, out)),
                        Err(r) => Err(r),
                    }
                }
                Err(r) => Err(r),
            }
        }
        _ => match asm_x_acc(lits, off, c, out) {
            Ok((lits, _, _, out)) => Ok((lits, out)),
            Err(r) => Err(r),
        },
    }
}

/// The `uidIn v us t e` case of `asmX` (`Assemble.lean:167`), from `b = off + out.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*t) + code_size(*e), 0int))]
pub fn asm_uid_in_acc(
    lits: Vec<Lit>,
    off: usize,
    b: usize,
    v: &Var,
    us: &Vec<Uid>,
    t: &Code,
    e: &Code,
    out: Vec<Instr>,
) -> Result<Asm, CompileErr> {
    let (lits, ur) = intern_uids(lits, us);
    match asm_head_acc(lits, off, t, out) {
        Ok((lits, out)) => {
            let p = out.len();
            let out = push_instr(out, Instr::Halt);
            if head_var_is(e, v) {
                match asm_x_acc(lits, off, e, out) {
                    Ok((lits, et, ed, out)) => match add_nat(off, out.len()) {
                        Ok(lend) => match set_instr(out, p, Instr::Jmp(lend)) {
                            Ok(out) => Ok((lits, tbl_of(&ur, b, &et), ed, out)),
                            Err(r) => Err(r),
                        },
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                }
            } else {
                match add_nat(off, out.len()) {
                    Ok(le) => match asm_head_acc(lits, off, e, out) {
                        Ok((lits, out)) => match add_nat(off, out.len()) {
                            Ok(lend) => match set_instr(out, p, Instr::Jmp(lend)) {
                                Ok(out) => Ok((lits, tbl_of(&ur, b, &Vec::new()), le, out)),
                                Err(r) => Err(r),
                            },
                            Err(r) => Err(r),
                        },
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                }
            }
        }
        Err(r) => Err(r),
    }
}

/// `t` from a jump placeholder at `p`, then a `jmp` placeholder, then `e`; the first is set
/// to `jmpIfFalse` of the start of `e`, the second to `jmp` of the end. The `cond` and
/// `typeIs` cases of `asmX`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*t) + code_size(*e), 0int))]
pub fn asm_branch_acc(
    lits: Vec<Lit>,
    off: usize,
    p: usize,
    t: &Code,
    e: &Code,
    out: Vec<Instr>,
) -> Result<(Vec<Lit>, Vec<Instr>), CompileErr> {
    match asm_head_acc(lits, off, t, out) {
        Ok((lits, out)) => {
            let q = out.len();
            let out = push_instr(out, Instr::Halt);
            match add_nat(off, out.len()) {
                Ok(le) => match set_instr(out, p, Instr::JmpIfFalse(le)) {
                    Ok(out) => match asm_head_acc(lits, off, e, out) {
                        Ok((lits, out)) => match add_nat(off, out.len()) {
                            Ok(lend) => match set_instr(out, q, Instr::Jmp(lend)) {
                                Ok(out) => Ok((lits, out)),
                                Err(r) => Err(r),
                            },
                            Err(r) => Err(r),
                        },
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            }
        }
        Err(r) => Err(r),
    }
}

/// The `typeIs v ety t e` case of `asmX` (`Assemble.lean:179`), from `b = off + out.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*t) + code_size(*e), 1int))]
pub fn asm_type_is_acc(
    lits: Vec<Lit>,
    off: usize,
    b: usize,
    v: &Var,
    ety: &Name,
    t: &Code,
    e: &Code,
    out: Vec<Instr>,
) -> Result<Asm, CompileErr> {
    let out = push_instr(out, Instr::LoadVar(clone_var(v)));
    let out = push_instr(out, Instr::IsType(clone_name(ety)));
    let p = out.len();
    let out = push_instr(out, Instr::Halt);
    match asm_branch_acc(lits, off, p, t, e, out) {
        Ok((lits, out)) => Ok((lits, Vec::new(), b, out)),
        Err(r) => Err(r),
    }
}

/// The `guard _ m t` case of `asmX` (`Assemble.lean:188`), from `b = off + out.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*t), 3int))]
pub fn asm_guard_acc(
    lits: Vec<Lit>,
    off: usize,
    b: usize,
    m: &MTypedExpr,
    t: &Code,
    out: Vec<Instr>,
) -> Result<Asm, CompileErr> {
    match compile_expr_acc(lits, off, m, out) {
        Ok((lits, out)) => {
            let p = out.len();
            let out = push_instr(out, Instr::Halt);
            match asm_head_acc(lits, off, t, out) {
                Ok((lits, out)) => match add_nat(off, out.len()) {
                    Ok(lend) => match set_instr(out, p, Instr::JmpIfFalse(lend)) {
                        Ok(out) => Ok((lits, Vec::new(), b, out)),
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            }
        }
        Err(r) => Err(r),
    }
}

/// The `seq x y` case of `asmX` (`Assemble.lean:197`), from `b = off + out.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*x) + code_size(*y), 0int))]
pub fn asm_seq_acc(
    lits: Vec<Lit>,
    off: usize,
    b: usize,
    x: &Code,
    y: &Code,
    out: Vec<Instr>,
) -> Result<Asm, CompileErr> {
    match asm_head_acc(lits, off, x, out) {
        Ok((lits, out)) => match asm_head_acc(lits, off, y, out) {
            Ok((lits, out)) => Ok((lits, Vec::new(), b, out)),
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// The `cond t e` case of `asmX` (`Assemble.lean:202`), from `b = off + out.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*t) + code_size(*e), 1int))]
pub fn asm_cond_acc(
    lits: Vec<Lit>,
    off: usize,
    b: usize,
    t: &Code,
    e: &Code,
    out: Vec<Instr>,
) -> Result<Asm, CompileErr> {
    let p = out.len();
    let out = push_instr(out, Instr::Halt);
    match asm_branch_acc(lits, off, p, t, e, out) {
        Ok((lits, out)) => Ok((lits, Vec::new(), b, out)),
        Err(r) => Err(r),
    }
}

/// The `handle x h` case of `asmX` (`Assemble.lean:209`), from `b = off + out.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*x) + code_size(*h), 0int))]
pub fn asm_handle_acc(
    lits: Vec<Lit>,
    off: usize,
    b: usize,
    x: &Code,
    h: &Code,
    out: Vec<Instr>,
) -> Result<Asm, CompileErr> {
    let p = out.len();
    let out = push_instr(out, Instr::Halt);
    match asm_head_acc(lits, off, x, out) {
        Ok((lits, out)) => {
            let out = push_instr(out, Instr::TryEnd);
            let q = out.len();
            let out = push_instr(out, Instr::Halt);
            match add_nat(off, out.len()) {
                Ok(lh) => match set_instr(out, p, Instr::TryBeg(lh)) {
                    Ok(out) => match asm_head_acc(lits, off, h, out) {
                        Ok((lits, out)) => match add_nat(off, out.len()) {
                            Ok(lend) => match set_instr(out, q, Instr::Jmp(lend)) {
                                Ok(out) => Ok((lits, Vec::new(), b, out)),
                                Err(r) => Err(r),
                            },
                            Err(r) => Err(r),
                        },
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            }
        }
        Err(r) => Err(r),
    }
}

/// `asmX` (`Assemble.lean:157`) from `off + out.len()`, appended to `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases code_size(*c), 1int))]
pub fn asm_x_acc(lits: Vec<Lit>, off: usize, c: &Code, out: Vec<Instr>) -> Result<Asm, CompileErr> {
    match add_nat(off, out.len()) {
        Ok(b) => match c {
            Code::Expr(m) => match compile_expr_acc(lits, off, m, out) {
                Ok((lits, out)) => Ok((lits, Vec::new(), b, out)),
                Err(r) => Err(r),
            },
            Code::ActionEq(uid) => {
                let (lits, r) = intern_lit_a(lits, Lit::Uid(clone_uid(uid)));
                let out = push_instr(out, Instr::LoadVar(Var::Action));
                let out = push_instr(out, Instr::PushUid(r));
                Ok((lits, Vec::new(), b, push_instr(out, Instr::Eq)))
            }
            Code::UidIn(v, us, t, e) => asm_uid_in_acc(lits, off, b, v, us, t, e, out),
            Code::TypeIs(v, ety, t, e) => asm_type_is_acc(lits, off, b, v, ety, t, e, out),
            Code::Guard(m, t) => asm_guard_acc(lits, off, b, m, t, out),
            Code::Lit(v) => Ok((lits, Vec::new(), b, push_instr(out, Instr::PushBool(*v)))),
            Code::Pick(d) => Ok((lits, Vec::new(), b, push_instr(out, Instr::Pick(*d)))),
            Code::SetRes(k) => Ok((lits, Vec::new(), b, push_instr(out, Instr::SetRes(*k)))),
            Code::SetErr(k) => Ok((lits, Vec::new(), b, push_instr(out, Instr::SetErr(*k)))),
            Code::Seq(x, y) => asm_seq_acc(lits, off, b, x, y, out),
            Code::Cond(t, e) => asm_cond_acc(lits, off, b, t, e, out),
            Code::Handle(x, h) => asm_handle_acc(lits, off, b, x, h, out),
            Code::Halt => Ok((lits, Vec::new(), b, push_instr(out, Instr::Halt))),
            Code::Skip => Ok((lits, Vec::new(), b, out)),
        },
        Err(r) => Err(r),
    }
}

/// `asmX` (`Assemble.lean:157`).
pub fn asm_x(lits: Vec<Lit>, b: usize, c: &Code) -> Result<Asm, CompileErr> {
    asm_x_acc(lits, b, c, Vec::new())
}

/// `asm` (`Assemble.lean:217`).
pub fn asm(lits: Vec<Lit>, base: usize, c: &Code) -> Result<(Vec<Lit>, Vec<Instr>), CompileErr> {
    asm_head_acc(lits, base, c, Vec::new())
}

/// `assemble` (`Assemble.lean:222`).
pub fn assemble(nres: usize, c: &Code) -> Result<CompiledProg, CompileErr> {
    match asm(Vec::new(), 0, c) {
        Ok((lits, instrs)) => Ok(CompiledProg { instrs, lits, nres }),
        Err(r) => Err(r),
    }
}
