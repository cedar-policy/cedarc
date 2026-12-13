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

//! The loader of `CedarxSpec/Exec/Load.lean`: the literal table seeded into a packed arena,
//! and the instructions translated to packed instructions. `toPacked` (on `Compiled`) is
//! not ported: `cedarc` calls only `toPackedProg`.

use crate::arena::*;
use crate::bytecode::*;
use crate::clone::*;
use crate::lookup::eids_contain;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// One step of `seedLitsList` (`Load.lean:45`): the arena with `l` appended and its ref.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn seed_lit(a: Arena, l: &Lit) -> (Arena, u32) {
    match l {
        Lit::Str(s) => push_str(a, s),
        Lit::Uid(u) => push_uid(a, &enc_name(&u.ty), &u.eid),
        Lit::Ip(net) => push_ip_net(a, net),
    }
}

/// `seedLitsList a refs ls` (`Load.lean:45`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn seed_lits_list(a: Arena, refs: Vec<u32>, ls: &Vec<Lit>) -> (Arena, Vec<u32>) {
    let mut a = a;
    let mut refs = refs;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ls.len(),
        decreases ls.len() - i
    ))]
    while i < ls.len() {
        let (a1, r) = seed_lit(a, &ls[i]);
        a = a1;
        refs.push(r);
        i += 1;
    }
    (a, refs)
}

/// `seedLits` (`Load.lean:59`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn seed_lits(lits: &Vec<Lit>) -> (Arena, Vec<u32>) {
    seed_lits_list(Arena { data: Vec::new() }, Vec::new(), lits)
}

/// `keepFirst [] ks` (`Load.lean:64`). `seen` holds the kept keys in the order they were
/// kept, the reverse of Lean's `seen`; only membership in it is tested.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn keep_first(ks: &Vec<Vec<u8>>) -> Vec<Option<Vec<u8>>> {
    let mut seen: Vec<Vec<u8>> = Vec::new();
    let mut out: Vec<Option<Vec<u8>>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ks.len(),
        decreases ks.len() - i
    ))]
    while i < ks.len() {
        if eids_contain(&seen, &ks[i]) {
            out.push(None);
        } else {
            out.push(Some(clone_bytes(&ks[i])));
            seen.push(clone_bytes(&ks[i]));
        }
        i += 1;
    }
    out
}

/// `litRefs[l]!`: the ref of literal `l`, or `0` (the default `UInt32`) out of range.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn lit_ref(lit_refs: &Vec<u32>, l: usize) -> u32 {
    if l < lit_refs.len() { lit_refs[l] } else { 0 }
}

/// `tbl.map fun (l, t) => (litRefs[l]!, t)` (`Load.lean:81`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn act_tbl(lit_refs: &Vec<u32>, tbl: &Vec<(usize, usize)>) -> Vec<(u32, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tbl.len(),
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        out.push((lit_ref(lit_refs, tbl[i].0), tbl[i].1));
        i += 1;
    }
    out
}

/// `NumKind.tag` (`Arena.lean:322`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn num_kind_tag(k: &NumKind) -> u8 {
    match k {
        NumKind::Decimal => TAG_DEC,
        NumKind::Datetime => TAG_DT,
        NumKind::Duration => TAG_DUR,
    }
}

/// `AttrHint.word` (`Bytecode.lean:96`): the position, or `2^32 - 1` for no guess.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn attr_hint_word(h: &AttrHint) -> usize {
    match h {
        AttrHint::Pos(i) => {
            if *i < 4294967295 {
                *i
            } else {
                4294967295
            }
        }
        _ => 4294967295,
    }
}

/// The `.ext` cases of `toPInstr` (`Load.lean:104-121`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ext_p_instr(o: &ExtOp) -> PInstr {
    match o {
        ExtOp::Offset => PInstr::Dtoffs,
        ExtOp::DurationSince => PInstr::Dtsinc,
        ExtOp::DecimalLt => PInstr::Declss,
        ExtOp::DecimalLe => PInstr::Decleq,
        ExtOp::DecimalGt => PInstr::Decgtr,
        ExtOp::DecimalGe => PInstr::Decgeq,
        ExtOp::ToMilliseconds => PInstr::Dumsec,
        ExtOp::ToSeconds => PInstr::Dusecs,
        ExtOp::ToMinutes => PInstr::Dumins,
        ExtOp::ToHours => PInstr::Duhour,
        ExtOp::ToDays => PInstr::Dudays,
        ExtOp::ToTime => PInstr::Dttime,
        ExtOp::ToDate => PInstr::Dtdate,
        ExtOp::IsIpv4 => PInstr::Ipisv4,
        ExtOp::IsIpv6 => PInstr::Ipisv6,
        ExtOp::IsLoopback => PInstr::Iploop,
        ExtOp::IsMulticast => PInstr::Ipmcst,
        ExtOp::IsInRange(n) => PInstr::Iprnge(*n),
    }
}

/// `toPInstr` (`Load.lean:70`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn to_p_instr(lit_refs: &Vec<u32>, i: &Instr) -> PInstr {
    match i {
        Instr::PushBool(b) => PInstr::Pshbol(*b),
        Instr::PushInt(n) => PInstr::Pshint(*n),
        Instr::PushNum(k, n) => PInstr::Pshnum(num_kind_tag(k), *n),
        Instr::PushStr(l) => PInstr::Pshref(TAG_STR, lit_ref(lit_refs, *l)),
        Instr::PushUid(l) => PInstr::Pshref(TAG_UID, lit_ref(lit_refs, *l)),
        Instr::PushIp(l) => PInstr::Pshref(TAG_IP, lit_ref(lit_refs, *l)),
        Instr::LoadVar(v) => PInstr::Ldvar(clone_var(v)),
        Instr::Jmp(t) => PInstr::Jmpalw(*t),
        Instr::JmpIfFalse(t) => PInstr::Jmpfal(*t),
        Instr::JmpIfTrue(t) => PInstr::Jmptru(*t),
        Instr::JmpAct(v, tbl, d) => PInstr::Jmpact(clone_var(v), act_tbl(lit_refs, tbl), *d),
        Instr::Not => PInstr::Notbol,
        Instr::Neg => PInstr::Negint,
        Instr::IsEmpty => PInstr::Isempt,
        Instr::IsType(ety) => PInstr::Istype(enc_name(ety)),
        Instr::Like(p) => PInstr::Strlik(clone_pattern(p)),
        Instr::Eq => PInstr::Eqcell,
        Instr::Less => PInstr::Lssint,
        Instr::LessEq => PInstr::Leqint,
        Instr::Add => PInstr::Addint,
        Instr::Sub => PInstr::Subint,
        Instr::Mul => PInstr::Mulint,
        Instr::Mem => PInstr::Inuids,
        Instr::Contains => PInstr::Setcon,
        Instr::ContainsAll => PInstr::Setall,
        Instr::ContainsAny => PInstr::Setany,
        Instr::HasTag => PInstr::Hastag,
        Instr::GetTag => PInstr::Gettag,
        Instr::GetAttr(a, h) => PInstr::Getatr(clone_bytes(a), attr_hint_word(h)),
        Instr::HasAttr(a) => PInstr::Hasatr(clone_bytes(a)),
        Instr::HasAttrs(a, r) => PInstr::Hasatc(clone_bytes(a), clone_path(r)),
        Instr::MkSet(n) => PInstr::Mkset(*n),
        Instr::MkRecord(keys) => PInstr::Mkrec(keep_first(keys)),
        Instr::Ext(o) => ext_p_instr(o),
        Instr::Raise(e) => PInstr::Errhlt(clone_error(e)),
        Instr::Dup(k) => PInstr::Dupcel(*k),
        Instr::Nip => PInstr::Nipcel,
        Instr::Ret => PInstr::Retval,
        Instr::SetRes(k) => PInstr::Setres(*k),
        Instr::SetErr(k) => PInstr::Seterr(*k),
        Instr::TryBeg(t) => PInstr::Trybeg(*t),
        Instr::TryEnd => PInstr::Tryend,
        Instr::Pick(d) => PInstr::Pickst(*d),
        Instr::Halt => PInstr::Haltpg,
    }
}

/// `toPackedProg` (`Load.lean:140`): the packed program and the seeded arena.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn to_packed_prog(c: &CompiledProg) -> (Vec<PInstr>, Arena) {
    let (arena, lit_refs) = seed_lits(&c.lits);
    let mut prog = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= c.instrs.len(),
        decreases c.instrs.len() - i
    ))]
    while i < c.instrs.len() {
        prog.push(to_p_instr(&lit_refs, &c.instrs[i]));
        i += 1;
    }
    (prog, arena)
}
