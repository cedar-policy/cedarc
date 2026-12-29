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

//! The encoder of the compiled policy set of `CedarxSpec/Exec/Wire.lean`, with the links section and
//! the link types section of a set with templates. A writer takes the buffer by value and returns it extended, or the error code where Lean
//! throws. A string is its UTF-8 bytes, so `s.toUTF8` is `s`.

use crate::arena::*;
use crate::bytecode::*;
use crate::clone::{clone_bytes, clone_uids};
use crate::eq::bytes_eq;
use crate::err::WireErr;
use crate::sort::{Le, merge_sort};
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The conditions under which the writers succeed: every count, operand and string length
// fits in `u32` (`Wire.u32`, `Wire.lean`), the hash and schema id have `hashSize`
// bytes, no section is critical and the set has no templates. These are the conditions
// under which the Lean writers return `.ok`.
#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn fits(n: int) -> bool {
    n <= 0xffff_ffff
}

pub open spec fn strs_fit(ss: Seq<Vec<u8>>) -> bool {
    forall|k: int| 0 <= k < ss.len() ==> fits(#[trigger] ss[k]@.len() as int)
}

pub open spec fn opt_fits(k: Option<Vec<u8>>) -> bool {
    match k {
        None => true,
        Some(s) => fits(s@.len() as int),
    }
}

pub open spec fn opt_strs_fit(ks: Seq<Option<Vec<u8>>>) -> bool {
    forall|k: int| 0 <= k < ks.len() ==> opt_fits(#[trigger] ks[k])
}

pub open spec fn entries_fit(tbl: Seq<(u32, usize)>) -> bool {
    forall|k: int| 0 <= k < tbl.len() ==> fits(#[trigger] tbl[k].1 as int)
}

pub open spec fn is_context(v: RequestVar) -> bool {
    match v {
        RequestVar::Context => true,
        _ => false,
    }
}

pub open spec fn jmpact_fits(v: RequestVar, tbl: Seq<(u32, usize)>, d: usize) -> bool {
    !is_context(v) && fits(tbl.len() as int) && entries_fit(tbl) && fits(d as int)
}

pub open spec fn instr_fits(i: PInstr) -> bool {
    match i {
        PInstr::Jmpalw(t) => fits(t as int),
        PInstr::Jmpfal(t) => fits(t as int),
        PInstr::Jmptru(t) => fits(t as int),
        PInstr::Istype(e) => fits(e@.len() as int),
        PInstr::Strlik(p) => fits(p@.len() as int),
        PInstr::Getatr(a, g) => fits(a@.len() as int) && fits(g as int),
        PInstr::Hasatr(a) => fits(a@.len() as int),
        PInstr::Hasatc(a, r) => fits(r@.len() as int + 1) && fits(a@.len() as int) && strs_fit(r@),
        PInstr::Mkset(n) => fits(n as int),
        PInstr::Mkrec(ks) => fits(ks@.len() as int) && opt_strs_fit(ks@),
        PInstr::Iprnge(n) => fits(n as int),
        PInstr::Setres(k) => fits(k as int),
        PInstr::Seterr(k) => fits(k as int),
        PInstr::Trybeg(t) => fits(t as int),
        PInstr::Pickst(d) => fits(d as int),
        PInstr::Dupcel(k) => fits(k as int),
        PInstr::Jmpact(v, tbl, d) => jmpact_fits(v, tbl@, d),
        _ => true,
    }
}

pub open spec fn instrs_fit(prog: Seq<PInstr>) -> bool {
    forall|k: int| 0 <= k < prog.len() ==> instr_fits(#[trigger] prog[k])
}

pub open spec fn program_fits(prog: Seq<PInstr>, a: Arena) -> bool {
    fits(a.data@.len() as int) && fits(prog.len() as int) && instrs_fit(prog)
}

pub open spec fn pprog_fits(p: PProg) -> bool {
    fits(p.nres as int) && program_fits(p.prog@, p.arena)
}

pub open spec fn sections_fit(ss: Seq<(u32, Vec<u8>)>) -> bool {
    forall|k: int| 0 <= k < ss.len() ==> fits(#[trigger] ss[k].1@.len() as int)
}

pub open spec fn metadata_fits(md: Metadata) -> bool {
    md.hash@.len() == HASH_SIZE && md.schema_id@.len() == HASH_SIZE
        && fits(md.payload@.len() as int) && fits(md.sections@.len() as int)
        && sections_fit(md.sections@)
}

pub open spec fn critical(ss: Seq<(u32, Vec<u8>)>) -> bool {
    exists|k: int| 0 <= k < ss.len() && SECTION_CRITICAL <= #[trigger] ss[k].0
}

pub open spec fn policies_fit(ps: Seq<(Vec<u8>, Effect)>) -> bool {
    forall|k: int| 0 <= k < ps.len() ==> fits(#[trigger] ps[k].0@.len() as int)
}

pub open spec fn set_body_fits(md: Metadata, cps: PCompiledPolicySet) -> bool {
    metadata_fits(md) && fits(cps.policies@.len() as int) && policies_fit(cps.policies@)
        && pprog_fits(cps.prog)
}

pub open spec fn policy_set_fits(md: Metadata, cps: PCompiledPolicySet) -> bool {
    !critical(md.sections@) && cps.templates@.len() == 0 && set_body_fits(md, cps)
}

}

/// `version` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const VERSION: u32 = 1;
/// `hashSize` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const HASH_SIZE: usize = 32;
/// `sectionCritical` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SECTION_CRITICAL: u32 = 0x80000000;
/// `sectionLinks` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SECTION_LINKS: u32 = 0x80000001;
/// `sectionLinkTypes` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SECTION_LINK_TYPES: u32 = 2;
/// `policySetMax` (`Limits.lean`): the largest size in bytes of a compiled policy set.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const POLICY_SET_MAX: usize = 1073741824;

/// Appends `n` to `b` as a little-endian `u32` if `n` is at most `2^32 - 1`, and returns
/// [`WireErr::NotU32`] otherwise. The writers compute every count, length and offset as a
/// `usize` and write it through this function, so a value that does not fit in a `u32` is
/// rejected and never truncated.
///
/// In the Lean spec, this is `Wire.u32` (`CedarxSpec/Exec/Wire.lean`), which fails on the same
/// values. For a 64-bit platform, a hash that returns 32 bytes and related inputs,
/// `rust_cedarc_policy_set_encoded` and `rust_cedarc_policy_set_encoded_complete`
/// (`cedarc/verif/CedarcProofs`) state that the Rust compiler returns bytes exactly when the
/// Lean compiler does (`GUARANTEES.md` §5).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(n as int)
))]
pub fn u32(b: Vec<u8>, n: usize) -> Result<Vec<u8>, WireErr> {
    if n <= 4294967295 {
        Ok(push_u32(b, n as u32))
    } else {
        Err(WireErr::NotU32(n))
    }
}

/// `str` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(s@.len() as int)
))]
pub fn str(b: Vec<u8>, s: &Vec<u8>) -> Result<Vec<u8>, WireErr> {
    match u32(b, s.len()) {
        Ok(b) => Ok(push_bytes(b, s)),
        Err(r) => Err(r),
    }
}

/// `varCode` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn var_code(v: &RequestVar) -> u8 {
    match v {
        RequestVar::Principal => 0,
        RequestVar::Action => 1,
        RequestVar::Resource => 2,
        RequestVar::Context => 3,
    }
}

/// `errCode` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn err_code(e: &Error) -> u8 {
    match e {
        Error::EntityDoesNotExist => 0,
        Error::AttrDoesNotExist => 1,
        Error::TagDoesNotExist => 2,
        Error::TypeError => 3,
        Error::ArithBoundsError => 4,
        Error::ExtensionError => 5,
    }
}

/// `pattern` (`Wire.lean`). A character's code is a `u32`, so its `u32` never fails.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(p@.len() as int)
))]
pub fn pattern(b: Vec<u8>, p: &Vec<LikePatElem>) -> Result<Vec<u8>, WireErr> {
    match u32(b, p.len()) {
        Ok(b0) => {
            let mut b = b0;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= p.len(),
                decreases p.len() - i
            ))]
            while i < p.len() {
                match &p[i] {
                    LikePatElem::Star => b = push_u8(b, 0),
                    LikePatElem::JustChar(c) => b = push_u32(push_u8(b, 1), *c),
                }
                i += 1;
            }
            Ok(b)
        }
        Err(r) => Err(r),
    }
}

/// `for s in ss do b ← str b s` (`strs`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> strs_fit(ss@)
))]
pub fn strs_body(b: Vec<u8>, ss: &Vec<Vec<u8>>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
            forall|k: int| 0 <= k < i ==> fits(#[trigger] ss@[k]@.len() as int),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        match str(b, &ss[i]) {
            Ok(b1) => b = b1,
            Err(r) => {
                proof! { assert(!fits(ss@[i as int]@.len() as int)); }
                return Err(r);
            }
        }
        i += 1;
    }
    Ok(b)
}

/// `strs b (a :: r)` (`Wire.lean`), the operands of `hasatc a r`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(r@.len() as int + 1) && fits(a@.len() as int) && strs_fit(r@)
))]
pub fn strs_cons(b: Vec<u8>, a: &Vec<u8>, r: &Vec<Vec<u8>>) -> Result<Vec<u8>, WireErr> {
    match r.len().checked_add(1) {
        Some(n) => match u32(b, n) {
            Ok(b) => match str(b, a) {
                Ok(b) => strs_body(b, r),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        None => Err(WireErr::NotU32(usize::MAX)),
    }
}

/// One step of `optStrs` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> opt_fits(*k)
))]
pub fn opt_str(b: Vec<u8>, k: &Option<Vec<u8>>) -> Result<Vec<u8>, WireErr> {
    match k {
        None => Ok(push_u8(b, 0)),
        Some(s) => str(push_u8(b, 1), s),
    }
}

/// `for k in ks do …` (`optStrs`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> opt_strs_fit(ks@)
))]
pub fn opt_strs_body(b: Vec<u8>, ks: &Vec<Option<Vec<u8>>>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ks.len(),
            forall|k: int| 0 <= k < i ==> opt_fits(#[trigger] ks@[k]),
        decreases ks.len() - i
    ))]
    while i < ks.len() {
        match opt_str(b, &ks[i]) {
            Ok(b1) => b = b1,
            Err(r) => {
                proof! { assert(!opt_fits(ks@[i as int])); }
                return Err(r);
            }
        }
        i += 1;
    }
    Ok(b)
}

/// `optStrs` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(ks@.len() as int) && opt_strs_fit(ks@)
))]
pub fn opt_strs(b: Vec<u8>, ks: &Vec<Option<Vec<u8>>>) -> Result<Vec<u8>, WireErr> {
    match u32(b, ks.len()) {
        Ok(b) => opt_strs_body(b, ks),
        Err(r) => Err(r),
    }
}

/// Appends the entries of the jump table `tbl` to `b`, each as its `u32` key followed by its
/// target as a `u32`. It returns [`WireErr::NotU32`] if a target, computed as a `usize`, is above
/// `2^32 - 1`; the check precedes the cast, so no target is truncated.
///
/// In the Lean spec, this is `entries` (`CedarxSpec/Exec/Wire.lean`), which fails on the same
/// tables through `Wire.u32`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> entries_fit(tbl@)
))]
pub fn entries(b: Vec<u8>, tbl: &Vec<(u32, usize)>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tbl.len(),
            forall|k: int| 0 <= k < i ==> fits(#[trigger] tbl@[k].1 as int),
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        let t = tbl[i].1;
        if t <= 4294967295 {
            b = push_u32(push_u32(b, tbl[i].0), t as u32);
        } else {
            proof! { assert(!fits(tbl@[i as int].1 as int)); }
            return Err(WireErr::NotU32(t));
        }
        i += 1;
    }
    Ok(b)
}

/// `do u32 (← entries (← u32 b tbl.length) tbl) d`, the operands of `jmpact`
/// (`encodeInstr`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(tbl@.len() as int) && entries_fit(tbl@) && fits(d as int)
))]
pub fn jmpact_ops(b: Vec<u8>, tbl: &Vec<(u32, usize)>, d: usize) -> Result<Vec<u8>, WireErr> {
    match u32(b, tbl.len()) {
        Ok(b) => match entries(b, tbl) {
            Ok(b) => u32(b, d),
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// The `jmpact` cases of `encodeInstr` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> jmpact_fits(*v, tbl@, d)
))]
pub fn encode_jmpact(
    b: Vec<u8>,
    v: &RequestVar,
    tbl: &Vec<(u32, usize)>,
    d: usize,
) -> Result<Vec<u8>, WireErr> {
    match v {
        RequestVar::Action => jmpact_ops(push_u8(b, 56), tbl, d),
        RequestVar::Context => Err(WireErr::JmpactContext),
        _ => jmpact_ops(push_u8(push_u8(b, 61), var_code(v)), tbl, d),
    }
}

/// `do u32 (← str b a) g`, the operands of `getatr` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(a@.len() as int) && fits(g as int)
))]
pub fn getatr_ops(b: Vec<u8>, a: &Vec<u8>, g: usize) -> Result<Vec<u8>, WireErr> {
    match str(b, a) {
        Ok(b) => u32(b, g),
        Err(r) => Err(r),
    }
}

/// `if v then 1 else 0`, the operand of `pshbol` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bool_code(v: bool) -> u8 {
    if v { 1 } else { 0 }
}

/// `encodeInstr` (`Wire.lean`). `pushI64 b i` is `pushU64 b i.toUInt64`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> instr_fits(*i)
))]
pub fn encode_instr(b: Vec<u8>, i: &PInstr) -> Result<Vec<u8>, WireErr> {
    match i {
        PInstr::Pshbol(v) => Ok(push_u8(push_u8(b, 0), bool_code(*v))),
        PInstr::Pshint(n) => Ok(push_u64(push_u8(b, 1), *n as u64)),
        PInstr::Pshref(t, r) => Ok(push_u32(push_u8(push_u8(b, 2), *t), *r)),
        PInstr::Ldvar(v) => Ok(push_u8(push_u8(b, 3), var_code(v))),
        PInstr::Jmpalw(t) => u32(push_u8(b, 4), *t),
        PInstr::Jmpfal(t) => u32(push_u8(b, 5), *t),
        PInstr::Jmptru(t) => u32(push_u8(b, 6), *t),
        PInstr::Retval => Ok(push_u8(b, 7)),
        PInstr::Notbol => Ok(push_u8(b, 8)),
        PInstr::Negint => Ok(push_u8(b, 9)),
        PInstr::Isempt => Ok(push_u8(b, 10)),
        PInstr::Istype(e) => str(push_u8(b, 11), e),
        PInstr::Strlik(p) => pattern(push_u8(b, 12), p),
        PInstr::Eqcell => Ok(push_u8(b, 13)),
        PInstr::Lssint => Ok(push_u8(b, 14)),
        PInstr::Leqint => Ok(push_u8(b, 15)),
        PInstr::Addint => Ok(push_u8(b, 16)),
        PInstr::Subint => Ok(push_u8(b, 17)),
        PInstr::Mulint => Ok(push_u8(b, 18)),
        PInstr::Inuids => Ok(push_u8(b, 19)),
        PInstr::Setcon => Ok(push_u8(b, 20)),
        PInstr::Setall => Ok(push_u8(b, 21)),
        PInstr::Setany => Ok(push_u8(b, 22)),
        PInstr::Hastag => Ok(push_u8(b, 23)),
        PInstr::Gettag => Ok(push_u8(b, 24)),
        PInstr::Getatr(a, g) => getatr_ops(push_u8(b, 25), a, *g),
        PInstr::Hasatr(a) => str(push_u8(b, 26), a),
        PInstr::Hasatc(a, r) => strs_cons(push_u8(b, 27), a, r),
        PInstr::Mkset(n) => u32(push_u8(b, 28), *n),
        PInstr::Mkrec(ks) => opt_strs(push_u8(b, 29), ks),
        PInstr::Dtoffs => Ok(push_u8(b, 30)),
        PInstr::Dtsinc => Ok(push_u8(b, 31)),
        PInstr::Declss => Ok(push_u8(b, 32)),
        PInstr::Decleq => Ok(push_u8(b, 33)),
        PInstr::Decgtr => Ok(push_u8(b, 34)),
        PInstr::Decgeq => Ok(push_u8(b, 35)),
        PInstr::Dusecs => Ok(push_u8(b, 36)),
        PInstr::Dumins => Ok(push_u8(b, 37)),
        PInstr::Duhour => Ok(push_u8(b, 38)),
        PInstr::Dudays => Ok(push_u8(b, 39)),
        PInstr::Dttime => Ok(push_u8(b, 40)),
        PInstr::Dtdate => Ok(push_u8(b, 41)),
        PInstr::Ipisv4 => Ok(push_u8(b, 42)),
        PInstr::Ipisv6 => Ok(push_u8(b, 43)),
        PInstr::Iploop => Ok(push_u8(b, 44)),
        PInstr::Ipmcst => Ok(push_u8(b, 45)),
        PInstr::Iprnge(n) => u32(push_u8(b, 46), *n),
        PInstr::Errhlt(e) => Ok(push_u8(push_u8(b, 47), err_code(e))),
        PInstr::Setres(k) => u32(push_u8(b, 48), *k),
        PInstr::Seterr(k) => u32(push_u8(b, 49), *k),
        PInstr::Trybeg(t) => u32(push_u8(b, 50), *t),
        PInstr::Tryend => Ok(push_u8(b, 51)),
        PInstr::Pickst(d) => u32(push_u8(b, 52), *d),
        PInstr::Haltpg => Ok(push_u8(b, 53)),
        PInstr::Dupcel(k) => u32(push_u8(b, 54), *k),
        PInstr::Nipcel => Ok(push_u8(b, 55)),
        PInstr::Jmpact(v, tbl, d) => encode_jmpact(b, v, tbl, *d),
        PInstr::Pshnum(t, n) => Ok(push_u64(push_u8(push_u8(b, 57), *t), *n as u64)),
        PInstr::Dumsec => Ok(push_u8(b, 58)),
    }
}

/// `for i in prog do b ← encodeInstr b i` (`encodeProgram`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> instrs_fit(prog@)
))]
pub fn encode_instrs(b: Vec<u8>, prog: &Vec<PInstr>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= prog.len(),
            forall|k: int| 0 <= k < i ==> instr_fits(#[trigger] prog@[k]),
        decreases prog.len() - i
    ))]
    while i < prog.len() {
        match encode_instr(b, &prog[i]) {
            Ok(b1) => b = b1,
            Err(r) => {
                proof! { assert(!instr_fits(prog@[i as int])); }
                return Err(r);
            }
        }
        i += 1;
    }
    Ok(b)
}

/// Appends the program `prog` with the literal arena `a` to `b`: the length of the arena, the
/// arena, the number of instructions and the instructions. The two lengths are `usize` values
/// written through [`u32`](fn@u32), which returns [`WireErr::NotU32`] when one is above
/// `2^32 - 1`. The offsets of literals in the arena, which `push_str`, `push_uid` and `push_ip`
/// cast to `u32` without a check, are below the length of the arena, so they are not truncated
/// when this function returns bytes.
///
/// The arena is `a`: a variable `arena` would hide the Lean namespace `arena` in the translation.
///
/// In the Lean spec, this is `encodeProgram` (`CedarxSpec/Exec/Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> program_fits(prog@, *a)
))]
pub fn encode_program(b: Vec<u8>, prog: &Vec<PInstr>, a: &Arena) -> Result<Vec<u8>, WireErr> {
    match u32(b, a.data.len()) {
        Ok(b) => {
            let b = push_bytes(b, &a.data);
            match u32(b, prog.len()) {
                Ok(b) => encode_instrs(b, prog),
                Err(r) => Err(r),
            }
        }
        Err(r) => Err(r),
    }
}

/// `effectCode` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn effect_code(e: &Effect) -> u8 {
    match e {
        Effect::Permit => 0,
        Effect::Forbid => 1,
    }
}

/// `encodeProg` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> pprog_fits(*p)
))]
pub fn encode_prog(b: Vec<u8>, p: &PProg) -> Result<Vec<u8>, WireErr> {
    match u32(b, p.nres) {
        Ok(b) => encode_program(b, &p.prog, &p.arena),
        Err(r) => Err(r),
    }
}

/// `kindCode` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn kind_code(k: &Kind) -> u8 {
    match k {
        Kind::Full => 0,
        Kind::Decision => 1,
    }
}

/// Appends the sections `ss` to `b`, each as its `u32` id, the length of its bytes as a `u32`,
/// and its bytes. It returns [`WireErr::SectionTooLarge`] if the length of a section, a `usize`,
/// is above `2^32 - 1`; the check precedes the cast, so no length is truncated.
///
/// In the Lean spec, this is `sectionsBody` (`CedarxSpec/Exec/Wire.lean`), which fails on the same
/// sections through `Wire.u32`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> sections_fit(ss@)
))]
pub fn sections_body(b: Vec<u8>, ss: &Vec<(u32, Vec<u8>)>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
            forall|k: int| 0 <= k < i ==> fits(#[trigger] ss@[k].1@.len() as int),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        let n = ss[i].1.len();
        if n <= 4294967295 {
            b = push_bytes(push_u32(push_u32(b, ss[i].0), n as u32), &ss[i].1);
        } else {
            proof! { assert(!fits(ss@[i as int].1@.len() as int)); }
            return Err(WireErr::SectionTooLarge(n));
        }
        i += 1;
    }
    Ok(b)
}

/// `encodeSections` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> fits(ss@.len() as int) && sections_fit(ss@)
))]
pub fn encode_sections(b: Vec<u8>, ss: &Vec<(u32, Vec<u8>)>) -> Result<Vec<u8>, WireErr> {
    match u32(b, ss.len()) {
        Ok(b) => sections_body(b, ss),
        Err(r) => Err(r),
    }
}

/// `encodeMetadata` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> metadata_fits(*md)
))]
pub fn encode_metadata(b: Vec<u8>, md: &Metadata) -> Result<Vec<u8>, WireErr> {
    if md.hash.len() == HASH_SIZE && md.schema_id.len() == HASH_SIZE {
        let b = push_bytes(push_bytes(push_u32(b, VERSION), &md.hash), &md.schema_id);
        match str(b, &md.payload) {
            Ok(b) => encode_sections(b, &md.sections),
            Err(r) => Err(r),
        }
    } else {
        Err(WireErr::HashSize(md.hash.len(), md.schema_id.len()))
    }
}

/// `md.sections.any (fun s => sectionCritical ≤ s.1)` (`encodePolicySet`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == critical(ss@)
))]
pub fn any_critical(ss: &Vec<(u32, Vec<u8>)>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] ss@[k].0 < SECTION_CRITICAL,
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        if SECTION_CRITICAL <= ss[i].0 {
            proof! { assert(SECTION_CRITICAL <= ss@[i as int].0); }
            return true;
        }
        i += 1;
    }
    false
}

/// `for (id, eff) in cps.policies do …` (`encodePolicySet`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> policies_fit(ps@)
))]
pub fn encode_policies(b: Vec<u8>, ps: &Vec<(Vec<u8>, Effect)>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
            forall|k: int| 0 <= k < i ==> fits(#[trigger] ps@[k].0@.len() as int),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        match str(b, &ps[i].0) {
            Ok(b1) => b = push_u8(b1, effect_code(&ps[i].1)),
            Err(r) => {
                proof! { assert(!fits(ps@[i as int].0@.len() as int)); }
                return Err(r);
            }
        }
        i += 1;
    }
    Ok(b)
}

/// `"CEPA".toUTF8`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn magic() -> Vec<u8> {
    let mut b = Vec::new();
    b.push(b'C');
    b.push(b'E');
    b.push(b'P');
    b.push(b'A');
    b
}

/// A uid as the digest input and the links section write it: its type (`encName`) and its
/// eid, each as `str`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_uid(b: Vec<u8>, u: &Uid) -> Result<Vec<u8>, WireErr> {
    match str(b, &enc_name(&u.ty)) {
        Ok(b) => str(b, &u.eid),
        Err(r) => Err(r),
    }
}

/// `for u in uids do b ← encodeUid b u`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_uids(b: Vec<u8>, uids: &Vec<Uid>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= uids.len(),
        decreases uids.len() - i
    ))]
    while i < uids.len() {
        match encode_uid(b, &uids[i]) {
            Ok(b1) => b = b1,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(b)
}

/// One row of `linksDigestInputRows` (`Wire.lean`): the link id, the template id, the
/// number of uids, then the uids.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn digest_row(
    b: Vec<u8>,
    id: &Vec<u8>,
    tid: &Vec<u8>,
    uids: &Vec<Uid>,
) -> Result<Vec<u8>, WireErr> {
    match str(b, id) {
        Ok(b) => match str(b, tid) {
            Ok(b) => match u32(b, uids.len()) {
                Ok(b) => encode_uids(b, uids),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `linksDigestInputRows` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn links_digest_input_rows(
    rows: &Vec<(Vec<u8>, Vec<u8>, Vec<Uid>)>,
) -> Result<Vec<u8>, WireErr> {
    let mut b = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
        decreases rows.len() - i
    ))]
    while i < rows.len() {
        match digest_row(b, &rows[i].0, &rows[i].1, &rows[i].2) {
            Ok(b1) => b = b1,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(b)
}

/// The rows of `linksDigestInput` (`Wire.lean`): the `mapM` over `cps.links`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn digest_rows(cps: &PCompiledPolicySet) -> Result<Vec<(Vec<u8>, Vec<u8>, Vec<Uid>)>, WireErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cps.links.len(),
        decreases cps.links.len() - i
    ))]
    while i < cps.links.len() {
        let t = cps.links[i].tpl;
        if t < cps.templates.len() {
            out.push((
                clone_bytes(&cps.links[i].id),
                clone_bytes(&cps.templates[t].id),
                clone_uids(&cps.links[i].uids),
            ));
        } else {
            return Err(WireErr::TplRange(clone_bytes(&cps.links[i].id), t));
        }
        i += 1;
    }
    Ok(out)
}

/// `linksDigestInput` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn links_digest_input(cps: &PCompiledPolicySet) -> Result<Vec<u8>, WireErr> {
    match digest_rows(cps) {
        Ok(rows) => links_digest_input_rows(&rows),
        Err(r) => Err(r),
    }
}

/// `bytesLe` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bytes_le(a: &Vec<u8>, b: &Vec<u8>) -> bool {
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

/// The comparator `bytesLe` of `encodeLinkTypes`.
pub struct BytesLe;

impl Le<Vec<u8>> for BytesLe {
    fn le(&self, x: &Vec<u8>, y: &Vec<u8>) -> bool {
        bytes_le(x, y)
    }
    fn dup(&self, x: &Vec<u8>) -> Vec<u8> {
        clone_bytes(x)
    }
}

/// `dedupAdj` (`Wire.lean`): an element equal to the next one is dropped.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dedup_adj(xs: &Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if i + 1 < xs.len() && bytes_eq(&xs[i], &xs[i + 1]) {
        } else {
            out.push(clone_bytes(&xs[i]));
        }
        i += 1;
    }
    out
}

/// `sigs.mapM fun tys => tys.foldlM str ByteArray.empty` (`encodeLinkTypes`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn sigs_bytes(sigs: &Vec<Vec<Vec<u8>>>) -> Result<Vec<Vec<u8>>, WireErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sigs.len(),
        decreases sigs.len() - i
    ))]
    while i < sigs.len() {
        match strs_body(Vec::new(), &sigs[i]) {
            Ok(x) => out.push(x),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// `for x in xs do b := pushBytes b x`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_all(b: Vec<u8>, xs: &Vec<Vec<u8>>) -> Vec<u8> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        b = push_bytes(b, &xs[i]);
        i += 1;
    }
    b
}

/// One entry of `encodeLinkTypes` (`Wire.lean`): the slot ids, then the number of
/// distinct signatures and the signatures in increasing order of their bytes.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn link_types_entry(
    b: Vec<u8>,
    slots: &Vec<Vec<u8>>,
    sigs: &Vec<Vec<Vec<u8>>>,
) -> Result<Vec<u8>, WireErr> {
    match strs_body(b, slots) {
        Ok(b) => match sigs_bytes(sigs) {
            Ok(bs) => {
                let sorted = dedup_adj(&merge_sort(&BytesLe, &bs));
                match u32(b, sorted.len()) {
                    Ok(b) => Ok(push_all(b, &sorted)),
                    Err(r) => Err(r),
                }
            }
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `encodeLinkTypes` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_link_types(es: &Vec<(Vec<Vec<u8>>, Vec<Vec<Vec<u8>>>)>) -> Result<Vec<u8>, WireErr> {
    let mut b = match u32(Vec::new(), es.len()) {
        Ok(b) => b,
        Err(r) => return Err(r),
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= es.len(),
        decreases es.len() - i
    ))]
    while i < es.len() {
        match link_types_entry(b, &es[i].0, &es[i].1) {
            Ok(b1) => b = b1,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(b)
}

/// `slotTestCode` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_test_code(t: &SlotTest) -> u8 {
    match t {
        SlotTest::None => 0,
        SlotTest::Eq => 1,
        SlotTest::Mem => 2,
    }
}

/// One template of `encodeLinks` (`Wire.lean`): its id, effect and slot tests, then
/// its program (`encodeProg`) as a `u32` length and the bytes.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_template(b: Vec<u8>, t: &PTemplate) -> Result<Vec<u8>, WireErr> {
    match str(b, &t.id) {
        Ok(b) => {
            let b = push_u8(
                push_u8(push_u8(b, effect_code(&t.effect)), slot_test_code(&t.ptest)),
                slot_test_code(&t.rtest),
            );
            match encode_prog(Vec::new(), &t.prog) {
                Ok(pb) => match u32(b, pb.len()) {
                    Ok(b) => Ok(push_bytes(b, &pb)),
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            }
        }
        Err(r) => Err(r),
    }
}

/// `for t in cps.templates do …` (`encodeLinks`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_templates(b: Vec<u8>, ts: &Vec<PTemplate>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        match encode_template(b, &ts[i]) {
            Ok(b1) => b = b1,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(b)
}

/// One link of `encodeLinks` (`Wire.lean`): its id, its template index, then the
/// uids, without their number.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_link(b: Vec<u8>, l: &PLink) -> Result<Vec<u8>, WireErr> {
    match str(b, &l.id) {
        Ok(b) => match u32(b, l.tpl) {
            Ok(b) => encode_uids(b, &l.uids),
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `for l in cps.links do …` (`encodeLinks`, `Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_link_rows(b: Vec<u8>, ls: &Vec<PLink>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ls.len(),
        decreases ls.len() - i
    ))]
    while i < ls.len() {
        match encode_link(b, &ls[i]) {
            Ok(b1) => b = b1,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(b)
}

/// `encodeLinks` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_links(cps: &PCompiledPolicySet) -> Result<Vec<u8>, WireErr> {
    if cps.links_digest.len() != HASH_SIZE {
        return Err(WireErr::DigestSize(cps.links_digest.len()));
    }
    let b = push_bytes(Vec::new(), &cps.links_digest);
    let b = match u32(b, cps.templates.len()) {
        Ok(b) => b,
        Err(r) => return Err(r),
    };
    let b = match encode_templates(b, &cps.templates) {
        Ok(b) => b,
        Err(r) => return Err(r),
    };
    let b = match u32(b, cps.links.len()) {
        Ok(b) => b,
        Err(r) => return Err(r),
    };
    let b = match encode_link_rows(b, &cps.links) {
        Ok(b) => b,
        Err(r) => return Err(r),
    };
    match &cps.kind {
        Kind::Full => Ok(b),
        Kind::Decision => match &cps.forbids {
            Some(f) => encode_prog(b, f),
            None => Err(WireErr::NoForbids),
        },
    }
}

/// A copy of the sections `ss`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_sections(ss: &Vec<(u32, Vec<u8>)>) -> Vec<(u32, Vec<u8>)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        out.push((ss[i].0, clone_bytes(&ss[i].1)));
        i += 1;
    }
    out
}

/// `{ md with sections := md.sections ++ [(id, s)] }`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn with_section(md: &Metadata, id: u32, s: Vec<u8>) -> Metadata {
    let mut sections = clone_sections(&md.sections);
    sections.push((id, s));
    Metadata {
        hash: clone_bytes(&md.hash),
        schema_id: clone_bytes(&md.schema_id),
        payload: clone_bytes(&md.payload),
        sections,
    }
}

/// The part of `encodePolicySet` (`Wire.lean`) after the links section: the
/// metadata, the id and effect of each policy, then the kind and the program.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res is Ok <==> set_body_fits(*md, *cps)
))]
pub fn encode_set_body(md: &Metadata, cps: &PCompiledPolicySet) -> Result<Vec<u8>, WireErr> {
    match encode_metadata(magic(), md) {
        Ok(b) => match u32(b, cps.policies.len()) {
            Ok(b) => match encode_policies(b, &cps.policies) {
                Ok(b) => encode_prog(push_u8(b, kind_code(&cps.kind)), &cps.prog),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// Returns the compiled policy set `b` if it has at most [`POLICY_SET_MAX`] bytes, and
/// [`WireErr::SetTooLarge`] otherwise.
///
/// In the Lean spec, this is `checkPolicySetSize` (`Wire.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res is Ok <==> b@.len() <= POLICY_SET_MAX,
        res matches Ok(r) ==> r@ == b@,
        res is Err ==> res matches Err(WireErr::SetTooLarge(_)),
))]
pub fn check_policy_set_size(b: Vec<u8>) -> Result<Vec<u8>, WireErr> {
    if b.len() <= POLICY_SET_MAX {
        Ok(b)
    } else {
        Err(WireErr::SetTooLarge(b.len()))
    }
}

/// Encodes the compiled policy set `cps` with the metadata `md`. It returns
/// [`WireErr::CriticalSection`] if a section of `md` has the critical bit; with templates, it adds
/// the links section to the sections of a copy of `md`. The writers compute every count, length,
/// offset and operand as a `usize` and write it through [`u32`](fn@u32), [`entries`] or
/// [`sections_body`], which return [`WireErr::NotU32`] or [`WireErr::SectionTooLarge`] when a
/// value is above `2^32 - 1`; no written `u32` field is truncated. The result is checked by
/// [`check_policy_set_size`].
///
/// In the Lean spec, this is `encodePolicySet` (`CedarxSpec/Exec/Wire.lean`), which fails on the
/// same inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res matches Ok(r) ==> r@.len() <= POLICY_SET_MAX,
        cps.templates@.len() == 0 ==> (res is Ok ==> policy_set_fits(*md, *cps)),
        cps.templates@.len() == 0 ==> (policy_set_fits(*md, *cps) ==>
            (res is Ok || res matches Err(WireErr::SetTooLarge(_)))),
))]
pub fn encode_policy_set(md: &Metadata, cps: &PCompiledPolicySet) -> Result<Vec<u8>, WireErr> {
    if any_critical(&md.sections) {
        Err(WireErr::CriticalSection)
    } else if cps.templates.len() != 0 {
        match encode_links(cps) {
            Ok(lb) => match encode_set_body(&with_section(md, SECTION_LINKS, lb), cps) {
                Ok(b) => check_policy_set_size(b),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        }
    } else {
        match encode_set_body(md, cps) {
            Ok(b) => check_policy_set_size(b),
            Err(r) => Err(r),
        }
    }
}
