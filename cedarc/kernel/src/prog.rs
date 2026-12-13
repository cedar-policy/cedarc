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

//! The packing of an assembled program (`CedarcSpec/Exec/Authorizer.lean:35-51`): the level 4
//! steps (`steps::prog_code`), the attribute hints of entities resolved from the entity schema,
//! then the loader. The deletion of the no-op jumps (`drop_nop_jumps`, `Steps.dropNopJumps` of
//! `CedarcSpec/Exec/Steps.lean`) is here too.

use crate::assemble::assemble;
use crate::bytecode::*;
use crate::clone::*;
use crate::err::CompileErr;
use crate::ir::Code;
use crate::load::to_packed_prog;
use crate::lookup::{find_ets, find_field};
use crate::steps::prog_code;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `hintOfType a (.record (EntitySchemaEntry.attrs e))` (`Compiler.lean:172`;
/// `Cedar/Validation/Types.lean:134`): the position of `a` in the attributes of `e`; an
/// enum entry has none.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entry_hint(e: &Entry, a: &Vec<u8>) -> AttrHint {
    match e {
        Entry::Standard(s) => match find_field(&s.attrs, a) {
            Some(i) => AttrHint::Pos(i),
            None => AttrHint::None,
        },
        Entry::Enum(_) => AttrHint::None,
    }
}

/// The hint of `resolveHint` (`Authorizer.lean:37`): `match ets.attrs? t with …`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ety_hint(ets: &Vec<EtsEntry>, t: &Name, a: &Vec<u8>) -> AttrHint {
    match find_ets(ets, t) {
        Some(j) => entry_hint(&ets[j].entry, a),
        None => AttrHint::None,
    }
}

/// `resolveHint` (`Authorizer.lean:35`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn resolve_hint(ets: &Vec<EtsEntry>, i: &Instr) -> Instr {
    match i {
        Instr::GetAttr(a, AttrHint::Ety(t)) => Instr::GetAttr(clone_bytes(a), ety_hint(ets, t, a)),
        _ => clone_instr(i),
    }
}

/// `resolveHints` (`Authorizer.lean:43`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn resolve_hints(ets: &Vec<EtsEntry>, cp: CompiledProg) -> CompiledProg {
    let CompiledProg { instrs, lits, nres } = cp;
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= instrs.len(),
        decreases instrs.len() - i
    ))]
    while i < instrs.len() {
        out.push(resolve_hint(ets, &instrs[i]));
        i += 1;
    }
    CompiledProg {
        instrs: out,
        lits,
        nres,
    }
}

/// `nopAt` (`Steps.lean`): the instruction at `p` is `jmp (p + 1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn nop_at(instrs: &Vec<Instr>, p: usize) -> bool {
    if p < instrs.len() {
        match &instrs[p] {
            Instr::Jmp(t) => *t > p && *t - p == 1,
            _ => false,
        }
    } else {
        false
    }
}

/// `prefixCounts` (`Steps.lean`) of the positions that are not `nop_at`: `pre[t]` is the number
/// of kept positions below `t`, for `t <= instrs.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn prefix_counts(instrs: &Vec<Instr>) -> Vec<usize> {
    let mut pre = Vec::new();
    pre.push(0);
    let mut c: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= instrs.len(), c <= i,
        decreases instrs.len() - i
    ))]
    while i < instrs.len() {
        if !nop_at(instrs, i) {
            c += 1;
        }
        pre.push(c);
        i += 1;
    }
    pre
}

/// `newPos` (`Steps.lean`): `pre[t]`, and past the end every position is kept. `pre` is never
/// empty, and `pre[n - 1] <= n - 1`, so the sum does not overflow; the other branches are not
/// reached.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn new_pos(pre: &Vec<usize>, t: usize) -> usize {
    let n = pre.len();
    if t < n {
        pre[t]
    } else if n == 0 {
        t
    } else {
        match pre[n - 1].checked_add(t - (n - 1)) {
            Some(v) => v,
            None => t,
        }
    }
}

/// The `jmpAct` table with its targets remapped by `new_pos`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn remap_tbl(pre: &Vec<usize>, tbl: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tbl.len(),
        decreases tbl.len() - i
    ))]
    while i < tbl.len() {
        out.push((tbl[i].0, new_pos(pre, tbl[i].1)));
        i += 1;
    }
    out
}

/// `remapInstr (newPos pre)` (`Steps.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn remap_instr(pre: &Vec<usize>, i: &Instr) -> Instr {
    match i {
        Instr::Jmp(t) => Instr::Jmp(new_pos(pre, *t)),
        Instr::JmpIfFalse(t) => Instr::JmpIfFalse(new_pos(pre, *t)),
        Instr::JmpIfTrue(t) => Instr::JmpIfTrue(new_pos(pre, *t)),
        Instr::JmpAct(v, tbl, d) => {
            Instr::JmpAct(clone_var(v), remap_tbl(pre, tbl), new_pos(pre, *d))
        }
        Instr::TryBeg(t) => Instr::TryBeg(new_pos(pre, *t)),
        _ => clone_instr(i),
    }
}

/// `dropNopJumps` (`Steps.lean`): every `jmp (pc + 1)` deleted, the targets remapped. One pass
/// counts the kept positions (`prefix_counts`), one pass copies the kept instructions remapped.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn drop_nop_jumps(cp: CompiledProg) -> CompiledProg {
    let CompiledProg { instrs, lits, nres } = cp;
    let pre = prefix_counts(&instrs);
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= instrs.len(),
        decreases instrs.len() - i
    ))]
    while i < instrs.len() {
        if !nop_at(&instrs, i) {
            out.push(remap_instr(&pre, &instrs[i]));
        }
        i += 1;
    }
    CompiledProg {
        instrs: out,
        lits,
        nres,
    }
}

/// `assembleProg` then the rest of `compileProg` (`Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_prog(ets: &Vec<EtsEntry>, nres: usize, c: &Code) -> Result<PProg, CompileErr> {
    match assemble(nres, c) {
        Ok(cp) => match prog_code(ets, cp) {
            Ok(cp) => {
                let cp = resolve_hints(ets, cp);
                let (prog, arena) = to_packed_prog(&cp);
                Ok(PProg { prog, arena, nres })
            }
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}
