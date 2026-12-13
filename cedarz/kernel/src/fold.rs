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

//! An operator on literal cells (`fold` in `VM.lean`: `evalOp Map.empty`),
//! with the kernel's own code for each operator, and the literal cases of
//! `mkset_` and `mkrec_` (the kernel's `op_mkset`, `op_mkrec`).

use std::vec::Vec;

use cedarx_kernel::exec::{
    Stop, add_or, bool_res, cbool, cell_eq, cint, cmps, cnum, date_or, int1, ints, mul_or, neg_or,
    num1, nums, op_contains, op_contains_set, op_get_attr, op_has_attr, op_in, op_ip_range,
    op_mkrec, op_mkset, op_tag, sub_or, val_of,
};
use cedarx_kernel::ext::{MS_PER_DAY, ip_is_loopback, ip_is_multicast, time_of_day, wildcard};
use cedarx_kernel::{
    CedarError, Cell, Entities, MkRec, TAG_DEC, TAG_DT, TAG_DUR, TAG_INT, TAG_IP, TAG_SET, TAG_STR,
    TAG_UID, VmFailure, bytes_eq, count, ip_fields, str_view, uid_ty,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::term::{Mem, SOp};

/// The store of a fold: no entity (`evalOp Map.empty`). The VM answers the
/// reads of an entity from the partial store before it folds.
pub struct NoEntities {}

impl Entities for NoEntities {
    fn entity(&self, _a: u32, _s: &Vec<u8>, _o: usize, _n: usize) -> Option<u32> {
        None
    }
    fn attrs(&self, _id: u32) -> u32 {
        0
    }
    fn tags(&self, _id: u32) -> u32 {
        0
    }
    fn is_ancestor(&self, _id: u32, _s: &Vec<u8>, _o: usize, _n: usize) -> bool {
        false
    }
    fn large(&self) -> bool {
        false
    }
}

/// The result of an operator on literal cells.
#[derive(Clone, Copy)]
pub enum Folded {
    Val(Cell),
    /// A Cedar error other than `typeError`.
    Err(CedarError),
    /// A wrong operand (an operand tag, or Cedar's `typeError`), which a
    /// well-typed input never causes.
    Fault,
    /// The working arena is full.
    Oom,
}

pub fn of_stop(e: Stop) -> Folded {
    match e {
        Stop::Cedar(CedarError::TypeError) => Folded::Fault,
        Stop::Cedar(e) => Folded::Err(e),
        Stop::Vm(VmFailure::OutOfMemory) => Folded::Oom,
        Stop::Vm(_) => Folded::Fault,
    }
}

pub fn of_cell(r: Result<Cell, Stop>) -> Folded {
    match r {
        Ok(c) => Folded::Val(c),
        Err(e) => of_stop(e),
    }
}

fn one_int(cs: &Vec<Cell>) -> Result<i64, Stop> {
    if cs.len() == 1 {
        int1(cs[0])
    } else {
        Err(Stop::Vm(VmFailure::Fault))
    }
}

/// The operand of a one-operand number operator, of tag `t`.
fn one_num(cs: &Vec<Cell>, t: u8) -> Result<i64, Stop> {
    if cs.len() == 1 {
        num1(cs[0], t)
    } else {
        Err(Stop::Vm(VmFailure::Fault))
    }
}

/// The operands of a two-operand number operator: of tags `t1` and `t2`
/// (`k` = 0), integers (`k` = 1), or those of `<` and `<=` (`k` = 2).
fn two_nums(cs: &Vec<Cell>, k: u8, t1: u8, t2: u8) -> Result<(i64, i64), Stop> {
    if cs.len() == 2 {
        if k == 0 {
            nums(cs[0], cs[1], t1, t2)
        } else if k == 1 {
            ints(cs[0], cs[1])
        } else {
            cmps(cs[0], cs[1])
        }
    } else {
        Err(Stop::Vm(VmFailure::Fault))
    }
}

/// A comparison: `<` (0), `<=` (1), `>` (2), `>=` (3), on the operands of
/// `two_nums(cs, k, TAG_DEC, TAG_DEC)`.
fn cmp_nums(cs: &Vec<Cell>, k: u8, c: u8) -> Folded {
    match two_nums(cs, k, TAG_DEC, TAG_DEC) {
        Ok((i, j)) => {
            if c == 0 {
                Folded::Val(cbool(i < j))
            } else if c == 1 {
                Folded::Val(cbool(i <= j))
            } else if c == 2 {
                Folded::Val(cbool(i > j))
            } else {
                Folded::Val(cbool(i >= j))
            }
        }
        Err(e) => of_stop(e),
    }
}

/// An integer operator: `+` (0), `-` (1), `*` (2).
fn arith(cs: &Vec<Cell>, k: u8) -> Folded {
    match two_nums(cs, 1, TAG_INT, TAG_INT) {
        Ok((i, j)) => {
            if k == 0 {
                of_cell(add_or(i, j, TAG_INT, CedarError::ArithBoundsError))
            } else if k == 1 {
                of_cell(sub_or(i, j, TAG_INT, CedarError::ArithBoundsError))
            } else {
                of_cell(mul_or(i, j))
            }
        }
        Err(e) => of_stop(e),
    }
}

/// `offset` (`since` false) or `durationSince` (`since` true).
fn dt_arith(cs: &Vec<Cell>, since: bool) -> Folded {
    if since {
        match two_nums(cs, 0, TAG_DT, TAG_DT) {
            Ok((i, j)) => of_cell(sub_or(i, j, TAG_DUR, CedarError::ExtensionError)),
            Err(e) => of_stop(e),
        }
    } else {
        match two_nums(cs, 0, TAG_DT, TAG_DUR) {
            Ok((i, j)) => of_cell(add_or(i, j, TAG_DT, CedarError::ExtensionError)),
            Err(e) => of_stop(e),
        }
    }
}

/// A duration conversion: `v / d`, an integer.
#[cfg_attr(verus_keep_ghost, verus_spec(requires d > 0))]
fn dur(cs: &Vec<Cell>, d: i64) -> Folded {
    match one_num(cs, TAG_DUR) {
        Ok(v) => Folded::Val(cint(v / d)),
        Err(e) => of_stop(e),
    }
}

/// An IP test: v4 (0), v6 (1), loopback (2), multicast (3).
fn ip_test(m: Mem, wk: &Vec<u8>, cs: &Vec<Cell>, k: u8) -> Folded {
    if cs.len() != 1 {
        Folded::Fault
    } else {
        match val_of(m.st, m.rq, m.li, wk, cs[0], TAG_IP) {
            Ok((s, o)) => {
                let f = ip_fields(s, o);
                let b = if k == 0 {
                    !f.0
                } else if k == 1 {
                    f.0
                } else if k == 2 {
                    ip_is_loopback(f)
                } else {
                    ip_is_multicast(f)
                };
                Folded::Val(cbool(b))
            }
            Err(e) => of_stop(e),
        }
    }
}

fn is_empty(m: Mem, wk: &Vec<u8>, cs: &Vec<Cell>) -> Folded {
    if cs.len() != 1 {
        Folded::Fault
    } else {
        match val_of(m.st, m.rq, m.li, wk, cs[0], TAG_SET) {
            Ok((s, o)) => Folded::Val(cbool(count(s, o) == 0)),
            Err(e) => of_stop(e),
        }
    }
}

fn is_type(m: Mem, wk: &Vec<u8>, cs: &Vec<Cell>, ety: &Vec<u8>) -> Folded {
    if cs.len() != 1 {
        Folded::Fault
    } else {
        match val_of(m.st, m.rq, m.li, wk, cs[0], TAG_UID) {
            Ok((s, o)) => {
                let (q, n) = uid_ty(s, o);
                Folded::Val(cbool(n == ety.len() && bytes_eq(s, q, ety, 0, n)))
            }
            Err(e) => of_stop(e),
        }
    }
}

fn like(m: Mem, wk: &Vec<u8>, cs: &Vec<Cell>, p: &Vec<cedarx_kernel::PatElem>) -> Folded {
    if cs.len() != 1 {
        Folded::Fault
    } else {
        match val_of(m.st, m.rq, m.li, wk, cs[0], TAG_STR) {
            Ok((s, o)) => {
                let (q, n) = str_view(s, o);
                Folded::Val(cbool(wildcard(s, q, n, p)))
            }
            Err(e) => of_stop(e),
        }
    }
}

/// `isInRange` on the target and the ranges: at least one range, as Cedar's
/// `isInRange` takes two operands; fewer is a type error.
fn ip_range(m: Mem, wk: &Vec<u8>, cs: &Vec<Cell>, n: u32) -> Folded {
    if cs.len() != n as usize || cs.len() < 2 {
        Folded::Fault
    } else {
        of_cell(bool_res(op_ip_range(m.st, m.rq, m.li, wk, cs, 0, cs.len())))
    }
}

fn exists(cs: &Vec<Cell>) -> Folded {
    if cs.len() == 1 && cs[0].tag == TAG_UID {
        Folded::Val(cbool(false))
    } else {
        Folded::Fault
    }
}

/// The operator `o` on the literal cells `cs`, operands in evaluation order.
pub fn fold(m: Mem, wk: &Vec<u8>, o: &SOp, cs: &Vec<Cell>) -> Folded {
    let ne = NoEntities {};
    let n = cs.len();
    match o {
        SOp::Not => {
            if n == 1 && cs[0].tag == cedarx_kernel::TAG_BOOL {
                Folded::Val(cbool(cs[0].pay == 0))
            } else {
                Folded::Fault
            }
        }
        SOp::Neg => match one_int(cs) {
            Ok(v) => of_cell(neg_or(v)),
            Err(e) => of_stop(e),
        },
        SOp::IsEmpty => is_empty(m, wk, cs),
        SOp::IsType(ety) => is_type(m, wk, cs, ety),
        SOp::Like(p) => like(m, wk, cs, p),
        SOp::Eq => {
            if n == 2 {
                Folded::Val(cbool(cell_eq(m.st, m.rq, m.li, wk, cs[0], cs[1])))
            } else {
                Folded::Fault
            }
        }
        SOp::Lt => cmp_nums(cs, 2, 0),
        SOp::Le => cmp_nums(cs, 2, 1),
        SOp::DecLt => cmp_nums(cs, 0, 0),
        SOp::DecLe => cmp_nums(cs, 0, 1),
        SOp::DecGt => cmp_nums(cs, 0, 2),
        SOp::DecGe => cmp_nums(cs, 0, 3),
        SOp::Add => arith(cs, 0),
        SOp::Sub => arith(cs, 1),
        SOp::Mul => arith(cs, 2),
        SOp::DtOffset => dt_arith(cs, false),
        SOp::DtSince => dt_arith(cs, true),
        SOp::DurMs => match one_num(cs, TAG_DUR) {
            Ok(v) => Folded::Val(cint(v)),
            Err(e) => of_stop(e),
        },
        SOp::DurSecs => dur(cs, 1000),
        SOp::DurMins => dur(cs, 60_000),
        SOp::DurHours => dur(cs, 3_600_000),
        SOp::DurDays => dur(cs, MS_PER_DAY),
        SOp::DtTime => match one_num(cs, TAG_DT) {
            Ok(v) => Folded::Val(cnum(TAG_DUR, time_of_day(v))),
            Err(e) => of_stop(e),
        },
        SOp::DtDate => match one_num(cs, TAG_DT) {
            Ok(v) => of_cell(date_or(v)),
            Err(e) => of_stop(e),
        },
        SOp::IpV4 => ip_test(m, wk, cs, 0),
        SOp::IpV6 => ip_test(m, wk, cs, 1),
        SOp::IpLoopback => ip_test(m, wk, cs, 2),
        SOp::IpMulticast => ip_test(m, wk, cs, 3),
        SOp::IpRange(k) => ip_range(m, wk, cs, *k),
        SOp::In => {
            if n == 2 {
                of_cell(bool_res(op_in(m.st, m.rq, m.li, wk, &ne, cs[0], cs[1])))
            } else {
                Folded::Fault
            }
        }
        SOp::Contains => {
            if n == 2 {
                of_cell(bool_res(op_contains(m.st, m.rq, m.li, wk, cs[0], cs[1])))
            } else {
                Folded::Fault
            }
        }
        SOp::ContainsAll | SOp::ContainsAny => {
            let all = match o {
                SOp::ContainsAll => true,
                _ => false,
            };
            if n == 2 {
                of_cell(bool_res(op_contains_set(
                    m.st, m.rq, m.li, wk, cs[0], cs[1], all,
                )))
            } else {
                Folded::Fault
            }
        }
        SOp::HasTag | SOp::GetTag => {
            let get = match o {
                SOp::GetTag => true,
                _ => false,
            };
            if n == 2 {
                of_cell(op_tag(m.st, m.rq, m.li, wk, &ne, cs[0], cs[1], get))
            } else {
                Folded::Fault
            }
        }
        SOp::GetAttr(a) => {
            if n == 1 {
                of_cell(op_get_attr(m.st, m.rq, m.li, wk, &ne, cs[0], a, u32::MAX))
            } else {
                Folded::Fault
            }
        }
        SOp::HasAttr(a) => {
            if n == 1 {
                of_cell(bool_res(op_has_attr(m.st, m.rq, m.li, wk, &ne, cs[0], a)))
            } else {
                Folded::Fault
            }
        }
        SOp::Exists => exists(cs),
    }
}

/// `mkset_` on literal cells: the set of their values, written to `wk`.
pub fn build_set(m: Mem, wk: &mut Vec<u8>, cs: &Vec<Cell>) -> Folded {
    let mut refs: Vec<u32> = Vec::new();
    of_cell(op_mkset(m.st, m.rq, m.li, wk, cs, 0, cs.len(), &mut refs))
}

/// `MkRec`'s precondition in the kernel (`mkrec_wf`), checked.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == cedarx_kernel::prog::mkrec_wf(*mr)))]
pub fn mkrec_ok(mr: &MkRec) -> bool {
    mr.keys.len() == mr.idx.len() && idx_below(mr)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == forall|j: int| 0 <= j < mr.idx.len() ==> #[trigger] mr.idx[j] < mr.n
))]
fn idx_below(mr: &MkRec) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= mr.idx.len(), forall|j: int| 0 <= j < i ==> #[trigger] mr.idx[j] < mr.n,
        decreases mr.idx.len() - i
    ))]
    while i < mr.idx.len() {
        if mr.idx[i] >= mr.n {
            return false;
        }
        i += 1;
    }
    true
}

/// `mkrec_` on literal cells (`cs`, the `n` operands): the record of the
/// kept fields, written to `wk`. Needs [`mkrec_ok`].
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires cedarx_kernel::prog::mkrec_wf(*mr), mr.n == cs.len()
))]
pub fn build_record(wk: &mut Vec<u8>, cs: &Vec<Cell>, mr: &MkRec) -> Folded {
    let mut fields: Vec<(u32, u32)> = Vec::new();
    of_cell(op_mkrec(wk, cs, 0, cs.len(), mr, &mut fields))
}
