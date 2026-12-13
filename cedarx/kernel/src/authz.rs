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

//! Authorization by the programs of a policy set: Cedar's `isAuthorized`
//! (`is_authorized`, the full program) and the decision alone (`decide`, the
//! decision program), as `compilePolicySet` (`spec/CedarcSpec/Exec/Authorizer.lean`)
//! compiles them. The full program leaves in result slot `i` the status of
//! policy `i`: 0 (not satisfied), 1 (satisfied) or the status of a Cedar error
//! (`exec::err_status`). The decision program has one result slot, 1 for allow.
//!
//! With templates ([`KLinks`]), the policy table lists the static policies, then
//! the links; the program decides on the static policies, `links::link_statuses`
//! gives the statuses of the links, and the decision combines both as
//! `combineDecision` (`spec/CedarxSpec/Exec/Authorizer.lean`).
//!
//! The output vectors are `&mut` parameters rather than fields of a returned
//! struct: the copies of a returned struct go through misaligned stack slots.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::exec::*;
#[cfg(verus_keep_ghost)]
use crate::links::links_wf;
use crate::links::{
    KLinkIndex, KLinks, VarKeys, link_holds_at, link_statuses, pair_hash, var_hash, var_keys,
};
use crate::mem::rd_u64;
use crate::prog::*;

/// The effect byte of a permit policy. Every other byte is a forbid.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const PERMIT: u8 = 0;

/// The effect byte of a forbid policy, as `cedarx` writes it.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const FORBID: u8 = 1;

/// The Cedar error of a status byte, if it is one (`err_status`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r is Some <==> 2 <= s <= 7
))]
#[inline(always)]
pub fn status_error(s: u8) -> Option<CedarError> {
    match s {
        2 => Some(CedarError::EntityDoesNotExist),
        3 => Some(CedarError::AttrDoesNotExist),
        4 => Some(CedarError::TagDoesNotExist),
        5 => Some(CedarError::TypeError),
        6 => Some(CedarError::ArithBoundsError),
        7 => Some(CedarError::ExtensionError),
        _ => None,
    }
}

/// The eight slots `i..i + 8` are below `n` and all zero. Most policies of a
/// request are not satisfied, so `is_authorized` skips them eight at a time
/// (one load) instead of reading each slot, and `links::statuses_end` skips
/// the slots of the links that do not hold.
#[cfg_attr(verus_keep_ghost, verus_spec(b =>
    requires i <= n,
    ensures b ==> i + 8 <= n,
))]
#[inline(always)]
pub fn zero8(res: &Vec<u8>, i: usize, n: usize) -> bool {
    n - i >= 8 && rd_u64(res, i) == 0
}

/// The scan of the result slots `res` of `is_authorized`, one per policy of
/// `effects`: a slot `1` is a satisfied permit or forbid (by its effect byte),
/// `0` an unsatisfied policy, and a Cedar error status an erroring one. A
/// function of its own so that the Aeneas translation has one copy of the
/// loop: inlined in `is_authorized`, it is repeated after each branch on the
/// templates. `#[inline(always)]` puts the loop back into each instance of
/// `is_authorized` in the Rust build; Aeneas ignores it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        res.len() == effects.len(), effects.len() <= u32::MAX,
        old(permits).len() == 0, old(forbids).len() == 0, old(erroring).len() == 0,
    ensures
        r matches Ok(allow) ==> allow == (final(forbids).len() == 0 && final(permits).len() > 0),
        forall|j: int| 0 <= j < final(permits).len() ==>
            #[trigger] final(permits)[j] < effects.len() && effects[final(permits)[j] as int] == PERMIT,
        forall|j: int| 0 <= j < final(forbids).len() ==>
            #[trigger] final(forbids)[j] < effects.len() && effects[final(forbids)[j] as int] != PERMIT,
        forall|j: int| 0 <= j < final(erroring).len() ==> (#[trigger] final(erroring)[j]).0 < effects.len(),
))]
#[inline(always)]
fn scan(
    effects: &Vec<u8>,
    res: &Vec<u8>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    let n = effects.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n == effects.len(), res.len() == n, n <= u32::MAX,
            forall|j: int| 0 <= j < permits.len() ==>
                #[trigger] permits[j] < effects.len() && effects[permits[j] as int] == PERMIT,
            forall|j: int| 0 <= j < forbids.len() ==>
                #[trigger] forbids[j] < effects.len() && effects[forbids[j] as int] != PERMIT,
            forall|j: int| 0 <= j < erroring.len() ==> (#[trigger] erroring[j]).0 < effects.len(),
        decreases n - i
    ))]
    while i < n {
        if zero8(res, i, n) {
            i += 8;
            continue;
        }
        let s = res[i];
        if s == 1 {
            if effects[i] == PERMIT {
                permits.push(i as u32);
            } else {
                forbids.push(i as u32);
            }
        } else if s != 0 {
            match status_error(s) {
                Some(e) => erroring.push((i as u32, e)),
                None => return Err(VmFailure::Fault),
            }
        }
        i += 1;
    }
    Ok(forbids.len() == 0 && permits.len() > 0)
}

/// Cedar's `isAuthorized` by the full program `p` and the links `lk` of a
/// policy set whose policies have the effects `effects`. On `Ok(allow)`,
/// `permits` and `forbids` hold the satisfied permit and forbid policies and
/// `erroring` the policies that raised a Cedar error, in policy order; the
/// determining policies are `permits` if `allow` and `forbids` otherwise.
/// `res` is scratch for the result slots and `tres` for those of a template's
/// block. The four vectors are cleared first. A VM failure is not a decision.
///
/// The links are the last `lk.links.len()` policies: `p` runs with one
/// result slot per static policy, then `link_statuses` appends the statuses of
/// the links. Without templates that appends nothing and is not called. `ix`
/// is the `link_index` of `lk`, or an index without buckets, with which
/// `link_statuses` tests every link.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p), links_wf(lk),
    ensures
        r matches Ok(allow) ==> allow == (final(forbids).len() == 0 && final(permits).len() > 0),
        forall|j: int| 0 <= j < final(permits).len() ==>
            #[trigger] final(permits)[j] < effects.len() && effects[final(permits)[j] as int] == PERMIT,
        forall|j: int| 0 <= j < final(forbids).len() ==>
            #[trigger] final(forbids)[j] < effects.len() && effects[final(forbids)[j] as int] != PERMIT,
        forall|j: int| 0 <= j < final(erroring).len() ==> (#[trigger] final(erroring)[j]).0 < effects.len(),
))]
pub fn is_authorized<E: Entities>(
    p: &Program,
    lk: &KLinks,
    ix: &KLinkIndex,
    effects: &Vec<u8>,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    res: &mut Vec<u8>,
    tres: &mut Vec<u8>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    permits.clear();
    forbids.clear();
    erroring.clear();
    let n = effects.len();
    if n > u32::MAX as usize {
        return Err(VmFailure::Fault);
    }
    let nl = lk.links.len();
    if nl > n {
        return Err(VmFailure::Fault);
    }
    exec_prog(p, n - nl, st, rq, wk, stack, refs, fields, vars, ents, res)?;
    if lk.templates.len() > 0 {
        link_statuses(
            lk, ix, st, rq, vars, ents, wk, stack, refs, fields, res, tres,
        )?;
    } else if nl > 0 {
        return Err(VmFailure::Fault);
    }
    scan(effects, res, permits, forbids, erroring)
}

/// `is_authorized` with the program run for at most `fuel` steps instead of `p.ops.len()`, as a
/// separate body so that `is_authorized` is unchanged. Cedar's `isAuthorized` by the full program `p` and the links `lk` of a
/// policy set whose policies have the effects `effects`. On `Ok(allow)`,
/// `permits` and `forbids` hold the satisfied permit and forbid policies and
/// `erroring` the policies that raised a Cedar error, in policy order; the
/// determining policies are `permits` if `allow` and `forbids` otherwise.
/// `res` is scratch for the result slots and `tres` for those of a template's
/// block. The four vectors are cleared first. A VM failure is not a decision.
///
/// The links are the last `lk.links.len()` policies: `p` runs with one
/// result slot per static policy, then `link_statuses` appends the statuses of
/// the links. Without templates that appends nothing and is not called. `ix`
/// is the `link_index` of `lk`, or an index without buckets, with which
/// `link_statuses` tests every link.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p), links_wf(lk),
    ensures
        r matches Ok(allow) ==> allow == (final(forbids).len() == 0 && final(permits).len() > 0),
        forall|j: int| 0 <= j < final(permits).len() ==>
            #[trigger] final(permits)[j] < effects.len() && effects[final(permits)[j] as int] == PERMIT,
        forall|j: int| 0 <= j < final(forbids).len() ==>
            #[trigger] final(forbids)[j] < effects.len() && effects[final(forbids)[j] as int] != PERMIT,
        forall|j: int| 0 <= j < final(erroring).len() ==> (#[trigger] final(erroring)[j]).0 < effects.len(),
))]
pub fn is_authorized_f<E: Entities>(
    p: &Program,
    fuel: usize,
    lk: &KLinks,
    ix: &KLinkIndex,
    effects: &Vec<u8>,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    res: &mut Vec<u8>,
    tres: &mut Vec<u8>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    permits.clear();
    forbids.clear();
    erroring.clear();
    let n = effects.len();
    if n > u32::MAX as usize {
        return Err(VmFailure::Fault);
    }
    let nl = lk.links.len();
    if nl > n {
        return Err(VmFailure::Fault);
    }
    exec_prog_f(
        p,
        fuel,
        n - nl,
        st,
        rq,
        wk,
        stack,
        refs,
        fields,
        vars,
        ents,
        res,
    )?;
    if lk.templates.len() > 0 {
        link_statuses(
            lk, ix, st, rq, vars, ents, wk, stack, refs, fields, res, tres,
        )?;
    } else if nl > 0 {
        return Err(VmFailure::Fault);
    }
    scan(effects, res, permits, forbids, erroring)
}

/// The programs of several full policy sets of one schema, for
/// [`is_authorized_many`].
pub trait Parts {
    /// The number of programs.
    fn count(&self) -> usize;
    /// Program `i`: its full program, its links, the index of its links and
    /// the effect bytes of its policies, as `is_authorized` takes them; `None`
    /// past the end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r matches Some((p, lk, _ix, _e)) ==> wf(p) && links_wf(lk)
    ))]
    fn part(&self, i: usize) -> Option<(&Program, &KLinks, &KLinkIndex, &Vec<u8>)>;
}

/// Append `off + k` to `dst` for each `k` of `src`, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires forall|j: int| 0 <= j < src.len() ==> off + #[trigger] src[j] <= u32::MAX,
    ensures final(dst).len() == old(dst).len() + src.len(),
))]
fn push_off(src: &Vec<u32>, off: u32, dst: &mut Vec<u32>) {
    let n = src.len();
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n, n == src.len(), dst.len() == old(dst).len() + j,
            forall|k: int| 0 <= k < src.len() ==> off + #[trigger] src[k] <= u32::MAX,
        decreases n - j
    ))]
    while j < n {
        dst.push(off + src[j]);
        j += 1;
    }
}

/// Append `(off + k, e)` to `dst` for each `(k, e)` of `src`, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires forall|j: int| 0 <= j < src.len() ==> off + (#[trigger] src[j]).0 <= u32::MAX,
    ensures final(dst).len() == old(dst).len() + src.len(),
))]
fn push_off_err(src: &Vec<(u32, CedarError)>, off: u32, dst: &mut Vec<(u32, CedarError)>) {
    let n = src.len();
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n, n == src.len(), dst.len() == old(dst).len() + j,
            forall|k: int| 0 <= k < src.len() ==> off + (#[trigger] src[k]).0 <= u32::MAX,
        decreases n - j
    ))]
    while j < n {
        let (k, e) = src[j];
        dst.push((off + k, e));
        j += 1;
    }
}

/// Run program `i` of `s` with `is_authorized` into the scratch vectors `pp`,
/// `pf` and `pe`, append their entries to `permits`, `forbids` and `erroring`
/// with their indices offset by `off`, and return the offset of the next
/// program, `off` plus the number of policies of program `i`. A missing
/// program, or a total number of policies above `u32::MAX`, is a fault. A
/// function of its own so that the loop of `is_authorized_many` has no
/// `match` and one exit by `?`, so that Aeneas does not copy code into branches.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires off <= u32::MAX,
    ensures r matches Ok(o) ==> off <= o <= u32::MAX,
))]
fn run_part<E: Entities, S: Parts>(
    s: &S,
    i: usize,
    off: usize,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    res: &mut Vec<u8>,
    tres: &mut Vec<u8>,
    pp: &mut Vec<u32>,
    pf: &mut Vec<u32>,
    pe: &mut Vec<(u32, CedarError)>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<usize, VmFailure> {
    match s.part(i) {
        Some((p, lk, ix, effects)) => {
            is_authorized(
                p, lk, ix, effects, st, rq, vars, ents, wk, stack, refs, fields, res, tres, pp, pf,
                pe,
            )?;
            let n = effects.len();
            if n > u32::MAX as usize - off {
                return Err(VmFailure::Fault);
            }
            let o = off as u32;
            push_off(pp, o, permits);
            push_off(pf, o, forbids);
            push_off_err(pe, o, erroring);
            Ok(off + n)
        }
        None => Err(VmFailure::Fault),
    }
}

/// Cedar's `isAuthorized` on the union of the policy sets of `s`:
/// `is_authorized` on each program, in order, on the same store, request and
/// scratch vectors. `permits`, `forbids` and `erroring` are cleared first,
/// then receive the entries of each program with its indices offset by the
/// number of policies of the programs before it, so that they are indices
/// into the concatenation of the policy tables. `pp`, `pf` and `pe` are
/// scratch for the vectors of one program. On `Ok(allow)`, allow iff no
/// program has a satisfied forbid and some program has a satisfied permit,
/// the combination of `Cedarc.Thm.isAuthorized_flatten`
/// (`spec/CedarcSpec/Thm/Union.lean`). A VM failure of one program is the
/// result, and so is a total number of policies above `u32::MAX` (a fault).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Ok(allow) ==> allow == (final(forbids).len() == 0 && final(permits).len() > 0),
))]
pub fn is_authorized_many<E: Entities, S: Parts>(
    s: &S,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    res: &mut Vec<u8>,
    tres: &mut Vec<u8>,
    pp: &mut Vec<u32>,
    pf: &mut Vec<u32>,
    pe: &mut Vec<(u32, CedarError)>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    permits.clear();
    forbids.clear();
    erroring.clear();
    let n = s.count();
    let mut i: usize = 0;
    let mut off: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, off <= u32::MAX,
        decreases n - i
    ))]
    loop {
        if i >= n {
            return Ok(forbids.len() == 0 && permits.len() > 0);
        }
        off = run_part(
            s, i, off, st, rq, vars, ents, wk, stack, refs, fields, res, tres, pp, pf, pe, permits,
            forbids, erroring,
        )?;
        i += 1;
    }
}

/// Is one of the links `list` of `lk` satisfied whose template has the effect
/// `PERMIT` (`permit`), or another effect (`!permit`)? A link is satisfied if
/// its slot tests hold (`link_holds_at`) and its template's block returns `1`.
/// The links are tried in order, and the search stops at the first satisfied
/// one. A block runs at most once: `seen[t]` is set after the block of `t`
/// returned another status, and the other links of `t` are then skipped.
/// `tres` holds the block's result slot. A failure of a block's run is the
/// result. An entry of `list` that is not a link is skipped.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires links_wf(lk), old(seen).len() == lk.templates.len(),
    ensures final(seen).len() == lk.templates.len(),
))]
fn sat_in<E: Entities>(
    lk: &KLinks,
    permit: bool,
    list: &Vec<usize>,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    vk: &VarKeys,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    seen: &mut Vec<u8>,
    tres: &mut Vec<u8>,
) -> Result<bool, VmFailure> {
    let n = list.len();
    let nl = lk.links.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n == list.len(), nl == lk.links.len(), seen.len() == lk.templates.len(),
            links_wf(lk),
        decreases n - i
    ))]
    loop {
        if i >= n {
            return Ok(false);
        }
        let k = list[i];
        if k < nl {
            let t = lk.links[k].tpl as usize;
            if seen[t] == 0
                && (lk.templates[t].effect == PERMIT) == permit
                && link_holds_at(st, rq, vars, ents, vk, lk, k)
            {
                exec_prog(
                    &lk.templates[t].prog,
                    1,
                    st,
                    rq,
                    wk,
                    stack,
                    refs,
                    fields,
                    vars,
                    ents,
                    tres,
                )?;
                if tres[0] == 1 {
                    return Ok(true);
                }
                seen[t] = 1;
            }
        }
        i += 1;
    }
}

/// Is a link satisfied whose template has the effect `PERMIT` (`permit`), or
/// another effect (`!permit`)? `hp` and `hr` are the `var_hash` of the
/// request's principal and resource. The search reads the links of `ix` that
/// can hold on the request (the bucket of `pair_hash(hp, hr)` in `ix.bb`, that
/// of `hp` in `ix.pb`, that of `hr` in `ix.rb`, and `ix.rest`; `KLinkIndex`)
/// with `sat_in`, and stops at the first satisfied link. `seen` is scratch
/// (one byte per template, shared by the four lists). An index with no bucket
/// is a fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires links_wf(lk),
))]
pub fn any_link_sat<E: Entities>(
    lk: &KLinks,
    ix: &KLinkIndex,
    permit: bool,
    hp: u64,
    hr: u64,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    seen: &mut Vec<u8>,
    tres: &mut Vec<u8>,
) -> Result<bool, VmFailure> {
    let nb = ix.bb.len();
    let np = ix.pb.len();
    let nr = ix.rb.len();
    if nb == 0 || np == 0 || nr == 0 {
        return Err(VmFailure::Fault);
    }
    seen.clear();
    seen.resize(lk.templates.len(), 0);
    let b2 = (pair_hash(hp, hr) % (nb as u64)) as usize;
    let bp = (hp % (np as u64)) as usize;
    let br = (hr % (nr as u64)) as usize;
    let vk = var_keys(st, rq, vars);
    if sat_in(
        lk, permit, &ix.bb[b2], st, rq, vars, ents, &vk, wk, stack, refs, fields, seen, tres,
    )? {
        Ok(true)
    } else if sat_in(
        lk, permit, &ix.pb[bp], st, rq, vars, ents, &vk, wk, stack, refs, fields, seen, tres,
    )? {
        Ok(true)
    } else if sat_in(
        lk, permit, &ix.rb[br], st, rq, vars, ents, &vk, wk, stack, refs, fields, seen, tres,
    )? {
        Ok(true)
    } else {
        sat_in(
            lk, permit, &ix.rest, st, rq, vars, ents, &vk, wk, stack, refs, fields, seen, tres,
        )
    }
}

/// Cedar's decision by the decision program `p` and the links `lk` of a
/// policy set: `true` for allow. `res` and `tres` are scratch for the result
/// slots.
///
/// With templates, `p` decides on the static policies, and the decision is
/// that of `combineDecision` (`docs/DESIGN.md` §9): if `p` allows, allow iff
/// no forbid link is satisfied; if it denies, allow iff a permit link is
/// satisfied, no forbid link is, and the forbids program (`KLinks::forbids`:
/// is a static forbid satisfied?) denies. Each of the three is computed only
/// if the decision still depends on it, in that order, and each search of the
/// links stops at the first satisfied one (`any_link_sat`), as in `decideP`.
/// `ix` is the `link_index` of `lk`: the searches read only the links that can
/// hold on the request.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires wf(p), links_wf(lk),
))]
pub fn decide<E: Entities>(
    p: &Program,
    lk: &KLinks,
    ix: &KLinkIndex,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    wk: &mut Vec<u8>,
    stack: &mut Vec<Cell>,
    refs: &mut Vec<u32>,
    fields: &mut Vec<(u32, u32)>,
    res: &mut Vec<u8>,
    tres: &mut Vec<u8>,
) -> Result<bool, VmFailure> {
    exec_prog(p, 1, st, rq, wk, stack, refs, fields, vars, ents, res)?;
    let allow = res[0] == 1;
    if lk.templates.len() == 0 {
        return Ok(allow);
    }
    let hp = var_hash(st, rq, vars.principal);
    let hr = var_hash(st, rq, vars.resource);
    if allow {
        let forbid = any_link_sat(
            lk, ix, false, hp, hr, st, rq, vars, ents, wk, stack, refs, fields, res, tres,
        )?;
        Ok(!forbid)
    } else if !any_link_sat(
        lk, ix, true, hp, hr, st, rq, vars, ents, wk, stack, refs, fields, res, tres,
    )? {
        Ok(false)
    } else if any_link_sat(
        lk, ix, false, hp, hr, st, rq, vars, ents, wk, stack, refs, fields, res, tres,
    )? {
        Ok(false)
    } else {
        match &lk.forbids {
            Some(f) => {
                exec_prog(f, 1, st, rq, wk, stack, refs, fields, vars, ents, tres)?;
                Ok(tres[0] != 1)
            }
            None => Err(VmFailure::Fault),
        }
    }
}
