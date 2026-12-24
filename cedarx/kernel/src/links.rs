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

//! The templates and the links of a policy set (the links section of the
//! compiled policy set, `Wire.encodeLinks` in `spec/CedarxSpec/Exec/Wire.lean`), and
//! their statuses on a request.
//!
//! A template is compiled to one block (`Cedarc.templateBlock` in
//! `spec/CedarcSpec/Exec/Authorizer.lean`): the program of the template with
//! its slot tests replaced by `true`, with one result slot. A link of the
//! template holds on a request if the template's slot tests hold for the
//! link's UIDs: `principal == u` (`TEST_EQ`), `principal in u` (`TEST_IN`), the
//! same for the resource, and nothing for a scope without a slot
//! (`TEST_NONE`). The status of a link is the status of its template's block
//! if the link holds, and 0 otherwise (`linkHolds`, `templateStatuses`,
//! `linkStatuses` in `spec/CedarxSpec/Exec/Authorizer.lean`). A block runs at
//! most once per request, and only if some link of its template holds.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::authz::zero8;
use crate::exec::{Entities, Vars, VmFailure, exec_prog};
use crate::mem::*;
#[cfg(verus_keep_ghost)]
use crate::prog::wf;
use crate::prog::{Cell, Program};

/// The slot test of a scope without a slot.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TEST_NONE: u8 = 0;

/// The slot test `== ?slot`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TEST_EQ: u8 = 1;

/// The slot test `in ?slot` (also the `in` of `is E in ?slot`, whose `is E`
/// is in the block).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TEST_IN: u8 = 2;

/// A compiled template (`PTemplate`).
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct KTemplate {
    /// The id bytes of the template (UTF-8).
    pub id: Vec<u8>,
    /// `PERMIT` (0) or `FORBID` (1).
    pub effect: u8,
    /// The slot test of the principal scope: `TEST_NONE`, `TEST_EQ` or
    /// `TEST_IN`.
    pub ptest: u8,
    /// The slot test of the resource scope.
    pub rtest: u8,
    /// The block, with one result slot.
    pub prog: Program,
}

/// A link (`PLink`): its template and the UID of each slot test of the
/// template that is not `TEST_NONE`. The UIDs are values in the layout of the
/// arena (`mem.rs`: tag `TAG_UID`, `[u32 tlen][type][u32 elen][eid]`, the type
/// as `encName`), one after the other in `uids`; `principal` and `resource`
/// are the offsets of the principal's and the resource's (0 for a scope
/// without a slot). The id of the link is in the policy table of the compiled policy set.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct KLink {
    /// The index of the template in [`KLinks::templates`].
    pub tpl: u32,
    pub uids: Vec<u8>,
    pub principal: usize,
    pub resource: usize,
}

/// The links section of a compiled policy set. Without templates (no links section)
/// every vector is empty and `forbids` is `None`.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct KLinks {
    /// The links digest: the SHA-256 of `Wire.linksDigestInput` of the links of
    /// the compiler's input (`HASH_LEN` bytes), empty without templates. The
    /// kernel does not read it.
    pub digest: Vec<u8>,
    pub templates: Vec<KTemplate>,
    /// The links, in the order of their entries in the policy table, which are
    /// its last entries.
    pub links: Vec<KLink>,
    /// On the decision kind, the program of the static forbid policies as
    /// permits: its one result slot is 1 iff a static forbid policy is
    /// satisfied. `None` on the full kind.
    pub forbids: Option<Program>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Every program of `l` is checked, and every link's template is in `l`.
pub open spec fn links_wf(l: &KLinks) -> bool {
    &&& forall|i: int| 0 <= i < l.templates.len() ==> wf(&(#[trigger] l.templates[i]).prog)
    &&& (l.forbids matches Some(f) ==> wf(&f))
    &&& forall|k: int| 0 <= k < l.links.len() ==> (#[trigger] l.links[k]).tpl < l.templates.len()
}

}

/// No template and no link: the links of a compiled policy set without the links
/// section. Allocates nothing.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures links_wf(&r), r.templates.len() == 0, r.links.len() == 0
))]
pub fn no_links() -> KLinks {
    KLinks {
        digest: Vec::new(),
        templates: Vec::new(),
        links: Vec::new(),
        forbids: None,
    }
}

/// The type and id lengths of the request's principal (`ptl`, `pel`) and
/// resource (`rtl`, `rel`): the two `u32` that `mem::uid_key` reads, read once
/// per request for the slot tests of all links. They are kept as `u32`, not
/// as the key length, so that LLVM still sees that a key length is at least 8
/// and below `2^34` where it is passed to `find` and `words_eq`; without that,
/// both are compiled with extra checks and the interpreter loop changes too.
#[derive(Clone, Copy)]
pub struct VarKeys {
    pub ptl: u32,
    pub pel: u32,
    pub rtl: u32,
    pub rel: u32,
}

/// The two lengths `mem::uid_key` reads for the UID at `o`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o < SEG_MAX
))]
#[inline(always)]
fn uid_lens(s: &Vec<u8>, o: usize) -> (u32, u32) {
    proof! { lemma_seg_max(); }
    let tl = rd_u32(s, o + 1);
    let el = rd_u32(s, o + 5 + tl as usize);
    (tl, el)
}

/// The `VarKeys` of the request of `vars`.
pub fn var_keys(st: &Vec<u8>, rq: &Vec<u8>, vars: &Vars) -> VarKeys {
    let e: Vec<u8> = Vec::new();
    let (ptl, pel) = uid_lens(seg(st, rq, &e, &e, vars.principal), off(vars.principal));
    let (rtl, rel) = uid_lens(seg(st, rq, &e, &e, vars.resource), off(vars.resource));
    VarKeys { ptl, pel, rtl, rel }
}

/// The key spans `(k1, n1)` of `s1` and `(k2, n2)` of `s2` hold the same
/// bytes: `mem::uid_eq` after its two `uid_key`.
#[inline(always)]
fn key_eq(s1: &Vec<u8>, k1: usize, n1: usize, s2: &Vec<u8>, k2: usize, n2: usize) -> bool {
    n1 == n2 && bytes_eq(s1, k1, s2, k2, n1)
}

/// The slot test `test` on the request variable at address `a`, whose type
/// and id lengths are `tl` and `el`, and the UID at offset `o` of `uids`: `==` is
/// `mem::uid_eq`, `in` is equality or the UID is an ancestor of the
/// variable's entity, as `exec::op_in` does on two UIDs (`SlotTest.holds`,
/// `Store.memUid`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures test == TEST_NONE ==> r
))]
#[inline(always)]
fn test_holds<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    ents: &E,
    a: u32,
    tl: u32,
    el: u32,
    test: u8,
    uids: &Vec<u8>,
    o: usize,
) -> bool {
    if test == TEST_NONE {
        return true;
    }
    if o >= SEG_MAX {
        return false;
    }
    // The request variables are in the request segment; the two empty
    // segments are those of the literals and the working arena, which hold no
    // request variable.
    let e: Vec<u8> = Vec::new();
    let s = seg(st, rq, &e, &e, a);
    proof! { lemma_seg_max(); }
    let k1 = off(a) + 1;
    let n1 = 8 + tl as usize + el as usize;
    let (k2, n2) = uid_key(uids, o);
    if key_eq(s, k1, n1, uids, k2, n2) {
        return true;
    }
    if test == TEST_EQ {
        return false;
    }
    match ents.entity(a, s, k1, n1) {
        Some(id) => ents.is_ancestor(id, uids, k2, n2),
        None => false,
    }
}

/// `link_holds` with the lengths `vk` of the request's variables.
#[inline(always)]
pub fn link_holds_key<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    vk: &VarKeys,
    t: &KTemplate,
    l: &KLink,
) -> bool {
    test_holds(
        st,
        rq,
        ents,
        vars.principal,
        vk.ptl,
        vk.pel,
        t.ptest,
        &l.uids,
        l.principal,
    ) && test_holds(
        st,
        rq,
        ents,
        vars.resource,
        vk.rtl,
        vk.rel,
        t.rtest,
        &l.uids,
        l.resource,
    )
}

/// The slot tests of the template `t` hold for the link `l` on the request of
/// `vars` (`linkHolds`).
pub fn link_holds<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    t: &KTemplate,
    l: &KLink,
) -> bool {
    let vk = var_keys(st, rq, vars);
    link_holds_key(st, rq, vars, ents, &vk, t, l)
}

/// `link_holds_key` for the link at index `k` of `lk` and its template. A
/// function of its own because Aeneas does not translate the two shared
/// borrows of `lk` inside the loop of `link_statuses` ("Could not match the
/// contexts"). The sets of links are named `lk`, not `links`: in the Lean
/// translation a local `links` hides the namespace `links` of this module.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires links_wf(lk), k < lk.links.len()
))]
#[inline(always)]
pub fn link_holds_at<E: Entities>(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    vk: &VarKeys,
    lk: &KLinks,
    k: usize,
) -> bool {
    let l = &lk.links[k];
    link_holds_key(st, rq, vars, ents, vk, &lk.templates[l.tpl as usize], l)
}

/// Set the slots of the links of `list` that hold on the request (at `ns + k`
/// for the link `k`) and of their templates (at `base + t`) to 1: the first
/// pass of `link_statuses` on the entries of `list`. An entry that is not a
/// link is skipped.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires links_wf(lk), base == ns + lk.links.len(),
        old(res).len() == base + lk.templates.len(),
    ensures final(res).len() == old(res).len(),
))]
#[inline(always)]
fn mark_list<E: Entities>(
    lk: &KLinks,
    list: &Vec<usize>,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    vk: &VarKeys,
    res: &mut Vec<u8>,
    ns: usize,
    base: usize,
) {
    let n = list.len();
    let nl = lk.links.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, n == list.len(), nl == lk.links.len(), base == ns + nl,
            res.len() == base + lk.templates.len(), links_wf(lk),
        decreases n - i
    ))]
    while i < n {
        let k = list[i];
        if k < nl {
            let t = lk.links[k].tpl as usize;
            if link_holds_at(st, rq, vars, ents, vk, lk, k) {
                res[ns + k] = 1;
                res[base + t] = 1;
            }
        }
        i += 1;
    }
}

/// `mark_list` on the lists of `ix` that hold the links that can hold on the
/// request (`authz::any_link_sat`): the bucket of the `pair_hash` of the
/// `var_hash` of the principal and the resource in `ix.bb`, that of the
/// principal's in `ix.pb`, that of the resource's in `ix.rb`, and `ix.rest`.
/// An index with no bucket is a fault.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires links_wf(lk), base == ns + lk.links.len(),
        old(res).len() == base + lk.templates.len(),
    ensures final(res).len() == old(res).len(),
))]
#[inline(always)]
fn mark_index<E: Entities>(
    lk: &KLinks,
    ix: &KLinkIndex,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    vars: &Vars,
    ents: &E,
    vk: &VarKeys,
    res: &mut Vec<u8>,
    ns: usize,
    base: usize,
) -> Result<(), VmFailure> {
    let nb = ix.bb.len();
    let np = ix.pb.len();
    let nr = ix.rb.len();
    if nb == 0 || np == 0 || nr == 0 {
        return Err(VmFailure::Fault);
    }
    let hp = var_hash(st, rq, vars.principal);
    let hr = var_hash(st, rq, vars.resource);
    let b2 = (pair_hash(hp, hr) % (nb as u64)) as usize;
    let bp = (hp % (np as u64)) as usize;
    let br = (hr % (nr as u64)) as usize;
    mark_list(lk, &ix.bb[b2], st, rq, vars, ents, vk, res, ns, base);
    mark_list(lk, &ix.pb[bp], st, rq, vars, ents, vk, res, ns, base);
    mark_list(lk, &ix.rb[br], st, rq, vars, ents, vk, res, ns, base);
    mark_list(lk, &ix.rest, st, rq, vars, ents, vk, res, ns, base);
    Ok(())
}

/// The second and third passes of `link_statuses`, after the first set the
/// slot `ns + k` of each link `k` that holds and the slot `base + t` of each
/// template `t` that one of them has: each block of a set template slot runs
/// once into `tres` and its status goes into the slot; then each link that
/// holds gets its template's status, and the template slots are dropped.
/// Most links do not hold, so the third pass skips their slots eight at a
/// time, as `authz::scan` does.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires links_wf(lk), nl == lk.links.len(), nt == lk.templates.len(), base == ns + nl,
        old(res).len() == base + nt,
    ensures r is Ok ==> final(res).len() == base,
))]
#[inline(always)]
fn statuses_end<E: Entities>(
    lk: &KLinks,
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
    ns: usize,
    nl: usize,
    nt: usize,
    base: usize,
) -> Result<(), VmFailure> {
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= nt, nl == lk.links.len(), nt == lk.templates.len(), base == ns + nl,
            res.len() == base + nt, links_wf(lk),
        decreases nt - t
    ))]
    while t < nt {
        if res[base + t] == 1 {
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
            res[base + t] = tres[0];
        }
        t += 1;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= nl, nl == lk.links.len(), nt == lk.templates.len(), base == ns + nl,
            res.len() == base + nt, links_wf(lk),
        decreases nl - k
    ))]
    while k < nl {
        if zero8(res, ns + k, base) {
            k += 8;
            continue;
        }
        if res[ns + k] == 1 {
            res[ns + k] = res[base + lk.links[k].tpl as usize];
        }
        k += 1;
    }
    res.truncate(base);
    Ok(())
}

/// Append the status of each link to `res`, in the order of `links.links`.
/// First, for each link, whether it holds (at the link's position after the
/// old end of `res`) and whether its template is needed (after those); then
/// each needed block runs once, in the order of the templates, into `tres`;
/// then a link that holds gets its template's status. A failure of a block's
/// run is the result, as in `templateStatuses`.
///
/// With an index `ix` that has buckets (`link_index` of `lk`, which
/// `PolicySet::from_bytes_with` builds), the first pass tests only the
/// links of the request's buckets and `ix.rest`, as `authz::any_link_sat`
/// reads them; a link outside them does not hold and keeps status 0. With an
/// index without buckets (`PolicySet::from_bytes`) it tests every link.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires links_wf(lk),
    ensures r is Ok ==> final(res).len() == old(res).len() + lk.links.len(),
))]
pub fn link_statuses<E: Entities>(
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
) -> Result<(), VmFailure> {
    let ns = res.len();
    let nl = lk.links.len();
    let nt = lk.templates.len();
    if nt > usize::MAX - ns || nl > usize::MAX - ns - nt {
        return Err(VmFailure::Fault);
    }
    let base = ns + nl;
    res.resize(base + nt, 0);
    let vk = var_keys(st, rq, vars);
    let nb = ix.bb.len();
    if nb == 0 {
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= nl, nl == lk.links.len(), nt == lk.templates.len(), base == ns + nl,
                res.len() == base + nt, links_wf(lk),
            decreases nl - k
        ))]
        while k < nl {
            let t = lk.links[k].tpl as usize;
            if link_holds_at(st, rq, vars, ents, &vk, lk, k) {
                res[ns + k] = 1;
                res[base + t] = 1;
            }
            k += 1;
        }
    } else {
        mark_index(lk, ix, st, rq, vars, ents, &vk, res, ns, base)?;
    }
    statuses_end(
        lk, st, rq, vars, ents, wk, stack, refs, fields, res, tres, ns, nl, nt, base,
    )
}

/// The modulus of `uid_hash`, the largest prime below `2^32`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const HASH_MOD: u64 = 4294967291;

/// A hash of the UID at offset `o` of `s`: of the first and the last 8 of the
/// bytes that `mem::uid_eq` compares (`uid_key`: the type length and the start
/// of the type, and the end of the entity id), each read as a `u64`; 0 if they
/// are not in `s`, and the length if it is below 8, which `uid_key` does not
/// return. Two UIDs that `uid_eq` finds equal have the same hash, which is all
/// [`KLinkIndex`] relies on. UIDs that differ only in the other bytes share a
/// bucket, which costs time, not correctness. Not inlined: inlined into
/// `link_statuses`, it made the loop over all links (the path of
/// `PolicySet::from_bytes`) 2 to 5% slower.
#[inline(never)]
pub fn uid_hash(s: &Vec<u8>, o: usize) -> u64 {
    if o >= SEG_MAX {
        return 0;
    }
    let (p, n) = uid_key(s, o);
    if n > s.len() || p > s.len() - n {
        return 0;
    }
    if n < 8 {
        return n as u64;
    }
    let a = rd_u64(s, p) % HASH_MOD;
    let b = rd_u64(s, p + n - 8) % HASH_MOD;
    (a * 2654435761 + b) % HASH_MOD
}

/// `uid_hash` of the request variable at address `a`, which `test_holds`
/// compares with the UIDs of the links.
pub fn var_hash(st: &Vec<u8>, rq: &Vec<u8>, a: u32) -> u64 {
    let e: Vec<u8> = Vec::new();
    let s = seg(st, rq, &e, &e, a);
    uid_hash(s, off(a))
}

/// The hash of a pair of hashes, for a link with two `==` tests.
pub fn pair_hash(hp: u64, hr: u64) -> u64 {
    ((hp % HASH_MOD) * 31 + hr % HASH_MOD) % HASH_MOD
}

/// The links of a set, grouped so that a search for a link that holds on a
/// request reads only the links that can hold. With `hp` and `hr` the
/// `uid_hash` of the UIDs of a link's principal and resource slots: a link
/// whose template tests `principal == ?slot` and `resource == ?slot` is in
/// `bb[pair_hash(hp, hr) % bb.len()]`; one that tests `principal == ?slot`
/// only is in `pb[hp % pb.len()]`; one that tests `resource == ?slot` only is
/// in `rb[hr % rb.len()]`; every other link is in `rest`. A `==` test holds
/// only if the request variable's UID equals the slot's (`uid_eq`), and then
/// their hashes are equal, so a link that holds is in the bucket of the
/// request's hashes in `bb`, `pb` or `rb`, or in `rest`. Built at load time
/// by [`link_index`]; the compiled policy set is not changed.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct KLinkIndex {
    pub bb: Vec<Vec<usize>>,
    pub pb: Vec<Vec<usize>>,
    pub rb: Vec<Vec<usize>>,
    pub rest: Vec<usize>,
}

/// Put the link `k` of `lk` in its bucket.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires links_wf(lk), k < lk.links.len(),
        old(bb).len() > 0, old(pb).len() > 0, old(rb).len() > 0,
    ensures final(bb).len() == old(bb).len(), final(pb).len() == old(pb).len(),
        final(rb).len() == old(rb).len(),
))]
fn index_link(
    lk: &KLinks,
    k: usize,
    bb: &mut Vec<Vec<usize>>,
    pb: &mut Vec<Vec<usize>>,
    rb: &mut Vec<Vec<usize>>,
    rest: &mut Vec<usize>,
) {
    let l = &lk.links[k];
    let t = &lk.templates[l.tpl as usize];
    if t.ptest == TEST_EQ && t.rtest == TEST_EQ {
        let h = pair_hash(
            uid_hash(&l.uids, l.principal),
            uid_hash(&l.uids, l.resource),
        );
        let b = (h % (bb.len() as u64)) as usize;
        bb[b].push(k);
    } else if t.ptest == TEST_EQ {
        let b = (uid_hash(&l.uids, l.principal) % (pb.len() as u64)) as usize;
        pb[b].push(k);
    } else if t.rtest == TEST_EQ {
        let b = (uid_hash(&l.uids, l.resource) % (rb.len() as u64)) as usize;
        rb[b].push(k);
    } else {
        rest.push(k);
    }
}

/// The table of `KLinkIndex` the link `k` of `lk` goes into: 0 for `bb`, 1
/// for `pb`, 2 for `rb`, 3 for `rest`, as `index_link` places it.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires links_wf(lk), k < lk.links.len(),
))]
fn link_table(lk: &KLinks, k: usize) -> u8 {
    let t = &lk.templates[lk.links[k].tpl as usize];
    if t.ptest == TEST_EQ && t.rtest == TEST_EQ {
        0
    } else if t.ptest == TEST_EQ {
        1
    } else if t.rtest == TEST_EQ {
        2
    } else {
        3
    }
}

/// `n` empty buckets.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == n,
))]
fn buckets(n: usize) -> Vec<Vec<usize>> {
    let mut v: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut b: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant b <= n, v.len() == b,
        decreases n - b
    ))]
    while b < n {
        v.push(Vec::new());
        b += 1;
    }
    v
}

/// The [`KLinkIndex`] of the links of `lk`, with as many buckets in each
/// table as links go into it (one if none does).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires links_wf(lk),
))]
pub fn link_index(lk: &KLinks) -> KLinkIndex {
    let nl = lk.links.len();
    let mut n2: usize = 0;
    let mut np: usize = 0;
    let mut nr: usize = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= nl, nl == lk.links.len(), n2 <= k, np <= k, nr <= k, links_wf(lk),
        decreases nl - k
    ))]
    while k < nl {
        let c = link_table(lk, k);
        if c == 0 {
            n2 += 1;
        } else if c == 1 {
            np += 1;
        } else if c == 2 {
            nr += 1;
        }
        k += 1;
    }
    let mut bb = buckets(if n2 == 0 { 1 } else { n2 });
    let mut pb = buckets(if np == 0 { 1 } else { np });
    let mut rb = buckets(if nr == 0 { 1 } else { nr });
    let mut rest: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= nl, nl == lk.links.len(), bb.len() > 0, pb.len() > 0, rb.len() > 0,
            links_wf(lk),
        decreases nl - k
    ))]
    while k < nl {
        index_link(lk, k, &mut bb, &mut pb, &mut rb, &mut rest);
        k += 1;
    }
    KLinkIndex { bb, pb, rb, rest }
}
