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

//! `cedarc relink` (`spec/CedarcSpec/Exec/Relink.lean:68-338`): reading the compiled policy set
//! (`splitPolicySet`, `decodeLinkTypes`, with the readers of `read.rs`), the checks and the
//! writers. The recursive readers `rdSections` and `rdSigs` are loops, and `ts.mapM
//! (rdTypesEntry s)` is the loop of `rd_types_entries`. `compileRelink` is split around `H`
//! as `compilePolicySetEncodedH` is (`authorizer.rs`): `compile_relink_1` returns the input of `H`,
//! `compile_relink_2` writes the compiled policy set with the digest the glue computes.

use crate::arena::{push_bytes, push_u8};
use crate::bytecode::{Kind, Metadata, PLink, SlotTest};
use crate::clone::{clone_bytes, clone_effect, clone_name, clone_uid, clone_uids};
use crate::eq::{bytes_eq, names_eq};
use crate::err::{ReadErr, RelinkErr, WireErr};
use crate::read::*;
use crate::schema_decode::{RdUid, decode_schema, rd_name, uid_valid_in};
use crate::schema_tables::{CompiledSchema, contains_bytes};
use crate::tinput::{TemplateLinkedPolicy, slot_env_find};
use crate::types::*;
use crate::wire;
use crate::wire::{
    HASH_SIZE, SECTION_CRITICAL, SECTION_LINK_TYPES, SECTION_LINKS, VERSION, bytes_le,
    check_policy_set_size, effect_code, encode_link_rows, encode_metadata, encode_policies,
    kind_code, links_digest_input_rows, slot_test_code, with_section,
};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `RawTemplate` (`Relink.lean:70`).
pub struct RawTemplate {
    pub id: Vec<u8>,
    pub effect: Effect,
    pub ptest: SlotTest,
    pub rtest: SlotTest,
    pub block: Vec<u8>,
}

/// `RawLinks` (`Relink.lean:79`).
pub struct RawLinks {
    pub digest: Vec<u8>,
    pub templates: Vec<RawTemplate>,
    pub rows: Vec<PLink>,
    pub forbids: Vec<u8>,
}

/// `Split` (`Relink.lean:88`).
pub struct Split {
    pub md: Metadata,
    pub policies: Vec<(Vec<u8>, Effect)>,
    pub kind: Kind,
    pub prog: Vec<u8>,
    pub links: RawLinks,
}

/// `rdEffect` (`Relink.lean:97`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_effect(b: &Vec<u8>, p: usize) -> Result<(Effect, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((Effect::Permit, q)),
        Ok((1, q)) => Ok((Effect::Forbid, q)),
        Ok((e, _)) => Err(ReadErr::EffectCode(e)),
        Err(e) => Err(e),
    }
}

/// `rdTest` (`Relink.lean:103`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_test(b: &Vec<u8>, p: usize) -> Result<(SlotTest, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((SlotTest::None, q)),
        Ok((1, q)) => Ok((SlotTest::Eq, q)),
        Ok((2, q)) => Ok((SlotTest::Mem, q)),
        Ok((t, _)) => Err(ReadErr::SlotTestCode(t)),
        Err(e) => Err(e),
    }
}

/// `rdKind` (`Relink.lean:110`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_kind(b: &Vec<u8>, p: usize) -> Result<(Kind, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((Kind::Full, q)),
        Ok((1, q)) => Ok((Kind::Decision, q)),
        Ok((k, _)) => Err(ReadErr::KindCode(k)),
        Err(e) => Err(e),
    }
}

/// `testCount` (`Relink.lean:117`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= 1))]
pub fn test_count(t: &SlotTest) -> usize {
    match t {
        SlotTest::None => 0,
        _ => 1,
    }
}

/// `testCount t.ptest + testCount t.rtest`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= 2))]
pub fn slot_count(ptest: &SlotTest, rtest: &SlotTest) -> usize {
    test_count(ptest) + test_count(rtest)
}

/// `rdPolicy` (`Relink.lean:121`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_policy(b: &Vec<u8>, p: usize) -> Result<((Vec<u8>, Effect), usize), ReadErr> {
    match str(b, p) {
        Ok((id, q)) => match rd_effect(b, q) {
            Ok((e, r)) => Ok(((id, e), r)),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The reader `rdPolicy b`.
pub struct RdPolicy;

impl Rd<(Vec<u8>, Effect)> for RdPolicy {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<((Vec<u8>, Effect), usize), ReadErr> {
        rd_policy(b, p)
    }
}

/// `rdSections b n 0` (`Relink.lean:129`), as a loop: `last` is the id of the section
/// before. The links section is returned apart (the first one, as the recursion keeps the
/// `some s` of its own step); another critical section is an error.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_sections(
    b: &Vec<u8>,
    n: usize,
    p: usize,
) -> Result<((Vec<(u32, Vec<u8>)>, Option<Vec<u8>>), usize), ReadErr> {
    let mut ss = Vec::new();
    let mut lsec: Option<Vec<u8>> = None;
    let mut last: usize = 0;
    let mut q = p;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        let p0 = q;
        match u32(b, q) {
            Ok((id, q1)) => match u32(b, q1) {
                Ok((len, q2)) => match bytes(b, len, q2) {
                    Ok((s, q3)) => {
                        if id <= last {
                            return Err(ReadErr::SectionOrder(id, p0));
                        }
                        let id32 = id as u32;
                        if id32 == SECTION_LINKS {
                            match lsec {
                                None => lsec = Some(s),
                                Some(l) => lsec = Some(l),
                            }
                        } else if id32 & SECTION_CRITICAL != 0 {
                            return Err(ReadErr::CriticalSection(id, p0));
                        } else {
                            ss.push((id32, s));
                        }
                        last = id;
                        q = q3;
                    }
                    Err(e) => return Err(e),
                },
                Err(e) => return Err(e),
            },
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(((ss, lsec), q))
}

/// `rdTemplate` (`Relink.lean:145`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_template(b: &Vec<u8>, p: usize) -> Result<(RawTemplate, usize), ReadErr> {
    match str(b, p) {
        Ok((id, q1)) => match rd_effect(b, q1) {
            Ok((effect, q2)) => match rd_test(b, q2) {
                Ok((ptest, q3)) => match rd_test(b, q3) {
                    Ok((rtest, q4)) => {
                        if slot_count(&ptest, &rtest) == 0 {
                            Err(ReadErr::NoSlot(id))
                        } else {
                            match u32(b, q4) {
                                Ok((n, q5)) => match bytes(b, n, q5) {
                                    Ok((block, q6)) => Ok((
                                        RawTemplate {
                                            id,
                                            effect,
                                            ptest,
                                            rtest,
                                            block,
                                        },
                                        q6,
                                    )),
                                    Err(e) => Err(e),
                                },
                                Err(e) => Err(e),
                            }
                        }
                    }
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The reader `rdTemplate b`.
pub struct RdTemplate;

impl Rd<RawTemplate> for RdTemplate {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(RawTemplate, usize), ReadErr> {
        rd_template(b, p)
    }
}

/// `rdRow` (`Relink.lean:155`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_row(b: &Vec<u8>, ts: &Vec<RawTemplate>, p: usize) -> Result<(PLink, usize), ReadErr> {
    match str(b, p) {
        Ok((id, q1)) => match u32(b, q1) {
            Ok((i, q2)) => {
                if i < ts.len() {
                    let k = slot_count(&ts[i].ptest, &ts[i].rtest);
                    match items(&RdUid, b, k, q2) {
                        Ok((uids, q3)) => Ok((PLink { id, tpl: i, uids }, q3)),
                        Err(e) => Err(e),
                    }
                } else {
                    Err(ReadErr::TemplateIndex(id, i, ts.len()))
                }
            }
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `items (rdRow b ts) n`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_rows(
    b: &Vec<u8>,
    ts: &Vec<RawTemplate>,
    n: usize,
    p: usize,
) -> Result<(Vec<PLink>, usize), ReadErr> {
    let mut out = Vec::new();
    let mut q = p;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        match rd_row(b, ts, q) {
            Ok((r, q1)) => {
                out.push(r);
                q = q1;
            }
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok((out, q))
}

/// `b.size - p` on `Nat`: 0 when `p > b.size`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rest_len(b: &Vec<u8>, p: usize) -> usize {
    if p <= b.len() { b.len() - p } else { 0 }
}

/// The forbids program of `rdLinks`: none on the full kind (`atEnd`), the rest of the
/// section on the decision kind.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_forbids(s: &Vec<u8>, kind: &Kind, p: usize) -> Result<(Vec<u8>, usize), ReadErr> {
    match kind {
        Kind::Full => match at_end(s, p) {
            Ok((_, q)) => Ok((Vec::new(), q)),
            Err(e) => Err(e),
        },
        Kind::Decision => bytes(s, rest_len(s, p), p),
    }
}

/// `rdLinks` (`Relink.lean:163`), from offset `p`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_links(
    s: &Vec<u8>,
    kind: &Kind,
    np: usize,
    p: usize,
) -> Result<(RawLinks, usize), ReadErr> {
    match bytes(s, HASH_SIZE, p) {
        Ok((digest, q1)) => match u32(s, q1) {
            Ok((nt, q2)) => {
                if nt == 0 {
                    Err(ReadErr::NoTemplate)
                } else {
                    match items(&RdTemplate, s, nt, q2) {
                        Ok((templates, q3)) => match u32(s, q3) {
                            Ok((nl, q4)) => {
                                if nl > np {
                                    Err(ReadErr::TooManyLinks(nl, np))
                                } else {
                                    match rd_rows(s, &templates, nl, q4) {
                                        Ok((rows, q5)) => match rd_forbids(s, kind, q5) {
                                            Ok((forbids, q6)) => Ok((
                                                RawLinks {
                                                    digest,
                                                    templates,
                                                    rows,
                                                    forbids,
                                                },
                                                q6,
                                            )),
                                            Err(e) => Err(e),
                                        },
                                        Err(e) => Err(e),
                                    }
                                }
                            }
                            Err(e) => Err(e),
                        },
                        Err(e) => Err(e),
                    }
                }
            }
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `rowEffect` (`Relink.lean:177`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn row_effect(ts: &Vec<RawTemplate>, r: &PLink) -> Effect {
    if r.tpl < ts.len() {
        clone_effect(&ts[r.tpl].effect)
    } else {
        Effect::Permit
    }
}

/// `==` on `Effect`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn effect_eq(a: &Effect, b: &Effect) -> bool {
    match (a, b) {
        (Effect::Permit, Effect::Permit) => true,
        (Effect::Forbid, Effect::Forbid) => true,
        _ => false,
    }
}

/// `a - b` on `Nat`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= a, b <= a ==> r == a - b))]
pub fn nat_sub(a: usize, b: usize) -> usize {
    if b <= a { a - b } else { 0 }
}

/// The test of `rdSplit` (`Relink.lean:197-198`): `policies.drop ns == links.rows.map (fun r
/// => (r.id, rowEffect links.templates r))` with `ns = policies.length - links.rows.length`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn header_links_ok(policies: &Vec<(Vec<u8>, Effect)>, ls: &RawLinks) -> bool {
    let ns = nat_sub(policies.len(), ls.rows.len());
    if policies.len() - ns != ls.rows.len() {
        return false;
    }
    let mut ok = true;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ls.rows.len(), ns <= policies.len(), policies.len() - ns == ls.rows.len(),
        decreases ls.rows.len() - j
    ))]
    while ok && j < ls.rows.len() {
        let e = row_effect(&ls.templates, &ls.rows[j]);
        ok = bytes_eq(&policies[ns + j].0, &ls.rows[j].id) && effect_eq(&policies[ns + j].1, &e);
        j += 1;
    }
    ok
}

/// The bytes of `"CEPA".toUTF8`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cepa_magic() -> Vec<u8> {
    let mut m = Vec::new();
    m.push(b'C');
    m.push(b'E');
    m.push(b'P');
    m.push(b'A');
    m
}

/// `rdSplit` (`Relink.lean:180`) after the hash and the schema id: from the payload to
/// the end.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_split_body(
    b: &Vec<u8>,
    hash: Vec<u8>,
    schema_id: Vec<u8>,
    p: usize,
) -> Result<(Split, usize), ReadErr> {
    match str(b, p) {
        Ok((payload, q1)) => match u32(b, q1) {
            Ok((n, q2)) => match rd_sections(b, n, q2) {
                Ok(((sections, lsec), q3)) => match lsec {
                    None => Err(ReadErr::NoLinksSection),
                    Some(ls) => match u32(b, q3) {
                        Ok((np, q4)) => match items(&RdPolicy, b, np, q4) {
                            Ok((policies, q5)) => match rd_kind(b, q5) {
                                Ok((kind, q6)) => match bytes(b, rest_len(b, q6), q6) {
                                    Ok((prog, q7)) => match rd_links(&ls, &kind, policies.len(), 0)
                                    {
                                        Ok((links, _)) => {
                                            if header_links_ok(&policies, &links) {
                                                let md = Metadata {
                                                    hash,
                                                    schema_id,
                                                    payload,
                                                    sections,
                                                };
                                                Ok((
                                                    Split {
                                                        md,
                                                        policies,
                                                        kind,
                                                        prog,
                                                        links,
                                                    },
                                                    q7,
                                                ))
                                            } else {
                                                Err(ReadErr::HeaderLinks)
                                            }
                                        }
                                        Err(e) => Err(e),
                                    },
                                    Err(e) => Err(e),
                                },
                                Err(e) => Err(e),
                            },
                            Err(e) => Err(e),
                        },
                        Err(e) => Err(e),
                    },
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `rdSplit` (`Relink.lean:180`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_split(b: &Vec<u8>, p: usize) -> Result<(Split, usize), ReadErr> {
    match bytes(b, 4, p) {
        Ok((m, q1)) => {
            if bytes_eq(&m, &cepa_magic()) {
                match u32(b, q1) {
                    Ok((v, q2)) => {
                        if v == VERSION as usize {
                            match bytes(b, HASH_SIZE, q2) {
                                Ok((hash, q3)) => match bytes(b, HASH_SIZE, q3) {
                                    Ok((schema_id, q4)) => rd_split_body(b, hash, schema_id, q4),
                                    Err(e) => Err(e),
                                },
                                Err(e) => Err(e),
                            }
                        } else {
                            Err(ReadErr::CepaVersion(v))
                        }
                    }
                    Err(e) => Err(e),
                }
            } else {
                Err(ReadErr::NotCepa)
            }
        }
        Err(e) => Err(e),
    }
}

/// `splitPolicySet` (`Relink.lean:203`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn split_policy_set(b: &Vec<u8>) -> Result<Split, ReadErr> {
    match rd_split(b, 0) {
        Ok((s, _)) => Ok(s),
        Err(e) => Err(e),
    }
}

/// `s.extract p q` (`ByteArray.extract`): the bytes from `p` to `min q s.size`, none if
/// `p` is not below that.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn extract_range(s: &Vec<u8>, p: usize, q: usize) -> Vec<u8> {
    let stop = if q <= s.len() { q } else { s.len() };
    if p < stop {
        extract(s, p, stop - p)
    } else {
        Vec::new()
    }
}

/// The reader `Schema.rdName b`.
pub struct RdName;

impl Rd<Name> for RdName {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(Name, usize), ReadErr> {
        rd_name(b, p)
    }
}

/// `rdSigs s k n none` (`Relink.lean:210`), as a loop: `prev` is the bytes of the
/// signature before.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_sigs(
    s: &Vec<u8>,
    k: usize,
    n: usize,
    p: usize,
) -> Result<(Vec<Vec<Name>>, usize), ReadErr> {
    let mut sigs = Vec::new();
    let mut prev: Option<Vec<u8>> = None;
    let mut q = p;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        let p0 = q;
        match items(&RdName, s, k, q) {
            Ok((sig, q1)) => {
                let cur = extract_range(s, p0, q1);
                match prev {
                    Some(pr) => {
                        if bytes_le(&cur, &pr) {
                            return Err(ReadErr::SigOrder(p0));
                        }
                    }
                    None => {}
                }
                prev = Some(cur);
                sigs.push(sig);
                q = q1;
            }
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok((sigs, q))
}

/// `rdTypesEntry` (`Relink.lean:222`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_types_entry(
    s: &Vec<u8>,
    t: &RawTemplate,
    p: usize,
) -> Result<((Vec<Vec<u8>>, Vec<Vec<Name>>), usize), ReadErr> {
    let k = slot_count(&t.ptest, &t.rtest);
    match items(&RdStr, s, k, p) {
        Ok((slots, q1)) => match u32(s, q1) {
            Ok((m, q2)) => match rd_sigs(s, k, m, q2) {
                Ok((sigs, q3)) => Ok(((slots, sigs), q3)),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `ts.mapM (rdTypesEntry s)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_types_entries(
    s: &Vec<u8>,
    ts: &Vec<RawTemplate>,
    p: usize,
) -> Result<(Vec<(Vec<Vec<u8>>, Vec<Vec<Name>>)>, usize), ReadErr> {
    let mut es = Vec::new();
    let mut q = p;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        match rd_types_entry(s, &ts[i], q) {
            Ok((e, q1)) => {
                es.push(e);
                q = q1;
            }
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok((es, q))
}

/// `decodeLinkTypes` (`Relink.lean:231`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn decode_link_types(
    s: &Vec<u8>,
    ts: &Vec<RawTemplate>,
) -> Result<Vec<(Vec<Vec<u8>>, Vec<Vec<Name>>)>, ReadErr> {
    match u32(s, 0) {
        Ok((nt, q1)) => {
            if nt == ts.len() {
                match rd_types_entries(s, ts, q1) {
                    Ok((es, q2)) => match at_end(s, q2) {
                        Ok(_) => Ok(es),
                        Err(e) => Err(e),
                    },
                    Err(e) => Err(e),
                }
            } else {
                Err(ReadErr::LinkTypesCount(nt, ts.len()))
            }
        }
        Err(e) => Err(e),
    }
}

/// `xs.drop k |>.contains e`: whether `e` is one of `xs[k..]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn contains_bytes_from(xs: &Vec<Vec<u8>>, k: usize, e: &Vec<u8>) -> bool {
    let mut i = k;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if bytes_eq(&xs[i], e) {
            return true;
        }
        i += 1;
    }
    false
}

/// `freshCheck` (`Relink.lean:243`), as a loop over the added ids `ids`: the tail of
/// `ids[i]` is `ids[i+1..]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fresh_check(
    statics: &Vec<Vec<u8>>,
    tids: &Vec<Vec<u8>>,
    kept: &Vec<Vec<u8>>,
    ids: &Vec<Vec<u8>>,
) -> Result<(), RelinkErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ids.len(),
        decreases ids.len() - i
    ))]
    while i < ids.len() {
        let a = &ids[i];
        if contains_bytes_from(ids, i + 1, a) {
            return Err(RelinkErr::AddedTwice(clone_bytes(a)));
        }
        if contains_bytes(statics, a) {
            return Err(RelinkErr::IsStatic(clone_bytes(a)));
        }
        if contains_bytes(tids, a) {
            return Err(RelinkErr::IsTemplate(clone_bytes(a)));
        }
        if contains_bytes(kept, a) {
            return Err(RelinkErr::IsLink(clone_bytes(a)));
        }
        i += 1;
    }
    Ok(())
}

/// `rows.any (·.id == r)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_row_id(rows: &Vec<PLink>, r: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
        decreases rows.len() - i
    ))]
    while i < rows.len() {
        if bytes_eq(&rows[i].id, r) {
            return true;
        }
        i += 1;
    }
    false
}

/// `R.forM fun r => if rows.any (·.id == r) then .ok () else .error …` (`Relink.lean:258-259`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn removed_check(rows: &Vec<PLink>, rm: &Vec<Vec<u8>>) -> Result<(), RelinkErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rm.len(),
        decreases rm.len() - i
    ))]
    while i < rm.len() {
        if !any_row_id(rows, &rm[i]) {
            return Err(RelinkErr::NotInPolicySet(clone_bytes(&rm[i])));
        }
        i += 1;
    }
    Ok(())
}

/// `(ps.take k).map (·.1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn policy_ids_take(ps: &Vec<(Vec<u8>, Effect)>, k: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() && i < k {
        out.push(clone_bytes(&ps[i].0));
        i += 1;
    }
    out
}

/// `ts.map (·.id)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn raw_template_ids(ts: &Vec<RawTemplate>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        out.push(clone_bytes(&ts[i].id));
        i += 1;
    }
    out
}

/// `(rows.filter fun r => !R.contains r.id).map (·.id)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn kept_ids(rows: &Vec<PLink>, rm: &Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
        decreases rows.len() - i
    ))]
    while i < rows.len() {
        if !contains_bytes(rm, &rows[i].id) {
            out.push(clone_bytes(&rows[i].id));
        }
        i += 1;
    }
    out
}

/// `A.map (·.id)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn added_ids(a: &Vec<TemplateLinkedPolicy>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(clone_bytes(&a[i].id));
        i += 1;
    }
    out
}

/// `relinkCheck` (`Relink.lean:255`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn relink_check(
    sp: &Split,
    a: &Vec<TemplateLinkedPolicy>,
    rm: &Vec<Vec<u8>>,
) -> Result<(), RelinkErr> {
    match removed_check(&sp.links.rows, rm) {
        Ok(()) => {
            let ns = nat_sub(sp.policies.len(), sp.links.rows.len());
            fresh_check(
                &policy_ids_take(&sp.policies, ns),
                &raw_template_ids(&sp.links.templates),
                &kept_ids(&sp.links.rows, rm),
                &added_ids(a),
            )
        }
        Err(e) => Err(e),
    }
}

/// `ts.findIdx? (·.id == id)`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(i) ==> i < ts.len()))]
pub fn find_raw_template(ts: &Vec<RawTemplate>, id: &Vec<u8>) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        if bytes_eq(&ts[i].id, id) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `slots.mapM fun s => match a.slotEnv.find? s with …` (`Relink.lean:274-276`), for the
/// link of id `aid`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_uids(
    slots: &Vec<Vec<u8>>,
    env: &Vec<(Vec<u8>, Uid)>,
    aid: &Vec<u8>,
) -> Result<Vec<Uid>, RelinkErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= slots.len(),
        decreases slots.len() - i
    ))]
    while i < slots.len() {
        match slot_env_find(env, &slots[i]) {
            Some(u) => out.push(u),
            None => {
                return Err(RelinkErr::MissingSlot(
                    clone_bytes(aid),
                    clone_bytes(&slots[i]),
                ));
            }
        }
        i += 1;
    }
    Ok(out)
}

/// `uids.forM fun u => if Schema.uidValidIn cs u then .ok () else .error …`
/// (`Relink.lean:277-278`), for the link of id `aid`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_valid(cs: &CompiledSchema, uids: &Vec<Uid>, aid: &Vec<u8>) -> Result<(), RelinkErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= uids.len(),
        decreases uids.len() - i
    ))]
    while i < uids.len() {
        if !uid_valid_in(cs, &uids[i]) {
            return Err(RelinkErr::InvalidUid(clone_bytes(aid), clone_uid(&uids[i])));
        }
        i += 1;
    }
    Ok(())
}

/// `uids.map (·.ty)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uid_types(uids: &Vec<Uid>) -> Vec<Name> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= uids.len(),
        decreases uids.len() - i
    ))]
    while i < uids.len() {
        out.push(clone_name(&uids[i].ty));
        i += 1;
    }
    out
}

/// `sigs.contains tys`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn sigs_contain(sigs: &Vec<Vec<Name>>, tys: &Vec<Name>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sigs.len(),
        decreases sigs.len() - i
    ))]
    while i < sigs.len() {
        if names_eq(&sigs[i], tys) {
            return true;
        }
        i += 1;
    }
    false
}

/// The part of `addedRow` (`Relink.lean:274-280`) after the template `i` and its link
/// types `slots`, `sigs` are found.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn added_row_of(
    slots: &Vec<Vec<u8>>,
    sigs: &Vec<Vec<Name>>,
    cs: &CompiledSchema,
    a: &TemplateLinkedPolicy,
    i: usize,
) -> Result<PLink, RelinkErr> {
    match slot_uids(slots, &a.slot_env, &a.id) {
        Ok(uids) => match uids_valid(cs, &uids, &a.id) {
            Ok(()) => {
                if sigs_contain(sigs, &uid_types(&uids)) {
                    Ok(PLink {
                        id: clone_bytes(&a.id),
                        tpl: i,
                        uids,
                    })
                } else {
                    Err(RelinkErr::LinkNotValid(clone_bytes(&a.id)))
                }
            }
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `addedRow` (`Relink.lean:268`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn added_row(
    ts: &Vec<RawTemplate>,
    lt: &Vec<(Vec<Vec<u8>>, Vec<Vec<Name>>)>,
    cs: &CompiledSchema,
    a: &TemplateLinkedPolicy,
) -> Result<PLink, RelinkErr> {
    match find_raw_template(ts, &a.template_id) {
        Some(i) => {
            if i < lt.len() {
                added_row_of(&lt[i].0, &lt[i].1, cs, a, i)
            } else {
                Err(RelinkErr::NoLinkTypesFor(clone_bytes(&a.template_id)))
            }
        }
        None => Err(RelinkErr::TemplateNotFound(clone_bytes(&a.template_id))),
    }
}

/// `A.mapM (addedRow ts lt cs)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn added_rows(
    ts: &Vec<RawTemplate>,
    lt: &Vec<(Vec<Vec<u8>>, Vec<Vec<Name>>)>,
    cs: &CompiledSchema,
    a: &Vec<TemplateLinkedPolicy>,
) -> Result<Vec<PLink>, RelinkErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        match added_row(ts, lt, cs, &a[i]) {
            Ok(r) => out.push(r),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// A copy of the row `r`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_plink(r: &PLink) -> PLink {
    PLink {
        id: clone_bytes(&r.id),
        tpl: r.tpl,
        uids: clone_uids(&r.uids),
    }
}

/// `rows.filter (fun r => !R.contains r.id) ++ added` (`Relink.lean:327`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn new_rows(rows: &Vec<PLink>, rm: &Vec<Vec<u8>>, added: &Vec<PLink>) -> Vec<PLink> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
        decreases rows.len() - i
    ))]
    while i < rows.len() {
        if !contains_bytes(rm, &rows[i].id) {
            out.push(clone_plink(&rows[i]));
        }
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= added.len(),
        decreases added.len() - j
    ))]
    while j < added.len() {
        out.push(clone_plink(&added[j]));
        j += 1;
    }
    out
}

/// `rows.mapM fun r => match ts[r.tpl]? with …` (`Relink.lean:328-330`): the rows of
/// `Wire.linksDigestInputRows`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn relink_digest_rows(
    ts: &Vec<RawTemplate>,
    rows: &Vec<PLink>,
) -> Result<Vec<(Vec<u8>, Vec<u8>, Vec<Uid>)>, RelinkErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
        decreases rows.len() - i
    ))]
    while i < rows.len() {
        let t = rows[i].tpl;
        if t < ts.len() {
            out.push((
                clone_bytes(&rows[i].id),
                clone_bytes(&ts[t].id),
                clone_uids(&rows[i].uids),
            ));
        } else {
            return Err(RelinkErr::Wire(WireErr::TplRange(
                clone_bytes(&rows[i].id),
                t,
            )));
        }
        i += 1;
    }
    Ok(out)
}

/// `encRawTemplate` (`Relink.lean:284`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn enc_raw_template(b: Vec<u8>, t: &RawTemplate) -> Result<Vec<u8>, WireErr> {
    match wire::str(b, &t.id) {
        Ok(b) => {
            let b = push_u8(
                push_u8(push_u8(b, effect_code(&t.effect)), slot_test_code(&t.ptest)),
                slot_test_code(&t.rtest),
            );
            match wire::u32(b, t.block.len()) {
                Ok(b) => Ok(push_bytes(b, &t.block)),
                Err(r) => Err(r),
            }
        }
        Err(r) => Err(r),
    }
}

/// `ts.foldlM encRawTemplate b`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn enc_raw_templates(b: Vec<u8>, ts: &Vec<RawTemplate>) -> Result<Vec<u8>, WireErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        match enc_raw_template(b, &ts[i]) {
            Ok(b1) => b = b1,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(b)
}

/// `encodeRawLinks` (`Relink.lean:298`). `rows.foldlM encRow b` (`encRow`, 275) is
/// `encode_link_rows`: `encRow` writes what `encode_link` does.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_raw_links(
    d: &Vec<u8>,
    ts: &Vec<RawTemplate>,
    rows: &Vec<PLink>,
    forbids: &Vec<u8>,
) -> Result<Vec<u8>, WireErr> {
    if d.len() != HASH_SIZE {
        Err(WireErr::DigestSize(d.len()))
    } else {
        match wire::u32(push_bytes(Vec::new(), d), ts.len()) {
            Ok(b) => match enc_raw_templates(b, ts) {
                Ok(b) => match wire::u32(b, rows.len()) {
                    Ok(b) => match encode_link_rows(b, rows) {
                        Ok(b) => Ok(push_bytes(b, forbids)),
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

/// `encodeHeader` (`Relink.lean:309`): the count, then `encode_policies`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_header(b: Vec<u8>, ps: &Vec<(Vec<u8>, Effect)>) -> Result<Vec<u8>, WireErr> {
    match wire::u32(b, ps.len()) {
        Ok(b) => encode_policies(b, ps),
        Err(r) => Err(r),
    }
}

/// `sp.policies.take ns ++ rows.map fun r => (r.id, rowEffect ts r)` (`Relink.lean:334`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn relink_header(
    ps: &Vec<(Vec<u8>, Effect)>,
    ns: usize,
    ts: &Vec<RawTemplate>,
    rows: &Vec<PLink>,
) -> Vec<(Vec<u8>, Effect)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() && i < ns {
        out.push((clone_bytes(&ps[i].0), clone_effect(&ps[i].1)));
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= rows.len(),
        decreases rows.len() - j
    ))]
    while j < rows.len() {
        out.push((clone_bytes(&rows[j].id), row_effect(ts, &rows[j])));
        j += 1;
    }
    out
}

/// `sp.md.sections.find? (·.1 == id)`, as an index.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(i) ==> i < ss.len()))]
pub fn find_section(ss: &Vec<(u32, Vec<u8>)>, id: u32) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        if ss[i].0 == id {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The part of the first stage of `compileRelink` after the link types `lt` are decoded
/// (`Relink.lean:323-330`): the compiled schema, the checks, the new rows and the input of
/// `H`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_relink_rows(
    sp: &Split,
    lt: &Vec<(Vec<Vec<u8>>, Vec<Vec<Name>>)>,
    cesc: &Vec<u8>,
    a: &Vec<TemplateLinkedPolicy>,
    rm: &Vec<Vec<u8>>,
) -> Result<(Vec<PLink>, Vec<u8>), RelinkErr> {
    match decode_schema(cesc) {
        Ok((sid, cs)) => {
            if !bytes_eq(&sid, &sp.md.schema_id) {
                return Err(RelinkErr::OtherSchema);
            }
            match relink_check(sp, a, rm) {
                Ok(()) => match added_rows(&sp.links.templates, lt, &cs, a) {
                    Ok(added) => {
                        let rows = new_rows(&sp.links.rows, rm, &added);
                        match relink_digest_rows(&sp.links.templates, &rows) {
                            Ok(drows) => match links_digest_input_rows(&drows) {
                                Ok(di) => Ok((rows, di)),
                                Err(r) => Err(RelinkErr::Wire(r)),
                            },
                            Err(e) => Err(e),
                        }
                    }
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            }
        }
        Err(e) => Err(RelinkErr::Read(e)),
    }
}

/// The first stage of `compileRelink` (`Relink.lean:316-330`): the split compiled policy set, the new
/// rows, and the input of `H`, `Wire.linksDigestInputRows` of the rows with their
/// templates' ids.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_relink_1(
    art: &Vec<u8>,
    cesc: &Vec<u8>,
    a: &Vec<TemplateLinkedPolicy>,
    rm: &Vec<Vec<u8>>,
) -> Result<(Split, Vec<PLink>, Vec<u8>), RelinkErr> {
    match split_policy_set(art) {
        Ok(sp) => match find_section(&sp.md.sections, SECTION_LINK_TYPES) {
            Some(k) => match decode_link_types(&sp.md.sections[k].1, &sp.links.templates) {
                Ok(lt) => match compile_relink_rows(&sp, &lt, cesc, a, rm) {
                    Ok((rows, di)) => Ok((sp, rows, di)),
                    Err(e) => Err(e),
                },
                Err(e) => Err(RelinkErr::Read(e)),
            },
            None => Err(RelinkErr::NoLinkTypes),
        },
        Err(e) => Err(RelinkErr::Read(e)),
    }
}

/// The second stage of `compileRelink` (`Relink.lean:331-338`): with the digest `d` (the
/// glue's `H` of the input stage 1 returned), the links section, the metadata with it, the
/// header, the kind and the program, checked by `check_policy_set_size`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_relink_2(sp: Split, rows: Vec<PLink>, d: &Vec<u8>) -> Result<Vec<u8>, RelinkErr> {
    match encode_raw_links(d, &sp.links.templates, &rows, &sp.links.forbids) {
        Ok(links) => {
            let ns = nat_sub(sp.policies.len(), sp.links.rows.len());
            let header = relink_header(&sp.policies, ns, &sp.links.templates, &rows);
            match encode_metadata(cepa_magic(), &with_section(&sp.md, SECTION_LINKS, links)) {
                Ok(b) => match encode_header(b, &header) {
                    Ok(b) => match check_policy_set_size(push_bytes(
                        push_u8(b, kind_code(&sp.kind)),
                        &sp.prog,
                    )) {
                        Ok(b) => Ok(b),
                        Err(r) => Err(RelinkErr::Wire(r)),
                    },
                    Err(r) => Err(RelinkErr::Wire(r)),
                },
                Err(r) => Err(RelinkErr::Wire(r)),
            }
        }
        Err(r) => Err(RelinkErr::Wire(r)),
    }
}
