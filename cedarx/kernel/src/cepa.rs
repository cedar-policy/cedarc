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

//! Decoding the whole compiled policy set written by `cedarc` (`encodePolicySet` in
//! `spec/CedarxSpec/Exec/Wire.lean`):
//!
//! ```text
//! cepa     := "CEPA" metadata
//!             [u32 npolicies] npolicies × policy
//!             u8 kind prog                                        -- kind: 0 full, 1 decision
//! metadata := [u32 version = 1] [32 bytes hash] [32 bytes schema id] str payload
//!             [u32 nsections] nsections × section
//! section  := [u32 id] [u32 len][len bytes]                       -- ids from 1, increasing
//! policy   := str id, u8 effect                                   -- 0 permit, 1 forbid
//! prog     := [u32 nres] program                                  -- result slots, then `decode_program`
//!
//! links    := [32 bytes links digest]                             -- section SECTION_LINKS
//!             [u32 ntemplates] ntemplates × template
//!             [u32 nlinks] nlinks × row
//!             [decision kind only] prog                           -- the forbids program
//! template := str id, u8 effect, u8 ptest, u8 rtest,              -- test: 0 none, 1 ==, 2 in
//!             [u32 blen] prog                                     -- blen: the bytes of prog
//! row      := str id, [u32 template index], k × (str type, str eid)
//!                                                                 -- k: tests of the template
//!                                                                 -- that are not 0, principal first
//! ```
//!
//! The metadata is not read by the VM; [`decode_policy_set`] returns it. The
//! decoder reads the versions [`CEPA_MIN_VERSION`] to [`CEPA_VERSION`],
//! returns every section but the links section, and rejects another id with the
//! bit [`SECTION_CRITICAL`] (`docs/BYTECODE_DESIGN.md` §4.2).
//!
//! The links section ([`SECTION_LINKS`]) is present iff the set has a template
//! (`compileSetT`), and is decoded into [`KPolicySet::links`] (`links.rs`). The
//! policy table then lists the static policies, then the links in the order of
//! the rows, each with the effect of its template; the full program has one
//! result slot per static policy, and every program of the section has one.
//!
//! The full program (`compilePolicySet` in `spec/CedarcSpec/Exec/Authorizer.lean`)
//! has one result slot per policy, the decision program one; the decoder checks
//! `nres` against the kind. The program is correct for requests of every request
//! environment of the schema it was compiled for; it is not told which
//! environment a request belongs to.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::decode::{
    DecodeError, decode_program, push_bytes, rd_byte, rd_count, rd_str, rd_string, rd_word,
};
#[cfg(verus_keep_ghost)]
use crate::links::links_wf;
use crate::links::{KLink, KLinks, KTemplate, TEST_IN, TEST_NONE, no_links};
use crate::mem::{SEG_MAX, TAG_UID, bytes_eq, push_u32};
use crate::prog::Program;
#[cfg(verus_keep_ghost)]
use crate::prog::wf;

/// The version `decode_policy_set` writes (`Wire.version`): the newest it reads.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const CEPA_VERSION: u32 = 1;

/// The oldest version `decode_policy_set` reads (`Wire.minVersion`). A version
/// adds opcodes, operands of new opcodes and sections, and never changes the
/// meaning of the bytes of an older one (`docs/BYTECODE_DESIGN.md` §4.3).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const CEPA_MIN_VERSION: u32 = 1;

/// The bit of a section id that marks a section the decoder must know
/// (`Wire.sectionCritical`). Version 1 defines one critical section,
/// [`SECTION_LINKS`]; the decoder rejects every other section id with this bit.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SECTION_CRITICAL: u32 = 0x8000_0000;

/// The links section (`Wire.sectionLinks`): the templates, the links and, on
/// the decision kind, the forbids program. Critical.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SECTION_LINKS: u32 = 0x8000_0001;

/// The accepted slot-type signatures of each template, and the slot ids of its
/// slots (`Wire.sectionLinkTypes`, `docs/BYTECODE_DESIGN.md` §4.4), not
/// critical. cedarc writes it for a set with templates; the decoder keeps it in
/// the sections, as any section of an id it does not read.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SECTION_LINK_TYPES: u32 = 2;

/// The position of the schema id in the compiled policy set, after the hash: `HASH_LEN`
/// bytes, the id the header of the compiled schema holds
/// (`schema::SCHEMA_ID_AT`), or zeros for none. The kernel does not read it.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SCHEMA_ID_AT: usize = 40;

/// The size in bytes of the hash in the metadata (`Wire.hashSize`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const HASH_LEN: usize = 32;

/// The position of the hash in the compiled policy set, after the magic and the version.
/// `decode_policy_set` checks that the compiled policy set holds it, and does not copy it.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const HASH_AT: usize = 8;

/// The largest size in bytes of a compiled policy set (`policySetMax`, `Limits.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const POLICY_SET_MAX: usize = 1073741824;

/// The kind byte of a compiled policy set with the full program.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const KIND_FULL: u8 = 0;

/// The kind byte of a compiled policy set with the decision program.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const KIND_DECISION: u8 = 1;

/// Why [`decode_policy_set`] rejected the bytes. The positions are offsets
/// in the compiled policy set.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum CepaError {
    /// A read of the header or the table, or a program, failed.
    Decode(DecodeError),
    /// The first four bytes are not `CEPA`.
    Magic,
    /// The version (read before the position) is not from
    /// `CEPA_MIN_VERSION` to `CEPA_VERSION`.
    Version(usize, u32),
    /// An effect byte (read before the position) other than 0 and 1.
    Effect(usize, u8),
    /// A kind byte (read before the position) other than `KIND_FULL` and
    /// `KIND_DECISION`.
    Kind(usize, u8),
    /// The program's number of result slots (read before the position) is not
    /// the number of policies (full program) or 1 (decision program).
    Slots(usize, u32),
    /// A section id (read before the position) of 0, or not above the id of
    /// the section before it.
    SectionOrder(usize, u32),
    /// A section id (read before the position) with the bit
    /// `SECTION_CRITICAL` other than `SECTION_LINKS`.
    Critical(usize, u32),
    /// The links section is not well formed (at the position): no template, a
    /// slot test above 2 or a template with none, a template index out of
    /// range, an entity type that is not an `encName`, more rows than
    /// policies, the UIDs of a row taking `SEG_MAX` bytes or more in the
    /// layout of the arena, a row whose entry of the policy table is not its id
    /// and its template's effect, or bytes after its content.
    Links(usize),
    /// Bytes after the program.
    Trailing(usize),
    /// The compiled policy set has more than [`POLICY_SET_MAX`] bytes (its size).
    TooLarge(usize),
}

/// The sections of the metadata: each its id, and the offset and the length of
/// its bytes in the compiled policy set (not copied: most loads read none of them).
pub type Sections = Vec<(u32, usize, usize)>;

/// A decoded compiled policy set.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct KPolicySet {
    /// The version of the format, from `CEPA_MIN_VERSION` to
    /// `CEPA_VERSION`. The hash of the compiler's input and the schema id
    /// are the `HASH_LEN` bytes at `HASH_AT` and at `SCHEMA_ID_AT` of the
    /// compiled policy set.
    pub version: u32,
    /// The payload (UTF-8).
    pub payload: Vec<u8>,
    /// The sections of the metadata but the links section, in increasing order
    /// of their ids, none with the bit `SECTION_CRITICAL`: each id, and the
    /// offset and the length of its bytes in the compiled policy set. The kernel reads
    /// none of them.
    pub sections: Sections,
    /// The id bytes of each policy (UTF-8): the static policies, then the
    /// links.
    pub ids: Vec<Vec<u8>>,
    /// The effect of each policy: `PERMIT` (0) or `FORBID` (1).
    pub effects: Vec<u8>,
    /// `KIND_FULL` or `KIND_DECISION`.
    pub kind: u8,
    /// The program: one result slot per static policy (full) or one
    /// (decision).
    pub prog: Program,
    /// The links section: empty vectors without it.
    pub links: KLinks,
}

/// The ids and effects of the policy table, and the position after it.
type PolicyTable = (Vec<Vec<u8>>, Vec<u8>, usize);

/// The policy table: `n` ids and effects.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((ids, effs, q)) ==>
        ids.len() == n && effs.len() == n && q <= b.len() &&
        (forall|j: int| 0 <= j < effs.len() ==> #[trigger] effs[j] <= 1)
))]
fn rd_policies(b: &Vec<u8>, pos: usize, n: usize) -> Result<PolicyTable, CepaError> {
    let mut ids: Vec<Vec<u8>> = Vec::with_capacity(n);
    let mut effs: Vec<u8> = Vec::with_capacity(n);
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, ids.len() == i, effs.len() == i, p <= b.len(),
            forall|j: int| 0 <= j < effs.len() ==> #[trigger] effs[j] <= 1,
        decreases n - i
    ))]
    while i < n {
        let (id, q) = match rd_string(b, p) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        let (e, q) = match rd_byte(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        if e > 1 {
            return Err(CepaError::Effect(q, e));
        }
        ids.push(id);
        effs.push(e);
        p = q;
        i += 1;
    }
    Ok((ids, effs, p))
}

/// The sections and the links section, if any (its offset and length).
type SectionsRead = (Sections, Option<(usize, usize)>, usize);

/// The `n` sections of the metadata (`Wire.encodeSections`): each a `u32` id,
/// then a `u32` length and that many bytes. The ids are at least 1 and
/// increase, and none has the bit `SECTION_CRITICAL` but `SECTION_LINKS`, whose
/// offset and length are returned apart.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((ss, ls, q)) ==> q <= b.len() &&
        (forall|j: int| 0 <= j < ss.len() ==> #[trigger] ss[j].1 <= b.len() &&
            ss[j].2 <= b.len() - ss[j].1) &&
        (ls matches Some((o, m)) ==> o <= b.len() && m <= b.len() - o)
))]
fn rd_sections(b: &Vec<u8>, pos: usize, n: usize) -> Result<SectionsRead, CepaError> {
    let mut ss: Sections = Vec::new();
    let mut ls: Option<(usize, usize)> = None;
    let mut p = pos;
    let mut last: u32 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, p <= b.len(),
            forall|j: int| 0 <= j < ss.len() ==> #[trigger] ss[j].1 <= b.len() &&
                ss[j].2 <= b.len() - ss[j].1,
            ls matches Some((o, m)) ==> o <= b.len() && m <= b.len() - o,
        decreases n - i
    ))]
    while i < n {
        let (id, q) = match rd_word(b, p) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        // `last` starts at 0, so the first id is at least 1.
        if id <= last {
            return Err(CepaError::SectionOrder(q, id));
        }
        if id >= SECTION_CRITICAL && id != SECTION_LINKS {
            return Err(CepaError::Critical(q, id));
        }
        let (len, q) = match rd_word(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        let len = len as usize;
        if len > b.len() - q {
            return Err(CepaError::Decode(DecodeError::End(q)));
        }
        if id == SECTION_LINKS {
            ls = Some((q, len));
        } else {
            ss.push((id, q, len));
        }
        last = id;
        p = q + len;
        i += 1;
    }
    Ok((ss, ls, p))
}

/// A program with `nres` result slots: the count, then `decode_program`.
/// Out of line, so that the main program, the template blocks and the
/// forbids program call one copy, into which LLVM inlines all of
/// `decode_program` as it did when the main program was its one caller (the
/// attributes do not change the Aeneas translation).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((p, q)) ==> wf(&p) && q <= b.len()
))]
#[inline(never)]
fn rd_prog(b: &Vec<u8>, pos: usize, nres: usize) -> Result<(Program, usize), CepaError> {
    let (k, p) = match rd_word(b, pos) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    if k as usize != nres {
        return Err(CepaError::Slots(p, k));
    }
    match decode_program(b, p) {
        Ok(x) => Ok(x),
        Err(e) => Err(CepaError::Decode(e)),
    }
}

/// The bytes `b[o..o + n]` are an `encName` (`Decode.decName`): every `:` is
/// followed by `:` (a `:` of a component) or `/` (the end of a component).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= b.len(), n <= b.len() - o
))]
fn enc_name_ok(b: &Vec<u8>, o: usize, n: usize) -> bool {
    let end = o + n;
    let mut i = o;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= i, end == o + n, end <= b.len(),
        decreases end - i
    ))]
    while i < end {
        if b[i] == 0x3A {
            if end - i < 2 {
                return false;
            }
            let c = b[i + 1];
            if c != 0x3A && c != 0x2F {
                return false;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    true
}

/// A UID of a row (`str type, str eid`), appended to `out` in the layout of the
/// arena (`KLink`). Returns the position after it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(q) ==> q <= b.len()
))]
fn rd_uid(b: &Vec<u8>, pos: usize, out: &mut Vec<u8>) -> Result<usize, CepaError> {
    let (to, tn, q) = match rd_str(b, pos) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    if !enc_name_ok(b, to, tn) {
        return Err(CepaError::Links(q));
    }
    let (eo, en, q) = match rd_str(b, q) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    out.push(TAG_UID);
    push_u32(out, tn as u32);
    push_bytes(out, b, to, tn);
    push_u32(out, en as u32);
    push_bytes(out, b, eo, en);
    Ok(q)
}

/// The UID of a slot test `test` (`rd_uid`), or nothing for `TEST_NONE`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok(q) ==> q <= b.len()
))]
fn rd_slot_uid(b: &Vec<u8>, pos: usize, test: u8, out: &mut Vec<u8>) -> Result<usize, CepaError> {
    if test == TEST_NONE {
        Ok(pos)
    } else {
        rd_uid(b, pos, out)
    }
}

/// The resource test byte `rtest` is a test, and the template has a slot
/// test (`ptest` or `rtest` is not `TEST_NONE`). A function of its own so
/// that the Aeneas translation of `rd_templates` has one copy of the rest of
/// the loop.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (rtest <= TEST_IN && (ptest != TEST_NONE || rtest != TEST_NONE))
))]
fn rtest_ok(ptest: u8, rtest: u8) -> bool {
    rtest <= TEST_IN && (ptest != TEST_NONE || rtest != TEST_NONE)
}

/// The `n` templates of the links section, from `pos`. Rejects a block whose
/// program does not end at its length `blen`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((ts, q)) ==> q <= b.len() && ts.len() == n &&
        (forall|i: int| 0 <= i < ts.len() ==> wf(&(#[trigger] ts[i]).prog))
))]
fn rd_templates(b: &Vec<u8>, pos: usize, n: usize) -> Result<(Vec<KTemplate>, usize), CepaError> {
    let mut ts: Vec<KTemplate> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, ts.len() == i, p <= b.len(),
            forall|j: int| 0 <= j < ts.len() ==> wf(&(#[trigger] ts[j]).prog),
        decreases n - i
    ))]
    while i < n {
        let (id, q) = match rd_string(b, p) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        let (effect, q) = match rd_byte(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        if effect > 1 {
            return Err(CepaError::Effect(q, effect));
        }
        let (ptest, q) = match rd_byte(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        if ptest > TEST_IN {
            return Err(CepaError::Links(q));
        }
        let (rtest, q) = match rd_byte(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        if !rtest_ok(ptest, rtest) {
            return Err(CepaError::Links(q));
        }
        let (blen, q) = match rd_word(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        if blen as usize > b.len() - q {
            return Err(CepaError::Links(q));
        }
        let (prog, q2) = rd_prog(b, q, 1)?;
        if q2 != q + blen as usize {
            return Err(CepaError::Links(q2));
        }
        ts.push(KTemplate {
            id,
            effect,
            ptest,
            rtest,
            prog,
        });
        p = q2;
        i += 1;
    }
    Ok((ts, p))
}

/// The two byte strings are equal.
fn vec_eq(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    a.len() == b.len() && bytes_eq(a, 0, b, 0, a.len())
}

/// The `n` rows of the links section, from `pos`, of the templates `ts`; the
/// row `k` is the entry `ids.len() - n + k` of the policy table (`ids`,
/// `effects`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len(), n <= ids.len(), effects.len() == ids.len()
    ensures r matches Ok((ls, q)) ==> q <= b.len() && ls.len() == n &&
        (forall|k: int| 0 <= k < ls.len() ==> (#[trigger] ls[k]).tpl < ts.len())
))]
fn rd_rows(
    b: &Vec<u8>,
    pos: usize,
    n: usize,
    ts: &Vec<KTemplate>,
    ids: &Vec<Vec<u8>>,
    effects: &Vec<u8>,
) -> Result<(Vec<KLink>, usize), CepaError> {
    let base = ids.len() - n;
    let mut ls: Vec<KLink> = Vec::new();
    let mut p = pos;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n, ls.len() == k, p <= b.len(), n <= ids.len(), base == ids.len() - n,
            effects.len() == ids.len(),
            forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]).tpl < ts.len(),
        decreases n - k
    ))]
    while k < n {
        let (id, q) = match rd_string(b, p) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        let (tpl, q) = match rd_word(b, q) {
            Ok(x) => x,
            Err(e) => return Err(CepaError::Decode(e)),
        };
        if tpl as usize >= ts.len() {
            return Err(CepaError::Links(q));
        }
        let t = &ts[tpl as usize];
        let mut uids: Vec<u8> = Vec::new();
        // the principal's UID, if any, is the first
        let principal: usize = 0;
        let q = rd_slot_uid(b, q, t.ptest, &mut uids)?;
        let resource: usize = if t.rtest != TEST_NONE { uids.len() } else { 0 };
        let q = rd_slot_uid(b, q, t.rtest, &mut uids)?;
        // The UIDs of a link are read at offsets below `SEG_MAX`, as those of
        // a segment (`links::link_holds`).
        if uids.len() >= SEG_MAX || !vec_eq(&ids[base + k], &id) || effects[base + k] != t.effect {
            return Err(CepaError::Links(q));
        }
        ls.push(KLink {
            tpl,
            uids,
            principal,
            resource,
        });
        p = q;
        k += 1;
    }
    Ok((ls, p))
}

/// The links section, the `n` bytes at `o` (`Wire.encodeLinks`), of an
/// compiled policy set of kind `kind` whose policy table is `ids` and `effects`. Reads
/// past the section are rejected by the last check.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires o <= b.len(), n <= b.len() - o, effects.len() == ids.len()
    ensures r matches Ok(l) ==> links_wf(&l) && l.links.len() <= ids.len()
))]
#[inline(never)]
fn rd_links(
    b: &Vec<u8>,
    o: usize,
    n: usize,
    kind: u8,
    ids: &Vec<Vec<u8>>,
    effects: &Vec<u8>,
) -> Result<KLinks, CepaError> {
    if n < HASH_LEN {
        return Err(CepaError::Decode(DecodeError::End(o)));
    }
    let mut digest: Vec<u8> = Vec::with_capacity(HASH_LEN);
    push_bytes(&mut digest, b, o, HASH_LEN);
    let (nt, p) = match rd_count(b, o + HASH_LEN) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    if nt == 0 {
        return Err(CepaError::Links(p));
    }
    let (templates, p) = rd_templates(b, p, nt)?;
    let (nl, p) = match rd_count(b, p) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    if nl > ids.len() {
        return Err(CepaError::Links(p));
    }
    let (lk, p) = rd_rows(b, p, nl, &templates, ids, effects)?;
    let (forbids, p) = rd_forbids(b, p, kind)?;
    if p != o + n {
        return Err(CepaError::Links(p));
    }
    Ok(KLinks {
        digest,
        templates,
        links: lk,
        forbids,
    })
}

/// On the decision kind, the forbids program (one result slot) at `p`;
/// nothing on the full kind.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p <= b.len()
    ensures r matches Ok((f, q)) ==> q <= b.len() && (f matches Some(g) ==> wf(&g))
))]
fn rd_forbids(b: &Vec<u8>, p: usize, kind: u8) -> Result<(Option<Program>, usize), CepaError> {
    if kind == KIND_DECISION {
        let (f, q) = rd_prog(b, p, 1)?;
        Ok((Some(f), q))
    } else {
        Ok((None, p))
    }
}

/// The links section, if the metadata has one (`lsec`: its offset and
/// length), else no links. The helpers below keep one copy of the rest of
/// `decode_policy_set` in its Aeneas translation. Inlined, with `rd_links`
/// out of line: a compiled policy set without templates then pays a test, not a call.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        effects.len() == ids.len(),
        lsec matches Some((o, n)) ==> o <= b.len() && n <= b.len() - o,
    ensures r matches Ok(l) ==> links_wf(&l) && l.links.len() <= ids.len()
))]
#[inline(always)]
fn rd_links_at(
    b: &Vec<u8>,
    lsec: Option<(usize, usize)>,
    kind: u8,
    ids: &Vec<Vec<u8>>,
    effects: &Vec<u8>,
) -> Result<KLinks, CepaError> {
    match lsec {
        Some((o, n)) => rd_links(b, o, n, kind, ids, effects),
        None => Ok(no_links()),
    }
}

/// `KIND_FULL` or `KIND_DECISION`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (kind == KIND_FULL || kind == KIND_DECISION)
))]
fn kind_ok(kind: u8) -> bool {
    kind == KIND_FULL || kind == KIND_DECISION
}

/// The number of result slots of the main program: one per static policy (the
/// `np` policies but the `nl` links) on the full kind, one on the decision
/// kind.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires nl <= np
))]
fn prog_slots(kind: u8, np: usize, nl: usize) -> usize {
    if kind == KIND_FULL { np - nl } else { 1 }
}

/// Decode the compiled policy set (`encodePolicySet`): the metadata, the policy table, the
/// kind and the program, decoded and verified (`decode_program`), and the links
/// section if present (`rd_links`, every program verified). No bytes may
/// follow the program. Rejects bytes longer than [`POLICY_SET_MAX`] first.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok(ps) ==>
        bytes.len() <= POLICY_SET_MAX &&
        CEPA_MIN_VERSION <= ps.version && ps.version <= CEPA_VERSION &&
        SCHEMA_ID_AT + HASH_LEN <= bytes.len() &&
        (forall|j: int| 0 <= j < ps.sections.len() ==> #[trigger] ps.sections[j].1 <= bytes.len() &&
            ps.sections[j].2 <= bytes.len() - ps.sections[j].1) &&
        ps.effects.len() == ps.ids.len() &&
        (forall|i: int| 0 <= i < ps.effects.len() ==> #[trigger] ps.effects[i] <= 1) &&
        ps.kind <= 1 && wf(&ps.prog) &&
        links_wf(&ps.links) && ps.links.links.len() <= ps.ids.len()
))]
pub fn decode_policy_set(bytes: &Vec<u8>) -> Result<KPolicySet, CepaError> {
    if bytes.len() > POLICY_SET_MAX {
        return Err(CepaError::TooLarge(bytes.len()));
    }
    if bytes.len() < 4 {
        return Err(CepaError::Decode(DecodeError::End(0)));
    }
    if bytes[0] != 0x43 || bytes[1] != 0x45 || bytes[2] != 0x50 || bytes[3] != 0x41 {
        return Err(CepaError::Magic);
    }
    let (v, p) = match rd_word(bytes, 4) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    if v < CEPA_MIN_VERSION || v > CEPA_VERSION {
        return Err(CepaError::Version(p, v));
    }
    // The hash, at `HASH_AT` (`p`), and the schema id after it, which the
    // kernel does not read.
    if bytes.len() < SCHEMA_ID_AT + HASH_LEN {
        return Err(CepaError::Decode(DecodeError::End(p)));
    }
    let p = SCHEMA_ID_AT + HASH_LEN;
    let (payload, p) = match rd_string(bytes, p) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    let (ns, p) = match rd_count(bytes, p) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    let (sections, lsec, p) = rd_sections(bytes, p, ns)?;
    let (np, p) = match rd_count(bytes, p) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    let (ids, effects, p) = rd_policies(bytes, p, np)?;
    let (kind, p) = match rd_byte(bytes, p) {
        Ok(x) => x,
        Err(e) => return Err(CepaError::Decode(e)),
    };
    if !kind_ok(kind) {
        return Err(CepaError::Kind(p, kind));
    }
    let lk = rd_links_at(bytes, lsec, kind, &ids, &effects)?;
    // the links are the last entries of the table (`rd_links`)
    let nres = prog_slots(kind, np, lk.links.len());
    let (prog, p) = rd_prog(bytes, p, nres)?;
    if p != bytes.len() {
        return Err(CepaError::Trailing(p));
    }
    Ok(KPolicySet {
        version: v,
        payload,
        sections,
        ids,
        effects,
        kind,
        prog,
        links: lk,
    })
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use alloc::vec;

    fn u32le(b: &mut Vec<u8>, n: u32) {
        b.extend_from_slice(&n.to_le_bytes());
    }

    fn str(b: &mut Vec<u8>, s: &str) {
        u32le(b, s.len() as u32);
        b.extend_from_slice(s.as_bytes());
    }

    /// The metadata (hash 0, 1, ..., 31; schema id 32, ..., 63; payload `md`,
    /// 2 bytes; the sections `ss`) and the table of two policies (permit,
    /// forbid).
    fn header_with(ss: &[(u32, &[u8])]) -> Vec<u8> {
        let mut b = b"CEPA".to_vec();
        u32le(&mut b, CEPA_VERSION);
        b.extend(0..2 * HASH_LEN as u8);
        str(&mut b, "md");
        u32le(&mut b, ss.len() as u32);
        for (id, s) in ss {
            u32le(&mut b, *id);
            u32le(&mut b, s.len() as u32);
            b.extend_from_slice(s);
        }
        u32le(&mut b, 2);
        str(&mut b, "p0");
        b.push(0);
        str(&mut b, "p1");
        b.push(1);
        b
    }

    /// The header with one section, of id 1 and the 2 bytes `id`. The section
    /// starts at byte 82 and the table at byte 92.
    fn header() -> Vec<u8> {
        header_with(&[(1, b"id")])
    }

    /// Two policies, each `pshbol true`, after `h`: the full program
    /// `pshbol true; setres 0; pshbol true; setres 1; haltpg`.
    fn full_after(h: Vec<u8>) -> Vec<u8> {
        let mut b = h;
        b.push(KIND_FULL);
        u32le(&mut b, 2);
        u32le(&mut b, 0);
        u32le(&mut b, 5);
        for k in [0u32, 1] {
            b.extend_from_slice(&[0, 1, 48]);
            u32le(&mut b, k);
        }
        b.push(53);
        b
    }

    fn full() -> Vec<u8> {
        full_after(header())
    }

    /// The same policies, the decision program `pshbol true; setres 0; haltpg`.
    fn decision() -> Vec<u8> {
        let mut b = header();
        b.push(KIND_DECISION);
        u32le(&mut b, 1);
        u32le(&mut b, 0);
        u32le(&mut b, 3);
        b.extend_from_slice(&[0, 1, 48]);
        u32le(&mut b, 0);
        b.push(53);
        b
    }

    #[test]
    fn decodes() {
        let ps = decode_policy_set(&full()).unwrap();
        assert_eq!(ps.version, CEPA_VERSION);
        let b = full();
        assert_eq!(
            b[HASH_AT..HASH_AT + HASH_LEN],
            (0..HASH_LEN as u8).collect::<Vec<u8>>()[..]
        );
        assert_eq!(b[SCHEMA_ID_AT], HASH_LEN as u8);
        assert_eq!(ps.payload, b"md".to_vec());
        assert_eq!(ps.sections, vec![(1, 90, 2)]);
        assert_eq!(ps.ids, vec![b"p0".to_vec(), b"p1".to_vec()]);
        assert_eq!(ps.effects, vec![0, 1]);
        assert_eq!(ps.kind, KIND_FULL);
        assert_eq!(ps.prog.ops.len(), 5);
        assert_eq!(ps.prog.heights[1], 1);
        let ps = decode_policy_set(&decision()).unwrap();
        assert_eq!(ps.kind, KIND_DECISION);
        assert_eq!(ps.prog.ops.len(), 3);
        // no section, and sections of ids the decoder does not know
        let ps = decode_policy_set(&full_after(header_with(&[]))).unwrap();
        assert!(ps.sections.is_empty());
        let ss: [(u32, &[u8]); 3] = [(1, b""), (9, b"x"), (SECTION_CRITICAL - 1, b"yz")];
        let ps = decode_policy_set(&full_after(header_with(&ss))).unwrap();
        assert_eq!(ps.sections.len(), 3);
        // after the count (78..82) and two sections of 8 + 0 and 8 + 1 bytes
        assert_eq!(ps.sections[2], (SECTION_CRITICAL - 1, 107, 2));
    }

    /// `pshbol true; setres 0; haltpg` with one result slot.
    fn one_slot(b: &mut Vec<u8>) {
        u32le(b, 1);
        u32le(b, 0);
        u32le(b, 3);
        b.extend_from_slice(&[0, 1, 48]);
        u32le(b, 0);
        b.push(53);
    }

    /// A links section: the digest 7, ..., 7, the template `T` (forbid,
    /// principal `==`, no resource test), and the row `p1` of `T` with the UID
    /// `User::"a"` (`row_id`, template index `tpl`); on the decision kind, the
    /// forbids program.
    fn links_section(row_id: &str, tpl: u32, ptest: u8, kind: u8) -> Vec<u8> {
        let mut s = vec![7u8; HASH_LEN];
        u32le(&mut s, 1);
        str(&mut s, "T");
        s.extend_from_slice(&[1, ptest, 0]);
        let mut blk = Vec::new();
        one_slot(&mut blk);
        u32le(&mut s, blk.len() as u32);
        s.extend_from_slice(&blk);
        u32le(&mut s, 1);
        str(&mut s, row_id);
        u32le(&mut s, tpl);
        str(&mut s, "User");
        str(&mut s, "a");
        if kind == KIND_DECISION {
            one_slot(&mut s);
        }
        s
    }

    /// The policies `p0` (static, permit) and `p1` (a link of `T`) with the
    /// links section `sec`, of kind `kind`.
    fn with_links(sec: &[u8], kind: u8) -> Vec<u8> {
        let mut b = header_with(&[(1, b"id"), (SECTION_LINKS, sec)]);
        b.push(kind);
        one_slot(&mut b);
        b
    }

    #[test]
    fn decodes_links() {
        let ps = decode_policy_set(&full()).unwrap();
        assert!(ps.links.templates.is_empty() && ps.links.links.is_empty());
        assert!(ps.links.digest.is_empty() && ps.links.forbids.is_none());
        let sec = links_section("p1", 0, 1, KIND_FULL);
        let ps = decode_policy_set(&with_links(&sec, KIND_FULL)).unwrap();
        // the links section is not in the sections
        assert_eq!(ps.sections, vec![(1, 90, 2)]);
        assert_eq!(ps.ids, vec![b"p0".to_vec(), b"p1".to_vec()]);
        assert_eq!(ps.links.digest, vec![7u8; HASH_LEN]);
        assert_eq!(ps.links.templates.len(), 1);
        let t = &ps.links.templates[0];
        assert_eq!(
            (t.id.as_slice(), t.effect, t.ptest, t.rtest),
            (&b"T"[..], 1, 1, 0)
        );
        assert_eq!(ps.links.links.len(), 1);
        let l = &ps.links.links[0];
        assert_eq!((l.tpl, l.principal, l.resource), (0, 0, 0));
        let mut uid = vec![TAG_UID, 4, 0, 0, 0];
        uid.extend_from_slice(b"User");
        uid.extend_from_slice(&[1, 0, 0, 0, b'a']);
        assert_eq!(l.uids, uid);
        assert!(ps.links.forbids.is_none());
        let sec = links_section("p1", 0, 2, KIND_DECISION);
        let ps = decode_policy_set(&with_links(&sec, KIND_DECISION)).unwrap();
        assert!(ps.links.forbids.is_some());
        assert_eq!(ps.links.templates[0].ptest, 2);
    }

    #[test]
    fn rejects_links() {
        let err = |sec: &[u8], kind: u8| decode_policy_set(&with_links(sec, kind)).unwrap_err();
        let is_links = |e: CepaError| matches!(e, CepaError::Links(_));
        // the row's entry of the table is `p1`, forbid
        assert!(is_links(err(
            &links_section("px", 0, 1, KIND_FULL),
            KIND_FULL
        )));
        // a template index out of range, a slot test above 2, no slot test
        assert!(is_links(err(
            &links_section("p1", 1, 1, KIND_FULL),
            KIND_FULL
        )));
        assert!(is_links(err(
            &links_section("p1", 0, 3, KIND_FULL),
            KIND_FULL
        )));
        assert!(is_links(err(
            &links_section("p1", 0, 0, KIND_FULL),
            KIND_FULL
        )));
        // trailing bytes in the section
        let mut sec = links_section("p1", 0, 1, KIND_FULL);
        sec.push(0);
        assert!(is_links(err(&sec, KIND_FULL)));
        // a compiled policy set of kind decision without the forbids program
        assert!(
            decode_policy_set(&with_links(
                &links_section("p1", 0, 1, KIND_FULL),
                KIND_DECISION
            ))
            .is_err()
        );
        // a compiled policy set of kind full with a forbids program
        assert!(is_links(err(
            &links_section("p1", 0, 1, KIND_DECISION),
            KIND_FULL
        )));
        // no template
        let mut sec = vec![7u8; HASH_LEN];
        u32le(&mut sec, 0);
        u32le(&mut sec, 0);
        assert!(is_links(err(&sec, KIND_FULL)));
        // an entity type that is not an `encName`: `Us:r`
        let mut sec = links_section("p1", 0, 1, KIND_FULL);
        let at = sec.len() - 13 + 4 + 2;
        sec[at] = b':';
        assert!(is_links(err(&sec, KIND_FULL)));
        // the main program of a compiled policy set of kind full with a link has one slot per
        // static policy
        let mut b = header_with(&[(SECTION_LINKS, &links_section("p1", 0, 1, KIND_FULL))]);
        b = full_after(b);
        assert_eq!(
            decode_policy_set(&b).unwrap_err(),
            CepaError::Slots(b.len() - 23, 2)
        );
    }

    #[test]
    fn rejects() {
        let b = full();
        let err = |b: &Vec<u8>| decode_policy_set(b).unwrap_err();
        assert_eq!(
            err(&b"CEP".to_vec()),
            CepaError::Decode(DecodeError::End(0))
        );
        assert_eq!(err(&b"XXXX".to_vec()), CepaError::Magic);
        // a compiled policy set of `POLICY_SET_MAX + 1` bytes: a well-formed one followed by
        // zeros, rejected before the trailing bytes are found
        let mut v = b.clone();
        v.resize(POLICY_SET_MAX + 1, 0);
        assert_eq!(err(&v), CepaError::TooLarge(POLICY_SET_MAX + 1));
        drop(v);
        let mut v = b.clone();
        v[4] = 2;
        assert_eq!(err(&v), CepaError::Version(8, 2));
        v[4] = 0;
        assert_eq!(err(&v), CepaError::Version(8, 0));
        // the metadata ends early: a schema id of 31 bytes
        assert_eq!(
            err(&b[..71].to_vec()),
            CepaError::Decode(DecodeError::End(8))
        );
        // a payload that is not UTF-8
        let mut v = b.clone();
        v[76] = 0xFF;
        assert_eq!(err(&v), CepaError::Decode(DecodeError::NotUtf8(78)));
        // sections: the id 0, ids not increasing, a critical id, a length past
        // the end
        let ss: [(u32, &[u8]); 1] = [(0, b"")];
        assert_eq!(
            err(&full_after(header_with(&ss))),
            CepaError::SectionOrder(86, 0)
        );
        let ss: [(u32, &[u8]); 2] = [(2, b""), (2, b"")];
        assert_eq!(
            err(&full_after(header_with(&ss))),
            CepaError::SectionOrder(94, 2)
        );
        // a critical id other than `SECTION_LINKS`
        let ss: [(u32, &[u8]); 1] = [(SECTION_CRITICAL | 2, b"")];
        assert_eq!(
            err(&full_after(header_with(&ss))),
            CepaError::Critical(86, SECTION_CRITICAL | 2)
        );
        let mut v = b.clone();
        v[86] = 0xFF;
        assert_eq!(err(&v), CepaError::Decode(DecodeError::End(90)));
        let mut v = b.clone();
        v[102] = 2;
        assert_eq!(err(&v), CepaError::Effect(103, 2));
        let mut v = b.clone();
        v[110] = 2;
        assert_eq!(err(&v), CepaError::Kind(111, 2));
        // the full program's slot count is not the number of policies
        let mut v = b.clone();
        v[111] = 3;
        assert_eq!(err(&v), CepaError::Slots(115, 3));
        // a full program read as a decision program: 2 slots, not 1
        let mut v = b.clone();
        v[110] = KIND_DECISION;
        assert_eq!(err(&v), CepaError::Slots(115, 2));
        let mut v = b.clone();
        v.push(0);
        assert_eq!(err(&v), CepaError::Trailing(b.len()));
        let mut v = b.clone();
        v.pop();
        assert!(matches!(err(&v), CepaError::Decode(_)));
        // `pshbol 2`: a boolean other than 0 and 1
        let mut v = b.clone();
        v[124] = 2;
        assert_eq!(err(&v), CepaError::Decode(DecodeError::Bool(125, 2)));
        // `setres 0` with an empty stack: the first `pshbol` becomes `tryend`
        let mut v = b.clone();
        v[123] = 51;
        v[124] = 51;
        assert!(matches!(
            err(&v),
            CepaError::Decode(DecodeError::Verify(..))
        ));
    }
}
