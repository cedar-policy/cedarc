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

//! The compiled schema: the tables `cedarc --schema` writes
//! (`encodeSchema` in `spec/CedarcSpec/Exec/SchemaCheck.lean`), decoded by
//! [`decode_schema`], and the checks of a packed request ([`check_request`])
//! and of an indexed store ([`check_entities`]) against them. They are Cedar's
//! `validateRequest` and `entitiesMatchEnvironment` (`cedarx/verif`,
//! `CedarxProofs/SchemaCheck.lean`).
//!
//! ```text
//! cesc   := "CESC" [u32 version = 1] [32 bytes schema id]
//!           [u32 n] n × node  [u32 n] n × entityEntry  [u32 n] n × action
//!           [u32 n] n × u32                       -- the actions, by key
//! node   := u8 code, operands:
//!             0 bool  1 true  2 false  3 long  4 string
//!             5 entity: str type, eids
//!             6 set: u32 elem
//!             7 record: [u32 n] n × (str key, u8 required, u32 node)
//!             8 decimal  9 datetime  10 duration  11 ipaddr
//! eids   := u8 0 (any) | u8 1 [u32 n] n × str
//! entityEntry := str type, eids, u32 attrs, [u32 n] n × u32 node, u8 0 | u8 1 u32 node
//! action := str type, str eid, [u32 n] n × (str type, str eid),
//!           [u32 n] n × u32 node, [u32 n] n × u32 node, u32 context
//! ```
//!
//! The checks read packed values, so they see the tag of every value: a
//! `decimal` (tag 7) is not a `Long` (tag 1). A UID is compared by its key
//! bytes (`mem::uid_key`, the keys of the index). The decoded tables do not copy
//! any string: [`KSchema`] keeps the bytes, and a string is a [`Span`] of them,
//! chosen so that a type is the prefix of the keys of its UIDs, a listed UID of
//! an action is its key, and an eid of an entity node follows the type prefix
//! in a key.
//!
//! A node refers to its children by index, and a child must have a smaller
//! index than its parent, which the check tests, so no table can make it loop.
//!
//! The actions are listed by key in the last table and searched by bisection
//! ([`find_action_sorted`]). Nothing checks the order: a UID the search does not find is not
//! accepted.
//!
//! The eids of an `eids` list are compared by their bytes after the length word, a proper
//! prefix first (Lean's order on `String`). `decode_schema` rejects a list that is not strictly
//! increasing in that order ([`SchemaError::Unsorted`]); `compileSchema` writes only strictly
//! increasing lists for a schema with a request environment. A list is searched by bisection
//! ([`SEids::OneOf`]). The store need not hold the schema's actions ([`check_entities`]); in the
//! checked runtime, a lookup of an action the store lacks reads the action table
//! (`actions::WithActions`).

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;

use crate::decode::{DecodeError, rd_byte, rd_count, rd_word};
use crate::exec::Vars;
use crate::index::{SortedIndex, flag_at, rd_at};
use crate::mem::{
    TAG_BOOL, TAG_DEC, TAG_DT, TAG_DUR, TAG_INT, TAG_IP, TAG_REC, TAG_SET, TAG_STR, TAG_UID, count,
    off, read_bool, rec_field, rec_find, seg, set_elem, str_view, tag_at, uid_key,
};

/// The version `cedarc --schema` writes (`Cedarc.Schema.version`): the newest
/// `decode_schema` reads.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SCHEMA_VERSION: u32 = 1;

/// The oldest version `decode_schema` reads; the rule of the versions is that
/// of the compiled policy set (`cepa::CEPA_MIN_VERSION`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SCHEMA_MIN_VERSION: u32 = 1;

/// The position of the schema id in the bytes, after the magic and the
/// version.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SCHEMA_ID_AT: usize = 8;

/// The size of the schema id (`Cedarc.Schema.idSize`): the SHA-256 hash of the
/// tables, which `cedarc` also writes in the compiled policy sets it compiles for the
/// schema (`cepa::SCHEMA_ID_AT`). The kernel does not read it.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SCHEMA_ID_LEN: usize = 32;

/// The `n` bytes from `o` of the schema bytes ([`KSchema::bytes`]).
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Span {
    pub o: usize,
    pub n: usize,
}

/// The valid UIDs of an entity type: any eid, or one of the listed ones.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum SEids {
    Any,
    /// `[u32 elen][eid]` of each valid eid: the key of a valid UID is the
    /// type prefix, then one of these. The eids are strictly increasing by
    /// [`eid_cmp`]; [`decode_schema`] rejects any other list.
    OneOf(Vec<Span>),
}

/// A field of a record node.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SField {
    /// The key bytes (UTF-8).
    pub key: Span,
    pub req: bool,
    pub node: u32,
}

/// A type node.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum SNode {
    BoolAny,
    BoolTrue,
    BoolFalse,
    Long,
    Str,
    /// The type prefix `[u32 tlen][type]` of the key, and the valid UIDs.
    Entity(Span, SEids),
    Set(u32),
    /// The fields, sorted by key.
    Record(Vec<SField>),
    Decimal,
    Datetime,
    Duration,
    Ip,
}

/// An entity type of the schema.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SEntry {
    /// The type prefix of the key.
    pub tyk: Span,
    pub eids: SEids,
    /// A record node.
    pub attrs: u32,
    /// An entity node for each allowed ancestor type.
    pub ancestors: Vec<u32>,
    pub tags: Option<u32>,
}

/// An action of the schema.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct SAction {
    /// The key bytes of the action's UID.
    pub key: Span,
    /// The key bytes of its ancestors.
    pub ancestors: Vec<Span>,
    /// An entity node for each allowed principal type.
    pub principals: Vec<u32>,
    pub resources: Vec<u32>,
    /// A record node.
    pub context: u32,
}

/// A decoded compiled schema.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct KSchema {
    /// The bytes `decode_schema` read; every [`Span`] is a range of them.
    pub bytes: Vec<u8>,
    pub nodes: Vec<SNode>,
    pub ets: Vec<SEntry>,
    pub acts: Vec<SAction>,
    /// The positions in `acts` of the actions sorted by their keys
    /// (`actionOrder`): `check_request` finds the action of a request by
    /// bisection. Nothing checks the order; an action it does not find is not
    /// accepted.
    pub order: Vec<u32>,
}

/// Why [`decode_schema`] rejected the bytes. The positions are offsets in the
/// input.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum SchemaError {
    /// A read failed.
    Decode(DecodeError),
    /// The first four bytes are not `CESC`.
    Magic,
    /// The version is not from `SCHEMA_MIN_VERSION` to `SCHEMA_VERSION`.
    Version(u32),
    /// A node code above 11.
    Node(usize, u8),
    /// A flag other than 0 and 1.
    Flag(usize, u8),
    /// Bytes after the actions.
    Trailing(usize),
    /// An eid list that is not strictly increasing; the offset of its flag byte.
    Unsorted(usize),
}

// Decoding.

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_u8(b: &Vec<u8>, pos: usize) -> Result<(u8, usize), SchemaError> {
    match rd_byte(b, pos) {
        Ok(r) => Ok(r),
        Err(e) => Err(SchemaError::Decode(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_u32w(b: &Vec<u8>, pos: usize) -> Result<(u32, usize), SchemaError> {
    match rd_word(b, pos) {
        Ok(r) => Ok(r),
        Err(e) => Err(SchemaError::Decode(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((n, q)) ==> q <= b.len() && n <= u32::MAX
))]
fn rd_n(b: &Vec<u8>, pos: usize) -> Result<(usize, usize), SchemaError> {
    match rd_count(b, pos) {
        Ok(r) => Ok(r),
        Err(e) => Err(SchemaError::Decode(e)),
    }
}

/// A `str`: the span of its bytes. The bytes are not checked to be UTF-8:
/// the checks only compare them with the bytes of packed values.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((sp, q)) ==> pos < q && q <= b.len() && sp.o + sp.n == q
))]
fn rd_str(b: &Vec<u8>, pos: usize) -> Result<(Span, usize), SchemaError> {
    let (n, o) = rd_u32w(b, pos)?;
    let n = n as usize;
    if o <= pos || n > b.len() - o {
        return Err(SchemaError::Decode(DecodeError::End(o)));
    }
    Ok((Span { o, n }, o + n))
}

/// A `str`: the span of the whole `[u32 len][bytes]`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> pos < q && q <= b.len()
))]
fn rd_lstr(b: &Vec<u8>, pos: usize) -> Result<(Span, usize), SchemaError> {
    let (_, q) = rd_str(b, pos)?;
    Ok((Span { o: pos, n: q - pos }, q))
}

/// Two `str`s, a type and an eid: the span of both, which is the key of the
/// UID.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_uid(b: &Vec<u8>, pos: usize) -> Result<(Span, usize), SchemaError> {
    let (_, q1) = rd_lstr(b, pos)?;
    let (_, q2) = rd_lstr(b, q1)?;
    Ok((
        Span {
            o: pos,
            n: q2 - pos,
        },
        q2,
    ))
}

/// `k` words.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_words(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<u32>, usize), SchemaError> {
    let mut v: Vec<u32> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (x, q) = rd_u32w(b, p)?;
        v.push(x);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// A counted list of words.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_word_list(b: &Vec<u8>, pos: usize) -> Result<(Vec<u32>, usize), SchemaError> {
    let (n, q) = rd_n(b, pos)?;
    rd_words(b, q, n)
}

/// `k` eids, as spans `[u32 elen][eid]`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_eid_keys(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<Span>, usize), SchemaError> {
    let mut v: Vec<Span> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (e, q) = rd_lstr(b, p)?;
        v.push(e);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// Checks that the eids of the spans `ks` of `b` are strictly increasing by [`eid_cmp`];
/// [`rd_eids`] rejects a list for which it returns `false`.
fn eids_sorted(b: &Vec<u8>, ks: &Vec<Span>) -> bool {
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i,
        decreases ks.len() - i
    ))]
    while i < ks.len() {
        let k = ks[i - 1];
        if eid_cmp(b, k.o, k.n, b, ks[i]) != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Reads the valid eids of a type: flag 0 for any eid, or flag 1 and a list of eids, which must
/// be strictly increasing by [`eid_cmp`] (else [`SchemaError::Unsorted`] with the offset `pos`
/// of the flag byte).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_eids(b: &Vec<u8>, pos: usize) -> Result<(SEids, usize), SchemaError> {
    let (f, q) = rd_u8(b, pos)?;
    if f == 0 {
        Ok((SEids::Any, q))
    } else if f == 1 {
        let (n, q2) = rd_n(b, q)?;
        let (ks, q3) = rd_eid_keys(b, q2, n)?;
        if eids_sorted(b, &ks) {
            Ok((SEids::OneOf(ks), q3))
        } else {
            Err(SchemaError::Unsorted(pos))
        }
    } else {
        Err(SchemaError::Flag(pos, f))
    }
}

/// `k` fields of a record node.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_fields(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<SField>, usize), SchemaError> {
    let mut v: Vec<SField> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (key, q1) = rd_str(b, p)?;
        let (r, q2) = rd_u8(b, q1)?;
        if r > 1 {
            return Err(SchemaError::Flag(q1, r));
        }
        let (node, q3) = rd_u32w(b, q2)?;
        v.push(SField {
            key,
            req: r == 1,
            node,
        });
        p = q3;
        i += 1;
    }
    Ok((v, p))
}

/// One node.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_node(b: &Vec<u8>, pos: usize) -> Result<(SNode, usize), SchemaError> {
    let (c, q) = rd_u8(b, pos)?;
    if c == 0 {
        Ok((SNode::BoolAny, q))
    } else if c == 1 {
        Ok((SNode::BoolTrue, q))
    } else if c == 2 {
        Ok((SNode::BoolFalse, q))
    } else if c == 3 {
        Ok((SNode::Long, q))
    } else if c == 4 {
        Ok((SNode::Str, q))
    } else if c == 5 {
        let (tyk, q1) = rd_lstr(b, q)?;
        let (eids, q2) = rd_eids(b, q1)?;
        Ok((SNode::Entity(tyk, eids), q2))
    } else if c == 6 {
        let (j, q1) = rd_u32w(b, q)?;
        Ok((SNode::Set(j), q1))
    } else if c == 7 {
        let (n, q1) = rd_n(b, q)?;
        let (fs, q2) = rd_fields(b, q1, n)?;
        Ok((SNode::Record(fs), q2))
    } else if c == 8 {
        Ok((SNode::Decimal, q))
    } else if c == 9 {
        Ok((SNode::Datetime, q))
    } else if c == 10 {
        Ok((SNode::Duration, q))
    } else if c == 11 {
        Ok((SNode::Ip, q))
    } else {
        Err(SchemaError::Node(pos, c))
    }
}

/// `k` nodes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_nodes(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<SNode>, usize), SchemaError> {
    let mut v: Vec<SNode> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (x, q) = rd_node(b, p)?;
        v.push(x);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// One entity type.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_entry(b: &Vec<u8>, pos: usize) -> Result<(SEntry, usize), SchemaError> {
    let (tyk, q1) = rd_lstr(b, pos)?;
    let (eids, q2) = rd_eids(b, q1)?;
    let (attrs, q3) = rd_u32w(b, q2)?;
    let (ancestors, q4) = rd_word_list(b, q3)?;
    let (f, q5) = rd_u8(b, q4)?;
    if f == 0 {
        Ok((
            SEntry {
                tyk,
                eids,
                attrs,
                ancestors,
                tags: None,
            },
            q5,
        ))
    } else if f == 1 {
        let (t, q6) = rd_u32w(b, q5)?;
        Ok((
            SEntry {
                tyk,
                eids,
                attrs,
                ancestors,
                tags: Some(t),
            },
            q6,
        ))
    } else {
        Err(SchemaError::Flag(q4, f))
    }
}

/// `k` entity types.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_entries(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<SEntry>, usize), SchemaError> {
    let mut v: Vec<SEntry> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (x, q) = rd_entry(b, p)?;
        v.push(x);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// `k` UIDs, as keys.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_uid_keys(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<Span>, usize), SchemaError> {
    let mut v: Vec<Span> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (u, q) = rd_uid(b, p)?;
        v.push(u);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// One action.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_action(b: &Vec<u8>, pos: usize) -> Result<(SAction, usize), SchemaError> {
    let (key, q2) = rd_uid(b, pos)?;
    let (n, q3) = rd_n(b, q2)?;
    let (ancestors, q4) = rd_uid_keys(b, q3, n)?;
    let (principals, q5) = rd_word_list(b, q4)?;
    let (resources, q6) = rd_word_list(b, q5)?;
    let (context, q7) = rd_u32w(b, q6)?;
    Ok((
        SAction {
            key,
            ancestors,
            principals,
            resources,
            context,
        },
        q7,
    ))
}

/// `k` actions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= b.len()
    ensures r matches Ok((_, q)) ==> q <= b.len()
))]
fn rd_actions(b: &Vec<u8>, pos: usize, k: usize) -> Result<(Vec<SAction>, usize), SchemaError> {
    let mut v: Vec<SAction> = Vec::new();
    let mut p = pos;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k, p <= b.len(),
        decreases k - i
    ))]
    while i < k {
        let (x, q) = rd_action(b, p)?;
        v.push(x);
        p = q;
        i += 1;
    }
    Ok((v, p))
}

/// The nodes, entity types, actions and order of the actions of a compiled
/// schema.
type Tables = (Vec<SNode>, Vec<SEntry>, Vec<SAction>, Vec<u32>);

/// The tables of the compiled schema in `b`.
fn decode_tables(b: &Vec<u8>) -> Result<Tables, SchemaError> {
    if b.len() < 4 || b[0] != 67 || b[1] != 69 || b[2] != 83 || b[3] != 67 {
        return Err(SchemaError::Magic);
    }
    let (v, q0) = rd_u32w(b, 4)?;
    if v < SCHEMA_MIN_VERSION || v > SCHEMA_VERSION {
        return Err(SchemaError::Version(v));
    }
    // The schema id, which the kernel does not read.
    if b.len() - q0 < SCHEMA_ID_LEN {
        return Err(SchemaError::Decode(DecodeError::End(q0)));
    }
    let (nn, q1) = rd_n(b, q0 + SCHEMA_ID_LEN)?;
    let (nodes, q2) = rd_nodes(b, q1, nn)?;
    let (ne, q3) = rd_n(b, q2)?;
    let (ets, q4) = rd_entries(b, q3, ne)?;
    let (na, q5) = rd_n(b, q4)?;
    let (acts, q6) = rd_actions(b, q5, na)?;
    let (order, q7) = rd_word_list(b, q6)?;
    if q7 != b.len() {
        return Err(SchemaError::Trailing(q7));
    }
    Ok((nodes, ets, acts, order))
}

/// Decode the compiled schema `cedarc --schema` writes. The tables refer to
/// the bytes, which the result keeps.
pub fn decode_schema(b: Vec<u8>) -> Result<KSchema, SchemaError> {
    let (nodes, ets, acts, order) = decode_tables(&b)?;
    Ok(KSchema {
        bytes: b,
        nodes,
        ets,
        acts,
        order,
    })
}

// Keys.

#[cfg(verus_keep_ghost)]
verus! {

/// `s1[o1..o1+n] == s2[o2..o2+n]`, both ranges in their sequences (`same_bytes`).
pub open spec fn spec_same_bytes(s1: Seq<u8>, o1: int, s2: Seq<u8>, o2: int, n: int) -> bool {
    &&& 0 <= n <= s1.len() && 0 <= o1 <= s1.len() - n && n <= s2.len() && 0 <= o2 <= s2.len() - n
    &&& s1.subrange(o1, o1 + n) == s2.subrange(o2, o2 + n)
}

/// `s[ko..ko+kl]` is the span `k` of `bf` (`key_is`).
pub open spec fn spec_key_is(s: Seq<u8>, ko: int, kl: int, bf: Seq<u8>, k: Span) -> bool {
    kl == k.n && spec_same_bytes(s, ko, bf, k.o as int, kl)
}

/// `s[ko..ko+kl]` is one of the spans `ks` of `bf` (`key_in`).
pub open spec fn spec_key_in(s: Seq<u8>, ko: int, kl: int, bf: Seq<u8>, ks: Seq<Span>) -> bool {
    exists|j: int| 0 <= j < ks.len() && #[trigger] spec_key_is(s, ko, kl, bf, ks[j])
}

} // verus!

/// `s1[o1..o1+n] == s2[o2..o2+n]`, and both ranges are in their vectors: a
/// copy of `mem::bytes_eq`, because calling `mem::bytes_eq` from here slows
/// `mem::ref_eq` and the VM loop (as in `decode::key_eq`).
///
/// The ranges are compared as two slices of length `n`, so that the loop has
/// no bounds test: comparing `s1[o1 + i]` with `s2[o2 + i]` slows
/// `check_entities` and `check_request`, whose keys are spans of the schema
/// bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_same_bytes(s1@, o1 as int, s2@, o2 as int, n as int)
))]
pub fn same_bytes(s1: &Vec<u8>, o1: usize, s2: &Vec<u8>, o2: usize, n: usize) -> bool {
    if n > s1.len() || o1 > s1.len() - n || n > s2.len() || o2 > s2.len() - n {
        return false;
    }
    same_slices(&s1.as_slice()[o1..o1 + n], &s2.as_slice()[o2..o2 + n])
}

/// `a == b`: a `memcmp`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (a@ == b@)))]
fn same_slices(a: &[u8], b: &[u8]) -> bool {
    let r = a == b;
    proof! {
        assert(<[u8] as PartialEqSpec>::obeys_eq_spec());
        assert(<u8 as PartialEqSpec>::obeys_eq_spec());
        assert(r == PartialEqSpec::eq_spec(a, b));
        if r {
            assert(a@ =~= b@);
        } else if a@ == b@ {
            assert(PartialEqSpec::eq_spec(a, b));
        }
    }
    r
}

/// `s[ko..ko+kl]` is the span `k` of the schema bytes `bf`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_key_is(s@, ko as int, kl as int, bf@, k)
))]
#[inline(always)]
pub fn key_is(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, k: Span) -> bool {
    kl == k.n && same_bytes(s, ko, bf, k.o, kl)
}

/// `s[ko..ko+kl]` starts with the span `p` of `bf`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> p.n <= kl
))]
#[inline(always)]
pub fn key_starts(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, p: Span) -> bool {
    p.n <= kl && same_bytes(s, ko, bf, p.o, p.n)
}

/// `s[ko..ko+kl]` is one of the spans `ks` of `bf`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_key_in(s@, ko as int, kl as int, bf@, ks@)
))]
pub(crate) fn key_in(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, ks: &Vec<Span>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ks.len(),
            forall|j: int| 0 <= j < i ==> !#[trigger] spec_key_is(s@, ko as int, kl as int, bf@, ks@[j]),
        decreases ks.len() - i
    ))]
    while i < ks.len() {
        if key_is(s, ko, kl, bf, ks[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// `s[ko..ko+kl]` against the span `k` of `bf`, by length, then in
/// lexicographic order (`keyLe`): 0 if it is before, 1 if equal, 2 if after,
/// 3 if a range is not in its vector.
fn key_cmp(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, k: Span) -> u8 {
    if kl > s.len() || ko > s.len() - kl || k.n > bf.len() || k.o > bf.len() - k.n {
        return 3;
    }
    if kl < k.n {
        return 0;
    }
    if kl > k.n {
        return 2;
    }
    let a = &s.as_slice()[ko..ko + kl];
    let b = &bf.as_slice()[k.o..k.o + k.n];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if a[i] < b[i] {
            return 0;
        }
        if a[i] > b[i] {
            return 2;
        }
        i += 1;
    }
    1
}

/// Compares the slices `a` and `b` lexicographically, a proper prefix first: returns 0 if `a` is
/// before `b`, 1 if they are equal, 2 if `a` is after `b`.
fn slice_cmp(a: &[u8], b: &[u8]) -> u8 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n <= a.len(), n <= b.len(),
        decreases n - i
    ))]
    while i < n {
        if a[i] < b[i] {
            return 0;
        }
        if a[i] > b[i] {
            return 2;
        }
        i += 1;
    }
    if a.len() < b.len() {
        0
    } else if a.len() == b.len() {
        1
    } else {
        2
    }
}

/// The eid of `s[ko..ko+kl]` against that of the span `k` of `bf`, both of the form
/// `[u32 elen][eid]`, by the bytes after the length word ([`slice_cmp`]): 0 if it is
/// before, 1 if equal, 2 if after, 3 if a range is shorter than the length word or not in its
/// vector.
pub fn eid_cmp(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, k: Span) -> u8 {
    if kl < 4
        || k.n < 4
        || kl > s.len()
        || ko > s.len() - kl
        || k.n > bf.len()
        || k.o > bf.len() - k.n
    {
        return 3;
    }
    slice_cmp(
        &s.as_slice()[ko + 4..ko + kl],
        &bf.as_slice()[k.o + 4..k.o + k.n],
    )
}

/// `s[ko..ko+kl]` is one of the spans `ks` of `bf`, found by bisection: the eids of `ks` are
/// strictly increasing by [`eid_cmp`], as in every [`SEids::OneOf`] list.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> spec_key_in(s@, ko as int, kl as int, bf@, ks@)
))]
fn eid_in_sorted(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, ks: &Vec<Span>) -> bool {
    let mut lo: usize = 0;
    let mut hi: usize = ks.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= hi, hi <= ks.len(),
        decreases hi - lo
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let c = eid_cmp(s, ko, kl, bf, ks[mid]);
        if c == 1 {
            return key_is(s, ko, kl, bf, ks[mid]);
        }
        if c == 0 {
            hi = mid;
        } else if c == 2 {
            lo = mid + 1;
        } else {
            return false;
        }
    }
    false
}

/// The key `s[ko..ko+kl]` is a valid UID of the type of prefix `tyk`: it
/// starts with `tyk`, and the rest is any eid or one of the listed ones.
///
/// Inlined into its callers: called out of line, it adds a call per entity and per ancestor to
/// the store check (`check_entities_closed`), which then executes up to 25% more instructions.
#[inline(always)]
fn key_ok(s: &Vec<u8>, ko: usize, kl: usize, bf: &Vec<u8>, tyk: Span, eids: &SEids) -> bool {
    if !key_starts(s, ko, kl, bf, tyk) {
        return false;
    }
    match eids {
        SEids::Any => true,
        SEids::OneOf(ks) => {
            ko <= usize::MAX - tyk.n && eid_in_sorted(s, ko + tyk.n, kl - tyk.n, bf, ks)
        }
    }
}

/// The key `s[ko..ko+kl]` is a valid UID of the entity node `i`.
fn key_node(bf: &Vec<u8>, nodes: &Vec<SNode>, i: u32, s: &Vec<u8>, ko: usize, kl: usize) -> bool {
    if i as usize >= nodes.len() {
        return false;
    }
    match &nodes[i as usize] {
        SNode::Entity(tyk, eids) => key_ok(s, ko, kl, bf, *tyk, eids),
        _ => false,
    }
}

/// The key `s[ko..ko+kl]` is a valid UID of one of the entity nodes `is`.
fn key_any(
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    is: &Vec<u32>,
    s: &Vec<u8>,
    ko: usize,
    kl: usize,
) -> bool {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= is.len(),
        decreases is.len() - j
    ))]
    while j < is.len() {
        if key_node(bf, nodes, is[j], s, ko, kl) {
            return true;
        }
        j += 1;
    }
    false
}

// Values.

/// The value at `a` is an instance of node `i`; `bf` holds the strings of the
/// nodes.
///
/// `check_value`, `check_set` and `check_fields` are mutually recursive; each
/// loop is in a function of its own. A set's element node and a record's field
/// nodes must have a smaller index than the set or record node.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases i, 2int
))]
pub fn check_value(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    a: u32,
    i: u32,
) -> bool {
    if i as usize >= nodes.len() {
        return false;
    }
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    let t = tag_at(s, o);
    match &nodes[i as usize] {
        SNode::BoolAny => t == TAG_BOOL,
        SNode::BoolTrue => t == TAG_BOOL && read_bool(s, o),
        SNode::BoolFalse => t == TAG_BOOL && !read_bool(s, o),
        SNode::Long => t == TAG_INT,
        SNode::Str => t == TAG_STR,
        SNode::Entity(tyk, eids) => {
            if t != TAG_UID {
                return false;
            }
            let (ko, kl) = uid_key(s, o);
            key_ok(s, ko, kl, bf, *tyk, eids)
        }
        SNode::Set(j) => {
            if t != TAG_SET || *j >= i {
                return false;
            }
            check_set(st, rq, li, wk, bf, nodes, a, *j, count(s, o))
        }
        SNode::Record(fs) => {
            if t != TAG_REC {
                return false;
            }
            check_fields(st, rq, li, wk, bf, nodes, a, i, fs, count(s, o))
                && check_required(st, rq, li, wk, bf, a, fs)
        }
        SNode::Decimal => t == TAG_DEC,
        SNode::Datetime => t == TAG_DT,
        SNode::Duration => t == TAG_DUR,
        SNode::Ip => t == TAG_IP,
    }
}

/// Every one of the `n` elements of the set at `a` is an instance of node
/// `j`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases j, 3int
))]
pub fn check_set(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    a: u32,
    j: u32,
    n: u32,
) -> bool {
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    let mut k: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= n, o < crate::mem::SEG_MAX,
        decreases n - k
    ))]
    while k < n {
        if !check_value(st, rq, li, wk, bf, nodes, set_elem(s, o, k), j) {
            return false;
        }
        k += 1;
    }
    true
}

/// The position in `fs` of the field whose key is `s[p..p+n]`. The search
/// starts at `h` and wraps around: the fields of a record value and of its
/// node are both sorted, so the field after the previous match is usually the
/// next one.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(x) ==> x < fs.len()
))]
fn find_field(
    fs: &Vec<SField>,
    bf: &Vec<u8>,
    s: &Vec<u8>,
    p: usize,
    n: usize,
    h: usize,
) -> Option<usize> {
    let len = fs.len();
    let mut x: usize = if h < len { h } else { 0 };
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= len, len == fs.len(), len == 0 || x < len,
        decreases len - k
    ))]
    while k < len {
        if key_is(s, p, n, bf, fs[x].key) {
            return Some(x);
        }
        x = if x + 1 < len { x + 1 } else { 0 };
        k += 1;
    }
    None
}

/// Every one of the `n` fields of the record at `a` is a field of `fs`, the
/// fields of node `i`, and its value is an instance of the field's node.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases i, 1int
))]
pub fn check_fields(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    a: u32,
    i: u32,
    fs: &Vec<SField>,
    n: u32,
) -> bool {
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    let mut k: u32 = 0;
    let mut h: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= n, o < crate::mem::SEG_MAX,
        decreases n - k
    ))]
    while k < n {
        let (ka, va) = rec_field(s, o, k);
        let (p, len) = str_view(seg(st, rq, li, wk, ka), off(ka));
        match find_field(fs, bf, seg(st, rq, li, wk, ka), p, len, h) {
            Some(x) => {
                let c = fs[x].node;
                if c >= i || !check_value(st, rq, li, wk, bf, nodes, va, c) {
                    return false;
                }
                h = x + 1;
            }
            None => {
                return false;
            }
        }
        k += 1;
    }
    true
}

/// Every required field of `fs` is a field of the record at `a`.
pub fn check_required(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    bf: &Vec<u8>,
    a: u32,
    fs: &Vec<SField>,
) -> bool {
    let mut x: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant x <= fs.len(),
        decreases fs.len() - x
    ))]
    while x < fs.len() {
        if fs[x].req {
            let k = fs[x].key;
            match rec_find(st, rq, li, wk, a, bf, k.o, k.n) {
                Some(_) => {}
                None => {
                    return false;
                }
            }
        }
        x += 1;
    }
    true
}

/// The value at `a` is an instance of one of the nodes `is`.
pub fn check_any(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    a: u32,
    is: &Vec<u32>,
) -> bool {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= is.len(),
        decreases is.len() - j
    ))]
    while j < is.len() {
        if check_value(st, rq, li, wk, bf, nodes, a, is[j]) {
            return true;
        }
        j += 1;
    }
    false
}

// Requests.

/// The packed request (`vars`, in the segments) is in an environment of the
/// schema: Cedar's `validateRequest`. The action of the request is found by
/// bisection over `ks.order`.
pub fn check_request(
    ks: &KSchema,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    vars: &Vars,
) -> bool {
    let bf = &ks.bytes;
    let sa = seg(st, rq, li, wk, vars.action);
    let (ko, kl) = uid_key(sa, off(vars.action));
    match find_action_sorted(ks, sa, ko, kl) {
        Some(x) => {
            let act = &ks.acts[x];
            check_any(
                st,
                rq,
                li,
                wk,
                bf,
                &ks.nodes,
                vars.principal,
                &act.principals,
            ) && check_any(st, rq, li, wk, bf, &ks.nodes, vars.resource, &act.resources)
                && check_value(st, rq, li, wk, bf, &ks.nodes, vars.context, act.context)
        }
        None => false,
    }
}

/// The position in `ks.acts` of the action whose key is `s[ko..ko+kl]`, found by bisection over
/// `ks.order` (the actions sorted by key, `keyLe`). `None` if the bisection does not find it,
/// or if `ks.order` names a position out of `ks.acts`. Two Lean theorems on the Aeneas
/// translation state that a returned position is in `ks.acts` with the searched key
/// (`CedarxProofs.SchemaCheck.find_action_sorted_ok`), and that on a schema with the action
/// order `cedarc` writes (`OrderR`) and distinct action UIDs the search returns the position of
/// the action whose key is searched (`CedarxProofs.SchemaComplete.find_action_sorted_true`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(x) ==> x < ks.acts.len()
        && spec_key_is(s@, ko as int, kl as int, ks.bytes@, ks.acts@[x as int].key)
))]
pub fn find_action_sorted(ks: &KSchema, s: &Vec<u8>, ko: usize, kl: usize) -> Option<usize> {
    let bf = &ks.bytes;
    let mut lo: usize = 0;
    let mut hi: usize = ks.order.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= hi, hi <= ks.order.len(), bf@ == ks.bytes@,
        decreases hi - lo
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let x = ks.order[mid] as usize;
        if x >= ks.acts.len() {
            return None;
        }
        let k = ks.acts[x].key;
        if key_is(s, ko, kl, bf, k) {
            return Some(x);
        }
        let c = key_cmp(s, ko, kl, bf, k);
        if c == 0 {
            hi = mid;
        } else if c == 2 {
            lo = mid + 1;
        } else {
            return None;
        }
    }
    None
}

// Entities.

/// The first entity type whose prefix starts the key `s[ko..ko+kl]`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(x) ==> x < ets.len()
))]
pub fn find_entry(
    ets: &Vec<SEntry>,
    bf: &Vec<u8>,
    s: &Vec<u8>,
    ko: usize,
    kl: usize,
) -> Option<usize> {
    let mut x: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant x <= ets.len(),
        decreases ets.len() - x
    ))]
    while x < ets.len() {
        if key_starts(s, ko, kl, bf, ets[x].tyk) {
            return Some(x);
        }
        x += 1;
    }
    None
}

/// The key of every ancestor of entry `i` is a valid UID of one of the entity
/// nodes `is`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < usize::MAX))]
fn ancestors_ok(
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    ix: &SortedIndex,
    i: usize,
    is: &Vec<u32>,
) -> bool {
    let lo = rd_at(&ix.anc_start, i) as usize;
    let hi = rd_at(&ix.anc_start, i + 1) as usize;
    let mut j: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= j,
        decreases hi - j
    ))]
    while j < hi {
        let (ko, kl) = ix.key(rd_at(&ix.ancs, j) as usize);
        if !key_any(bf, nodes, is, &ix.keys, ko, kl) {
            return false;
        }
        j += 1;
    }
    true
}

/// The key of every ancestor `ancs[lo..hi]` is one of `ks`.
fn ancestors_in(ix: &SortedIndex, lo: usize, hi: usize, bf: &Vec<u8>, ks: &Vec<Span>) -> bool {
    let mut j: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= j,
        decreases hi - j
    ))]
    while j < hi {
        let (ko, kl) = ix.key(rd_at(&ix.ancs, j) as usize);
        if !key_in(&ix.keys, ko, kl, bf, ks) {
            return false;
        }
        j += 1;
    }
    true
}

/// Each of `ks` is the key of one of the ancestors `ancs[lo..hi]`.
fn ancestors_cover(ix: &SortedIndex, lo: usize, hi: usize, bf: &Vec<u8>, ks: &Vec<Span>) -> bool {
    let mut x: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant x <= ks.len(),
        decreases ks.len() - x
    ))]
    while x < ks.len() {
        if !has_ancestor(ix, lo, hi, bf, ks[x]) {
            return false;
        }
        x += 1;
    }
    true
}

/// The ancestors of entry `i` are the keys `ks`: each is one of them, and each
/// of them is one of the ancestors.
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < usize::MAX))]
fn ancestors_are(ix: &SortedIndex, i: usize, bf: &Vec<u8>, ks: &Vec<Span>) -> bool {
    let lo = rd_at(&ix.anc_start, i) as usize;
    let hi = rd_at(&ix.anc_start, i + 1) as usize;
    ancestors_in(ix, lo, hi, bf, ks) && ancestors_cover(ix, lo, hi, bf, ks)
}

/// One of the ancestors `ancs[lo..hi]` has the key `k`.
fn has_ancestor(ix: &SortedIndex, lo: usize, hi: usize, bf: &Vec<u8>, k: Span) -> bool {
    let mut j: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= j,
        decreases hi - j
    ))]
    while j < hi {
        let (ko, kl) = ix.key(rd_at(&ix.ancs, j) as usize);
        if key_is(&ix.keys, ko, kl, bf, k) {
            return true;
        }
        j += 1;
    }
    false
}

/// Every value of the `n` fields of the record at `a` is an instance of node
/// `t`.
fn tags_ok(
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    bf: &Vec<u8>,
    nodes: &Vec<SNode>,
    a: u32,
    t: u32,
    n: u32,
) -> bool {
    let s = seg(st, rq, li, wk, a);
    let o = off(a);
    let mut k: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= n, o < crate::mem::SEG_MAX,
        decreases n - k
    ))]
    while k < n {
        let (_, va) = rec_field(s, o, k);
        if !check_value(st, rq, li, wk, bf, nodes, va, t) {
            return false;
        }
        k += 1;
    }
    true
}

/// Entry `i` of the index, which has entity data, against its entity type or
/// its action. Its attribute and tag records are at the addresses `ix.attrs[i]` and
/// `ix.tags[i]`, which are read from the segment their tag names (`seg`): the store
/// segment `st` for the store's index, the request segment `rq` for an overlay's.
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < usize::MAX))]
pub fn check_entity(
    ks: &KSchema,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ix: &SortedIndex,
    i: usize,
) -> bool {
    let bf = &ks.bytes;
    let (ko, kl) = ix.key(i);
    let at = rd_at(&ix.attrs, i);
    let tg = rd_at(&ix.tags, i);
    let ntags = count(seg(st, rq, li, wk, tg), off(tg));
    match find_entry(&ks.ets, bf, &ix.keys, ko, kl) {
        Some(x) => {
            let en = &ks.ets[x];
            if !key_ok(&ix.keys, ko, kl, bf, en.tyk, &en.eids)
                || !check_value(st, rq, li, wk, bf, &ks.nodes, at, en.attrs)
                || !ancestors_ok(bf, &ks.nodes, ix, i, &en.ancestors)
            {
                return false;
            }
            match en.tags {
                Some(t) => tags_ok(st, rq, li, wk, bf, &ks.nodes, tg, t, ntags),
                None => ntags == 0,
            }
        }
        None => {
            if count(seg(st, rq, li, wk, at), off(at)) != 0 || ntags != 0 {
                return false;
            }
            match find_action_sorted(ks, &ix.keys, ko, kl) {
                Some(x) => ancestors_are(ix, i, bf, &ks.acts[x].ancestors),
                None => false,
            }
        }
    }
}

/// Every entry of the index with entity data passes `check_entity`.
fn entries_ok(
    ks: &KSchema,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ix: &SortedIndex,
) -> bool {
    let n = ix.has_data.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ix.has_data.len(),
        decreases n - i
    ))]
    while i < n {
        if flag_at(&ix.has_data, i) && !check_entity(ks, st, rq, li, wk, ix, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// The indexed store (`ix`, with the store segment `st`) matches the schema: Cedar's
/// `entitiesMatchEnvironment` on the store with the schema's actions that it lacks added, each
/// with no attributes, no tags and its schema ancestors. Every entry with entity data is checked;
/// an action of the schema need not be one of them. An action entity of the store must have no
/// attributes and no tags, and its ancestors in the index must be the schema's. The other three
/// segments are empty.
pub fn check_entities(ks: &KSchema, st: &Vec<u8>, ix: &SortedIndex) -> bool {
    let rq: Vec<u8> = Vec::new();
    let li: Vec<u8> = Vec::new();
    let wk: Vec<u8> = Vec::new();
    entries_ok(ks, st, &rq, &li, &wk, ix)
}

// Closed store check.

/// Checks entry `i` of the index `ix`, which has entity data, against its entity type or its
/// action, with the ancestors of an action entity closed over the schema's action hierarchy.
/// Returns `true` if [`check_entity`] accepts the entry, with the store segment `st` and three
/// empty segments, or if the entry is an action entity of the schema whose ancestors in `ix`,
/// closed over the schema's action hierarchy, are the action's schema ancestors (`action_closed`).
///
/// In the Lean spec, this is `checkEntity` on the entity that `closeActions` computes for the
/// entry. Soundness and completeness are proved on the Aeneas translation by
/// `CedarxProofs.StoreCheck.check_entity_closed_sound` and
/// `CedarxProofs.StoreCheck.check_entity_closed_complete`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < usize::MAX))]
pub fn check_entity_closed(ks: &KSchema, st: &Vec<u8>, ix: &SortedIndex, i: usize) -> bool {
    let rq: Vec<u8> = Vec::new();
    let li: Vec<u8> = Vec::new();
    let wk: Vec<u8> = Vec::new();
    check_entity(ks, st, &rq, &li, &wk, ix, i) || action_closed(ks, st, &rq, &li, &wk, ix, i)
}

/// Checks that entry `i` of the index `ix` is an action entity of the schema with closed
/// ancestors: its key has no entity type of the schema, its attribute and tag records have no
/// fields, its key is the key of the action at some position `x` of `ks.acts`, each of its
/// ancestors in `ix` is one of the ancestors of that action in the schema (`ancestors_in`), and
/// each schema ancestor of that action is one of its ancestors in `ix` or a schema ancestor of
/// one of them (`ancestors_cover_closed`).
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < usize::MAX))]
fn action_closed(
    ks: &KSchema,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    li: &Vec<u8>,
    wk: &Vec<u8>,
    ix: &SortedIndex,
    i: usize,
) -> bool {
    let bf = &ks.bytes;
    let (ko, kl) = ix.key(i);
    let at = rd_at(&ix.attrs, i);
    let tg = rd_at(&ix.tags, i);
    let ety = match find_entry(&ks.ets, bf, &ix.keys, ko, kl) {
        Some(_) => true,
        None => false,
    };
    if ety
        || count(seg(st, rq, li, wk, at), off(at)) != 0
        || count(seg(st, rq, li, wk, tg), off(tg)) != 0
    {
        return false;
    }
    let lo = rd_at(&ix.anc_start, i) as usize;
    let hi = rd_at(&ix.anc_start, i + 1) as usize;
    match find_action_sorted(ks, &ix.keys, ko, kl) {
        Some(x) => {
            let ancs = &ks.acts[x].ancestors;
            ancestors_in(ix, lo, hi, bf, ancs) && ancestors_cover_closed(ks, ix, lo, hi, ancs)
        }
        None => false,
    }
}

/// Checks that each of the spans `ancs` of the schema bytes is the key of one of the ancestors
/// `ancs[lo..hi]` of the index `ix` (`has_ancestor`), or one of the schema ancestors of the
/// action whose key is one of them (`parent_has`).
fn ancestors_cover_closed(
    ks: &KSchema,
    ix: &SortedIndex,
    lo: usize,
    hi: usize,
    ancs: &Vec<Span>,
) -> bool {
    let mut x: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant x <= ancs.len(),
        decreases ancs.len() - x
    ))]
    while x < ancs.len() {
        if !has_ancestor(ix, lo, hi, &ks.bytes, ancs[x]) && !parent_has(ks, ix, lo, hi, ancs[x]) {
            return false;
        }
        x += 1;
    }
    true
}

/// Returns `true` if the key of one of the ancestors `ancs[lo..hi]` of the index `ix` is the
/// key of an action of `ks` (`find_action_sorted`) of which the span `k` of the schema bytes is
/// a schema ancestor.
fn parent_has(ks: &KSchema, ix: &SortedIndex, lo: usize, hi: usize, k: Span) -> bool {
    let mut j: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= j,
        decreases hi - j
    ))]
    while j < hi {
        let (ko, kl) = ix.key(rd_at(&ix.ancs, j) as usize);
        if action_has(ks, &ix.keys, ko, kl, k) {
            return true;
        }
        j += 1;
    }
    false
}

/// Returns `true` if `s[ko..ko+kl]` is the key of an action of `ks` (`find_action_sorted`) of
/// which the span `k` of the schema bytes is a schema ancestor.
fn action_has(ks: &KSchema, s: &Vec<u8>, ko: usize, kl: usize, k: Span) -> bool {
    match find_action_sorted(ks, s, ko, kl) {
        Some(y) => key_in(&ks.bytes, k.o, k.n, &ks.bytes, &ks.acts[y].ancestors),
        None => false,
    }
}

/// Checks that every entry of the index `ix` with entity data passes [`check_entity_closed`].
fn entries_closed_ok(ks: &KSchema, st: &Vec<u8>, ix: &SortedIndex) -> bool {
    let n = ix.has_data.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ix.has_data.len(),
        decreases n - i
    ))]
    while i < n {
        if flag_at(&ix.has_data, i) && !check_entity_closed(ks, st, ix, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Checks the indexed store (`ix`, with the store segment `st`) against the schema as
/// [`check_entities`] does, with [`check_entity_closed`] for each entry with entity data: the
/// ancestors of an action entity of the store need only be the schema ancestors of that action
/// once they are closed over the schema's action hierarchy.
///
/// In the Lean spec, this is `checkEntities cs (addActions cs es)`, where `es` is the store and
/// `cs` the compiled schema. The equivalence is proved on the Aeneas translation by
/// `CedarxProofs.StoreCheck.check_entities_closed_iff`.
pub fn check_entities_closed(ks: &KSchema, st: &Vec<u8>, ix: &SortedIndex) -> bool {
    entries_closed_ok(ks, st, ix)
}
