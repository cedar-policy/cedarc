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

//! `spec/CedarcSpec/Exec/SchemaCheck.lean`: node interning (73-128), the compilation of a
//! schema to its tables (130-217), and the parts the decoder of the compiled schema uses
//! (`version`, `idSize`, `actionOrder`, 290-311), and the writers of the compiled schema
//! (227-344). Where Lean looks up the index of a node in a `Std.HashMap`, which holds the last
//! index each node was pushed at, the Rust table indexes its node vector by buckets of a hash
//! (`node_hash`) and takes the largest index of an equal node in the bucket of the node, which
//! is its last index in the vector (`docs/CEDARC_RUST.md` §4). `Eids.hash`,
//! `hashEty` and `Node.hash` (73-87) are the `Hashable` instance of that map and are not ported.

use crate::arena::{enc_name, push_bytes, push_u8, push_u32};
use crate::assemble::uid_key;
use crate::canon::bytes_lt;
use crate::clone::{clone_bytes, clone_name, clone_path, clone_uid, clone_uids};
use crate::eq::{bytes_eq, name_eq, path_eq};
use crate::err::SchemaErr;
use crate::lookup::find_ets;
use crate::schema_decode::cesc_magic;
use crate::schema_tables::*;
use crate::sort::{Le, merge_sort};
use crate::types::*;
use crate::validate::environments;
use crate::wellformed::{schema_wf, uids_sorted};
use crate::wire::bytes_le;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The eids of the actions of `acts` whose type is `ety`, appended to `acc`
/// (`s.acts.toList.filterMap` of `eidsOf`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn action_eids(acc: Vec<Vec<u8>>, acts: &Vec<ActsEntry>, ety: &Name) -> Vec<Vec<u8>> {
    let mut out = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if name_eq(&acts[i].uid.ty, ety) {
            out.push(clone_bytes(&acts[i].uid.eid));
        }
        i += 1;
    }
    out
}

/// `eidsOf` (`SchemaCheck.lean:108`).
pub fn eids_of(s: &Schema, ety: &Name) -> Eids {
    match find_ets(&s.ets, ety) {
        Some(i) => match &s.ets[i].entry {
            Entry::Standard(_) => Eids::Any,
            Entry::Enum(es) => Eids::OneOf(action_eids(clone_path(es), &s.acts, ety)),
        },
        None => Eids::OneOf(action_eids(Vec::new(), &s.acts, ety)),
    }
}

/// `==` on `Eids` (derived `DecidableEq`).
pub fn eids_eq(a: &Eids, b: &Eids) -> bool {
    match (a, b) {
        (Eids::Any, Eids::Any) => true,
        (Eids::OneOf(x), Eids::OneOf(y)) => path_eq(x, y),
        _ => false,
    }
}

/// `==` on the fields of a record node.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn node_fields_eq(a: &Vec<(Vec<u8>, bool, usize)>, b: &Vec<(Vec<u8>, bool, usize)>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !(bytes_eq(&a[i].0, &b[i].0) && a[i].1 == b[i].1 && a[i].2 == b[i].2) {
            return false;
        }
        i += 1;
    }
    true
}

/// `==` on `Node` (derived `DecidableEq`).
pub fn node_eq(a: &Node, b: &Node) -> bool {
    match (a, b) {
        (Node::BoolAny, Node::BoolAny) => true,
        (Node::BoolTrue, Node::BoolTrue) => true,
        (Node::BoolFalse, Node::BoolFalse) => true,
        (Node::Long, Node::Long) => true,
        (Node::String, Node::String) => true,
        (Node::Entity(t, e), Node::Entity(u, f)) => name_eq(t, u) && eids_eq(e, f),
        (Node::Set(i), Node::Set(j)) => *i == *j,
        (Node::Record(fs), Node::Record(gs)) => node_fields_eq(fs, gs),
        (Node::Decimal, Node::Decimal) => true,
        (Node::Datetime, Node::Datetime) => true,
        (Node::Duration, Node::Duration) => true,
        (Node::Ipaddr, Node::Ipaddr) => true,
        _ => false,
    }
}

/// `Tbl` (`SchemaCheck.lean:117`) with `buckets` for the map `idx`: bucket `b` holds the
/// indices `j` with `node_hash(&nodes[j]) % buckets.len() == b`.
pub struct Tbl {
    pub nodes: Vec<Node>,
    pub buckets: Vec<Vec<usize>>,
}

/// The empty table (`{}`).
pub fn empty_tbl() -> Tbl {
    Tbl {
        nodes: Vec::new(),
        buckets: Vec::new(),
    }
}

/// One step of FNV-1a on a word.
pub fn hash_word(h: usize, x: usize) -> usize {
    (h ^ x).wrapping_mul(16777619)
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn hash_bytes(h: usize, b: &Vec<u8>) -> usize {
    let mut r = h;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= b.len(),
        decreases b.len() - i
    ))]
    while i < b.len() {
        r = hash_word(r, b[i] as usize);
        i += 1;
    }
    hash_word(r, b.len())
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn hash_path(h: usize, p: &Vec<Vec<u8>>) -> usize {
    let mut r = h;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= p.len(),
        decreases p.len() - i
    ))]
    while i < p.len() {
        r = hash_bytes(r, &p[i]);
        i += 1;
    }
    hash_word(r, p.len())
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn hash_fields(h: usize, fs: &Vec<(Vec<u8>, bool, usize)>) -> usize {
    let mut r = h;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        r = hash_word(
            hash_word(hash_bytes(r, &fs[i].0), fs[i].1 as usize),
            fs[i].2,
        );
        i += 1;
    }
    hash_word(r, fs.len())
}

/// A hash of a node: equal nodes have equal hashes.
pub fn node_hash(n: &Node) -> usize {
    let h = 2166136261;
    match n {
        Node::BoolAny => hash_word(h, 0),
        Node::BoolTrue => hash_word(h, 1),
        Node::BoolFalse => hash_word(h, 2),
        Node::Long => hash_word(h, 3),
        Node::String => hash_word(h, 4),
        Node::Entity(t, Eids::Any) => hash_path(hash_bytes(hash_word(h, 5), &t.id), &t.path),
        Node::Entity(t, Eids::OneOf(es)) => {
            hash_path(hash_path(hash_bytes(hash_word(h, 6), &t.id), &t.path), es)
        }
        Node::Set(i) => hash_word(hash_word(h, 7), *i),
        Node::Record(fs) => hash_fields(hash_word(h, 8), fs),
        Node::Decimal => hash_word(h, 9),
        Node::Datetime => hash_word(h, 10),
        Node::Duration => hash_word(h, 11),
        Node::Ipaddr => hash_word(h, 12),
    }
}

/// The largest index `j` in `b` with `ns[j]` equal to `n`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn best_in(ns: &Vec<Node>, b: &Vec<usize>, n: &Node) -> Option<usize> {
    let mut r: Option<usize> = None;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= b.len(),
        decreases b.len() - k
    ))]
    while k < b.len() {
        let e = b[k];
        let above = match r {
            Some(x) => x < e,
            None => true,
        };
        if above && e < ns.len() && node_eq(&ns[e], n) {
            r = Some(e);
        }
        k += 1;
    }
    r
}

/// The largest index `j` in the bucket of `h` with `nodes[j]` equal to `n`.
pub fn lookup(t: &Tbl, n: &Node, h: usize) -> Option<usize> {
    let nb = t.buckets.len();
    if nb == 0 {
        None
    } else {
        best_in(&t.nodes, &t.buckets[h % nb], n)
    }
}

/// `nb` buckets of the indices of `ns`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires nb > 0,
    ensures r.len() == nb
))]
pub fn rebuild(ns: &Vec<Node>, nb: usize) -> Vec<Vec<usize>> {
    let mut bs: Vec<Vec<usize>> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= nb, bs.len() == k,
        decreases nb - k
    ))]
    while k < nb {
        bs.push(Vec::new());
        k += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(), bs.len() == nb, nb > 0,
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        let b = node_hash(&ns[i]) % nb;
        bs[b].push(i);
        i += 1;
    }
    bs
}

/// The table with at least one bucket, and twice the buckets when there are as many nodes as
/// buckets.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.buckets.len() > 0
))]
pub fn grow(t: Tbl) -> Tbl {
    let nb = t.buckets.len();
    if nb == 0 {
        let bs = rebuild(&t.nodes, 16);
        Tbl {
            nodes: t.nodes,
            buckets: bs,
        }
    } else if t.nodes.len() < nb || nb > usize::MAX / 2 {
        t
    } else {
        let bs = rebuild(&t.nodes, 2 * nb);
        Tbl {
            nodes: t.nodes,
            buckets: bs,
        }
    }
}

/// `push` (`SchemaCheck.lean:128`); `h` is the hash of `n`.
pub fn push(t: Tbl, n: Node, h: usize) -> (Tbl, usize) {
    let t1 = grow(t);
    let i = t1.nodes.len();
    let mut nodes = t1.nodes;
    let mut buckets = t1.buckets;
    nodes.push(n);
    let b = h % buckets.len();
    buckets[b].push(i);
    (Tbl { nodes, buckets }, i)
}

/// `fs.all (·.2.2 < i)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fields_below(i: usize, fs: &Vec<(Vec<u8>, bool, usize)>) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= fs.len(),
        decreases fs.len() - k
    ))]
    while k < fs.len() {
        if !(fs[k].2 < i) {
            return false;
        }
        k += 1;
    }
    true
}

/// `Node.below` (`SchemaCheck.lean:122`).
pub fn node_below(i: usize, n: &Node) -> bool {
    match n {
        Node::Set(j) => *j < i,
        Node::Record(fs) => fields_below(i, fs),
        _ => true,
    }
}

/// `intern` (`SchemaCheck.lean:133`). `lookup` answers the last index of `n` in `t.nodes`,
/// where the node is `n`, so the check `t.nodes[j]? == some n` of Lean always holds here and
/// is left out.
pub fn intern(t: Tbl, n: Node) -> (Tbl, usize) {
    let h = node_hash(&n);
    match lookup(&t, &n, h) {
        Some(j) => {
            if node_below(j, &n) {
                (t, j)
            } else {
                push(t, n, h)
            }
        }
        None => push(t, n, h),
    }
}

/// `keysSorted` (`SchemaCheck.lean:139`) on the fields of a record type.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn keys_sorted(fs: &Vec<Field>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while fs.len() - i > 1 {
        if !bytes_lt(&fs[i].attr, &fs[i + 1].attr) {
            return false;
        }
        i += 1;
    }
    true
}

/// `maxDepth` (`SchemaCheck.lean:144`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const MAX_DEPTH: usize = 1000;

/// `compileType` (`SchemaCheck.lean:148`). The Verus measure is `(d, k)` with `k` 0, 1, 2 for
/// `compile_type`, `compile_fields`, `compile_record`: only `compile_type` lowers `d`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 0nat
))]
pub fn compile_type(
    s: &Schema,
    ns: Tbl,
    d: usize,
    t: &CedarType,
) -> Result<(Tbl, usize), SchemaErr> {
    if d == 0 {
        return Err(SchemaErr::TooDeep);
    }
    match t {
        CedarType::Bool(BoolType::AnyBool) => Ok(intern(ns, Node::BoolAny)),
        CedarType::Bool(BoolType::TT) => Ok(intern(ns, Node::BoolTrue)),
        CedarType::Bool(BoolType::FF) => Ok(intern(ns, Node::BoolFalse)),
        CedarType::Int => Ok(intern(ns, Node::Long)),
        CedarType::Str => Ok(intern(ns, Node::String)),
        CedarType::Entity(ety) => Ok(intern(ns, Node::Entity(clone_name(ety), eids_of(s, ety)))),
        CedarType::Ext(ExtType::Decimal) => Ok(intern(ns, Node::Decimal)),
        CedarType::Ext(ExtType::Datetime) => Ok(intern(ns, Node::Datetime)),
        CedarType::Ext(ExtType::Duration) => Ok(intern(ns, Node::Duration)),
        CedarType::Ext(ExtType::IpAddr) => Ok(intern(ns, Node::Ipaddr)),
        CedarType::Set(t1) => match compile_type(s, ns, d - 1, t1) {
            Ok((ns1, i)) => Ok(intern(ns1, Node::Set(i))),
            Err(e) => Err(e),
        },
        CedarType::Record(fs) => compile_record(s, ns, d - 1, fs),
    }
}

/// The `.record` case of `compileType` at depth `d + 1`; `compileType s ns maxDepth
/// (.record fs)` is `compile_record s ns (MAX_DEPTH - 1) fs`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 2nat
))]
pub fn compile_record(
    s: &Schema,
    ns: Tbl,
    d: usize,
    fs: &Vec<Field>,
) -> Result<(Tbl, usize), SchemaErr> {
    if keys_sorted(fs) {
        match compile_fields(s, ns, d, fs) {
            Ok((ns1, nfs)) => Ok(intern(ns1, Node::Record(nfs))),
            Err(e) => Err(e),
        }
    } else {
        Err(SchemaErr::UnsortedKeys)
    }
}

/// `compileFields` (`SchemaCheck.lean:169`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 1nat
))]
pub fn compile_fields(
    s: &Schema,
    ns: Tbl,
    d: usize,
    fs: &Vec<Field>,
) -> Result<(Tbl, Vec<(Vec<u8>, bool, usize)>), SchemaErr> {
    let mut t = ns;
    let mut out = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= fs.len(),
        decreases fs.len() - k
    ))]
    while k < fs.len() {
        match compile_type(s, t, d, &fs[k].ty) {
            Ok((t1, i)) => {
                t = t1;
                out.push((clone_bytes(&fs[k].attr), fs[k].required, i));
            }
            Err(e) => return Err(e),
        }
        k += 1;
    }
    Ok((t, out))
}

/// `entityNodes` (`SchemaCheck.lean:179`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entity_nodes(s: &Schema, ns: Tbl, tys: &Vec<Name>) -> (Tbl, Vec<usize>) {
    let mut t = ns;
    let mut out = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= tys.len(),
        decreases tys.len() - k
    ))]
    while k < tys.len() {
        let (t1, i) = intern(t, Node::Entity(clone_name(&tys[k]), eids_of(s, &tys[k])));
        t = t1;
        out.push(i);
        k += 1;
    }
    (t, out)
}

/// `compileTags` (`SchemaCheck.lean:187`).
pub fn compile_tags(
    s: &Schema,
    ns: Tbl,
    t: &Option<CedarType>,
) -> Result<(Tbl, Option<usize>), SchemaErr> {
    match t {
        Some(ty) => match compile_type(s, ns, MAX_DEPTH, ty) {
            Ok((ns1, i)) => Ok((ns1, Some(i))),
            Err(e) => Err(e),
        },
        None => Ok((ns, None)),
    }
}

/// `compileEntry` (`SchemaCheck.lean:192`) on a standard entry.
pub fn compile_std_entry(
    s: &Schema,
    ns: Tbl,
    ety: &Name,
    e: &StdEntry,
) -> Result<(Tbl, EntityEntry), SchemaErr> {
    match compile_record(s, ns, MAX_DEPTH - 1, &e.attrs) {
        Ok((ns1, attrs)) => {
            let (ns2, ancestors) = entity_nodes(s, ns1, &e.ancestors);
            match compile_tags(s, ns2, &e.tags) {
                Ok((ns3, tags)) => Ok((
                    ns3,
                    EntityEntry {
                        ety: clone_name(ety),
                        eids: Eids::Any,
                        attrs,
                        ancestors,
                        tags,
                    },
                )),
                Err(x) => Err(x),
            }
        }
        Err(x) => Err(x),
    }
}

/// `compileEntry` (`SchemaCheck.lean:192`) on an enum entry: no attributes, ancestors or tags.
pub fn compile_enum_entry(
    s: &Schema,
    ns: Tbl,
    ety: &Name,
    es: &Vec<Vec<u8>>,
) -> Result<(Tbl, EntityEntry), SchemaErr> {
    let no_attrs: Vec<Field> = Vec::new();
    let no_ancestors: Vec<Name> = Vec::new();
    match compile_record(s, ns, MAX_DEPTH - 1, &no_attrs) {
        Ok((ns1, attrs)) => {
            let (ns2, ancestors) = entity_nodes(s, ns1, &no_ancestors);
            Ok((
                ns2,
                EntityEntry {
                    ety: clone_name(ety),
                    eids: Eids::OneOf(clone_path(es)),
                    attrs,
                    ancestors,
                    tags: None,
                },
            ))
        }
        Err(x) => Err(x),
    }
}

/// `compileEntry` (`SchemaCheck.lean:192`).
pub fn compile_entry(
    s: &Schema,
    ns: Tbl,
    ety: &Name,
    e: &Entry,
) -> Result<(Tbl, EntityEntry), SchemaErr> {
    match e {
        Entry::Standard(se) => compile_std_entry(s, ns, ety, se),
        Entry::Enum(es) => compile_enum_entry(s, ns, ety, es),
    }
}

/// `compileAction` (`SchemaCheck.lean:200`).
pub fn compile_action(
    s: &Schema,
    ns: Tbl,
    uid: &Uid,
    a: &ActEntry,
) -> Result<(Tbl, ActionEntry), SchemaErr> {
    let (ns1, principals) = entity_nodes(s, ns, &a.applies_to_principal);
    let (ns2, resources) = entity_nodes(s, ns1, &a.applies_to_resource);
    match compile_record(s, ns2, MAX_DEPTH - 1, &a.context) {
        Ok((ns3, context)) => {
            if uids_sorted(&a.ancestors) {
                Ok((
                    ns3,
                    ActionEntry {
                        uid: clone_uid(uid),
                        ancestors: clone_uids(&a.ancestors),
                        principals,
                        resources,
                        context,
                    },
                ))
            } else {
                Err(SchemaErr::ActionAncestors)
            }
        }
        Err(x) => Err(x),
    }
}

/// `compileEntries` (`SchemaCheck.lean:209`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_entries(
    s: &Schema,
    ns: Tbl,
    ets: &Vec<EtsEntry>,
) -> Result<(Tbl, Vec<EntityEntry>), SchemaErr> {
    let mut t = ns;
    let mut out = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= ets.len(),
        decreases ets.len() - k
    ))]
    while k < ets.len() {
        match compile_entry(s, t, &ets[k].ty, &ets[k].entry) {
            Ok((t1, x)) => {
                t = t1;
                out.push(x);
            }
            Err(e) => return Err(e),
        }
        k += 1;
    }
    Ok((t, out))
}

/// `compileActions` (`SchemaCheck.lean:217`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_actions(
    s: &Schema,
    ns: Tbl,
    acts: &Vec<ActsEntry>,
) -> Result<(Tbl, Vec<ActionEntry>), SchemaErr> {
    let mut t = ns;
    let mut out = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= acts.len(),
        decreases acts.len() - k
    ))]
    while k < acts.len() {
        match compile_action(s, t, &acts[k].uid, &acts[k].entry) {
            Ok((t1, x)) => {
                t = t1;
                out.push(x);
            }
            Err(e) => return Err(e),
        }
        k += 1;
    }
    Ok((t, out))
}

/// `compileTables` (`SchemaCheck.lean:226`); `{}` is the empty table.
pub fn compile_tables(s: &Schema) -> Result<CompiledSchema, SchemaErr> {
    match compile_entries(s, empty_tbl(), &s.ets) {
        Ok((ns1, ets)) => match compile_actions(s, ns1, &s.acts) {
            Ok((ns2, acts)) => Ok(CompiledSchema {
                nodes: ns2.nodes,
                ets,
                acts,
            }),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `compileSchema` (`SchemaCheck.lean:232`).
pub fn compile_schema(s: &Schema) -> Result<CompiledSchema, SchemaErr> {
    match schema_wf(s) {
        Ok(()) => {}
        Err(e) => return Err(SchemaErr::NotWellFormed(e)),
    }
    if environments(s).len() == 0 {
        return Err(SchemaErr::NoEnvironment);
    }
    compile_tables(s)
}

/// `version` (`SchemaCheck.lean:306`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const VERSION: usize = 1;

/// `idSize` (`SchemaCheck.lean:309`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const ID_SIZE: usize = 32;

/// `schemaMax` (`SchemaCheck.lean`): the largest size in bytes of a compiled schema.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SCHEMA_MAX: usize = 4294967295;

/// Returns the compiled schema `b` if it has at most [`SCHEMA_MAX`] bytes, and
/// [`SchemaErr::TooLarge`] otherwise.
///
/// In the Lean spec, this is `checkSchemaSize` (`SchemaCheck.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res is Ok <==> b@.len() <= SCHEMA_MAX,
        res matches Ok(r) ==> r@ == b@,
))]
pub fn check_schema_size(b: Vec<u8>) -> Result<Vec<u8>, SchemaErr> {
    if b.len() <= SCHEMA_MAX {
        Ok(b)
    } else {
        Err(SchemaErr::TooLarge(b.len()))
    }
}

/// `keyLe` (`SchemaCheck.lean:321`).
pub fn key_le(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    a.len() < b.len() || (a.len() == b.len() && bytes_le(a, b))
}

/// `ks[i]!`: the key at `i`, `[]` out of range.
pub fn key_at<'a>(ks: &'a Vec<Vec<u8>>, empty: &'a Vec<u8>, i: usize) -> &'a Vec<u8> {
    if i < ks.len() { &ks[i] } else { empty }
}

/// The comparator `fun i j => keyLe ks[i]! ks[j]!` of `actionOrder`.
pub struct OrderLe {
    pub ks: Vec<Vec<u8>>,
    pub empty: Vec<u8>,
}

impl Le<usize> for OrderLe {
    fn le(&self, x: &usize, y: &usize) -> bool {
        key_le(
            key_at(&self.ks, &self.empty, *x),
            key_at(&self.ks, &self.empty, *y),
        )
    }
    fn dup(&self, x: &usize) -> usize {
        *x
    }
}

/// `acts.map (uidKey ·.uid)`; `uidKey` (`SchemaCheck.lean:313`) is `Assemble.uidKey` (57).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn action_keys(acts: &Vec<ActionEntry>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        out.push(uid_key(&acts[i].uid));
        i += 1;
    }
    out
}

/// `List.range n`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn range(n: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        out.push(i);
        i += 1;
    }
    out
}

/// `actionOrder` (`SchemaCheck.lean:325`).
pub fn action_order(acts: &Vec<ActionEntry>) -> Vec<usize> {
    let le = OrderLe {
        ks: action_keys(acts),
        empty: Vec::new(),
    };
    merge_sort(&le, &range(acts.len()))
}

/// `wu32` (`SchemaCheck.lean:243`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wu32(b: Vec<u8>, n: usize) -> Result<Vec<u8>, SchemaErr> {
    if n <= 4294967295 {
        Ok(push_u32(b, n as u32))
    } else {
        Err(SchemaErr::NotU32(n))
    }
}

/// `wstr` (`SchemaCheck.lean:247`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wstr(b: Vec<u8>, s: &Vec<u8>) -> Result<Vec<u8>, SchemaErr> {
    match wu32(b, s.len()) {
        Ok(b) => Ok(push_bytes(b, s)),
        Err(e) => Err(e),
    }
}

/// The writer `f` of an item, the argument of `witems` and `wlist`.
pub trait Wr<T> {
    fn w(&self, b: Vec<u8>, x: &T) -> Result<Vec<u8>, SchemaErr>;
}

/// `witems` (`SchemaCheck.lean:253`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn witems<T, F: Wr<T>>(f: &F, b: Vec<u8>, xs: &Vec<T>) -> Result<Vec<u8>, SchemaErr> {
    let mut b = b;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        match f.w(b, &xs[i]) {
            Ok(b1) => b = b1,
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(b)
}

/// `wlist` (`SchemaCheck.lean:259`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wlist<T, F: Wr<T>>(b: Vec<u8>, xs: &Vec<T>, f: &F) -> Result<Vec<u8>, SchemaErr> {
    match wu32(b, xs.len()) {
        Ok(b) => witems(f, b, xs),
        Err(e) => Err(e),
    }
}

/// `wstr` as the writer of a list.
pub struct WStr;

impl Wr<Vec<u8>> for WStr {
    fn w(&self, b: Vec<u8>, x: &Vec<u8>) -> Result<Vec<u8>, SchemaErr> {
        wstr(b, x)
    }
}

/// `wu32` as the writer of a list.
pub struct WU32;

impl Wr<usize> for WU32 {
    fn w(&self, b: Vec<u8>, x: &usize) -> Result<Vec<u8>, SchemaErr> {
        wu32(b, *x)
    }
}

/// `weids` (`SchemaCheck.lean:264`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn weids(b: Vec<u8>, e: &Eids) -> Result<Vec<u8>, SchemaErr> {
    match e {
        Eids::Any => Ok(push_u8(b, 0)),
        Eids::OneOf(es) => wlist(push_u8(b, 1), es, &WStr),
    }
}

/// `wfield` (`SchemaCheck.lean:268`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wfield(b: Vec<u8>, f: &(Vec<u8>, bool, usize)) -> Result<Vec<u8>, SchemaErr> {
    match wstr(b, &f.0) {
        Ok(b) => wu32(push_u8(b, if f.1 { 1 } else { 0 }), f.2),
        Err(e) => Err(e),
    }
}

/// `wfield` as the writer of a list.
pub struct WField;

impl Wr<(Vec<u8>, bool, usize)> for WField {
    fn w(&self, b: Vec<u8>, x: &(Vec<u8>, bool, usize)) -> Result<Vec<u8>, SchemaErr> {
        wfield(b, x)
    }
}

/// `wnode` (`SchemaCheck.lean:272`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wnode(b: Vec<u8>, n: &Node) -> Result<Vec<u8>, SchemaErr> {
    match n {
        Node::BoolAny => Ok(push_u8(b, 0)),
        Node::BoolTrue => Ok(push_u8(b, 1)),
        Node::BoolFalse => Ok(push_u8(b, 2)),
        Node::Long => Ok(push_u8(b, 3)),
        Node::String => Ok(push_u8(b, 4)),
        Node::Entity(t, e) => match wstr(push_u8(b, 5), &enc_name(t)) {
            Ok(b) => weids(b, e),
            Err(r) => Err(r),
        },
        Node::Set(i) => wu32(push_u8(b, 6), *i),
        Node::Record(fs) => wlist(push_u8(b, 7), fs, &WField),
        Node::Decimal => Ok(push_u8(b, 8)),
        Node::Datetime => Ok(push_u8(b, 9)),
        Node::Duration => Ok(push_u8(b, 10)),
        Node::Ipaddr => Ok(push_u8(b, 11)),
    }
}

/// `wnode` as the writer of a list.
pub struct WNode;

impl Wr<Node> for WNode {
    fn w(&self, b: Vec<u8>, x: &Node) -> Result<Vec<u8>, SchemaErr> {
        wnode(b, x)
    }
}

/// The last step of `wentry` (`SchemaCheck.lean:291-293`): the tags.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wtags(b: Vec<u8>, t: &Option<usize>) -> Result<Vec<u8>, SchemaErr> {
    match t {
        Some(t) => wu32(push_u8(b, 1), *t),
        None => Ok(push_u8(b, 0)),
    }
}

/// `wentry` (`SchemaCheck.lean:286`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wentry(b: Vec<u8>, e: &EntityEntry) -> Result<Vec<u8>, SchemaErr> {
    match wstr(b, &enc_name(&e.ety)) {
        Ok(b) => match weids(b, &e.eids) {
            Ok(b) => match wu32(b, e.attrs) {
                Ok(b) => match wlist(b, &e.ancestors, &WU32) {
                    Ok(b) => wtags(b, &e.tags),
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `wentry` as the writer of a list.
pub struct WEntry;

impl Wr<EntityEntry> for WEntry {
    fn w(&self, b: Vec<u8>, x: &EntityEntry) -> Result<Vec<u8>, SchemaErr> {
        wentry(b, x)
    }
}

/// `wuid` (`SchemaCheck.lean:295`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn wuid(b: Vec<u8>, u: &Uid) -> Result<Vec<u8>, SchemaErr> {
    match wstr(b, &enc_name(&u.ty)) {
        Ok(b) => wstr(b, &u.eid),
        Err(r) => Err(r),
    }
}

/// `wuid` as the writer of a list.
pub struct WUid;

impl Wr<Uid> for WUid {
    fn w(&self, b: Vec<u8>, x: &Uid) -> Result<Vec<u8>, SchemaErr> {
        wuid(b, x)
    }
}

/// `waction` (`SchemaCheck.lean:299`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn waction(b: Vec<u8>, a: &ActionEntry) -> Result<Vec<u8>, SchemaErr> {
    match wuid(b, &a.uid) {
        Ok(b) => match wlist(b, &a.ancestors, &WUid) {
            Ok(b) => match wlist(b, &a.principals, &WU32) {
                Ok(b) => match wlist(b, &a.resources, &WU32) {
                    Ok(b) => wu32(b, a.context),
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `waction` as the writer of a list.
pub struct WAction;

impl Wr<ActionEntry> for WAction {
    fn w(&self, b: Vec<u8>, x: &ActionEntry) -> Result<Vec<u8>, SchemaErr> {
        waction(b, x)
    }
}

/// `encodeTables` (`SchemaCheck.lean:331`); `cs.nodes.toList` is `cs.nodes`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_tables(b: Vec<u8>, cs: &CompiledSchema) -> Result<Vec<u8>, SchemaErr> {
    match wlist(b, &cs.nodes, &WNode) {
        Ok(b) => match wlist(b, &cs.ets, &WEntry) {
            Ok(b) => match wlist(b, &cs.acts, &WAction) {
                Ok(b) => wlist(b, &action_order(&cs.acts), &WU32),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `encodeSchema` (`SchemaCheck.lean:414`). The result is checked by [`check_schema_size`].
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn encode_schema(id: &Vec<u8>, cs: &CompiledSchema) -> Result<Vec<u8>, SchemaErr> {
    if id.len() == ID_SIZE {
        match wu32(cesc_magic(), VERSION) {
            Ok(b) => match encode_tables(push_bytes(b, id), cs) {
                Ok(b) => check_schema_size(b),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        }
    } else {
        Err(SchemaErr::IdSize(id.len()))
    }
}

/// `compileSchemaEncoded` (`SchemaCheck.lean:349`). With `tables_of`, the two kernel stages
/// around the hash of `cedarc --schema` (`Cli/Cedarc.lean`): the glue hashes the bytes
/// of `tables_of s` and passes the hash as `id`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_schema_encoded(id: &Vec<u8>, s: &Schema) -> Result<Vec<u8>, SchemaErr> {
    match compile_schema(s) {
        Ok(cs) => encode_schema(id, &cs),
        Err(r) => Err(r),
    }
}

/// `tablesOf` (`SchemaCheck.lean:357`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn tables_of(s: &Schema) -> Result<Vec<u8>, SchemaErr> {
    match compile_tables(s) {
        Ok(cs) => encode_tables(Vec::new(), &cs),
        Err(r) => Err(r),
    }
}
