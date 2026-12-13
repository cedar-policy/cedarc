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

//! The partial store and request (docs/symbolic-vm-design.md §2.1), the
//! counterpart of `spec/CedarzSpec/Exec/Input.lean`, and the reads of a
//! concrete UID (`PStore.existsT` …). Each read returns a term: a literal
//! when the store answers it, else the operator applied to the UID.
//!
//! Entities are found by the key bytes of their UID (`mem::uid_key`),
//! through the same [`Index`] as the terms: the hash of the key, then a
//! comparison of the bytes.
//!
//! The store may carry the tables of a compiled schema
//! (`cedarx_kernel::schema`). Where a table is open they answer what holds of
//! every entity of a type ([`attr_by`], [`tag_by`], [`anc_by`]).

use std::vec::Vec;

use cedarx_kernel::decode::push_bytes;
use cedarx_kernel::mem::push_u32;
use cedarx_kernel::schema::{KSchema, SField, SNode, find_entry, key_is, key_starts};
use cedarx_kernel::{Cell, TAG_STR, TAG_UID, off, seg, str_view, uid_key};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::index::Index;
use crate::term::{
    FALSE, Mem, Node, SOp, TRUE, Terms, as_lit, intern, one, two, vbytes_eq, vec_hash,
};

/// `exists?` of an entity: absent, present, unknown.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const EX_NO: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const EX_YES: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const EX_UNKNOWN: u8 = 2;

/// One entity of the partial store (`PEntity`). The listed entries hold if
/// the entity exists; with a table's open flag, the entity may have others.
#[derive(Clone)]
pub struct PEntity {
    /// The key bytes of the UID.
    pub key: Vec<u8>,
    /// [`EX_NO`], [`EX_YES`] or [`EX_UNKNOWN`].
    pub exists: u8,
    pub attrs: Vec<(Vec<u8>, u32)>,
    pub attrs_open: bool,
    pub tags: Vec<(Vec<u8>, u32)>,
    pub tags_open: bool,
    /// The key bytes of the ancestors' UIDs.
    pub ancestors: Vec<Vec<u8>>,
    pub anc_open: bool,
}

/// The partial store (`PStore`). Without `is_open`, an entity it does not
/// list does not exist; with it, every fact about that entity is unknown, but
/// what `schema` says of its type.
#[derive(Clone)]
pub struct PStore<I> {
    pub ents: Vec<PEntity>,
    pub idx: I,
    pub is_open: bool,
    pub schema: Option<KSchema>,
}

/// The partial request: each variable is a term.
#[derive(Clone, Copy)]
pub struct PRequest {
    pub principal: u32,
    pub action: u32,
    pub resource: u32,
    pub context: u32,
}

/// The hash of a UID's key bytes in the store's index.
pub fn key_hash(k: &Vec<u8>) -> u64 {
    vec_hash(200, k)
}

// What a compiled schema says of an entity type.
//
// Each takes the key bytes of a UID of the type (`tyEntry` finds the entry
// whose type prefix starts the key) and answers for every entity of the type
// in a store that passes the checks of the compiled schema: `Some(b)`, or no
// answer.

/// The first field named `a` of a record node; the keys are spans of `bf`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(j) ==> j < fs.len()))]
fn find_sfield(fs: &Vec<SField>, bf: &Vec<u8>, a: &Vec<u8>) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fs.len() - i))]
    while i < fs.len() {
        if key_is(a, 0, a.len(), bf, fs[i].key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `u has a` for an entity `u` of the type of the key `k` that exists: `true`
/// if `a` is required, `false` if the type does not declare it (`attrBy`).
pub fn attr_by(ks: &KSchema, k: &Vec<u8>, a: &Vec<u8>) -> Option<bool> {
    match find_entry(&ks.ets, &ks.bytes, k, 0, k.len()) {
        Some(x) => {
            let i = ks.ets[x].attrs as usize;
            if i < ks.nodes.len() {
                match &ks.nodes[i] {
                    SNode::Record(fs) => match find_sfield(fs, &ks.bytes, a) {
                        Some(j) => {
                            if fs[j].req {
                                Some(true)
                            } else {
                                None
                            }
                        }
                        None => Some(false),
                    },
                    _ => None,
                }
            } else {
                None
            }
        }
        None => None,
    }
}

/// `u.hasTag(k)`: `false` if the type has no tags (`tagBy`).
pub fn tag_by(ks: &KSchema, k: &Vec<u8>) -> Option<bool> {
    match find_entry(&ks.ets, &ks.bytes, k, 0, k.len()) {
        Some(x) => match ks.ets[x].tags {
            Some(_) => None,
            None => Some(false),
        },
        None => None,
    }
}

/// Is some node of `is` an entity node whose type starts the key `kv`.
fn anc_allowed(bf: &Vec<u8>, nodes: &Vec<SNode>, is: &Vec<u32>, kv: &Vec<u8>) -> bool {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases is.len() - j))]
    while j < is.len() {
        let i = is[j] as usize;
        if i < nodes.len() {
            match &nodes[i] {
                SNode::Entity(tyk, _) => {
                    if key_starts(kv, 0, kv.len(), bf, *tyk) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        j += 1;
    }
    false
}

/// Is the UID of key `kv` among the ancestors of an entity of the type of
/// `k`: `false` if its type is not an allowed ancestor type (`ancBy`).
pub fn anc_by(ks: &KSchema, k: &Vec<u8>, kv: &Vec<u8>) -> Option<bool> {
    match find_entry(&ks.ets, &ks.bytes, k, 0, k.len()) {
        Some(x) => {
            if anc_allowed(&ks.bytes, &ks.nodes, &ks.ets[x].ancestors, kv) {
                None
            } else {
                Some(false)
            }
        }
        None => None,
    }
}

/// The key `[u32 tlen][ty][u32 0]` of the UID of type `ty` with the empty
/// eid, which the schema's entry of `ty` starts; `None` for a type of 2^32
/// bytes or more, which has no entry.
pub fn ty_key(ty: &Vec<u8>) -> Option<Vec<u8>> {
    if ty.len() <= u32::MAX as usize {
        let mut v: Vec<u8> = Vec::new();
        push_u32(&mut v, ty.len() as u32);
        push_bytes(&mut v, ty, 0, ty.len());
        push_u32(&mut v, 0);
        Some(v)
    } else {
        None
    }
}

/// The bytes `s[o..o+n]` (out of range: none).
pub fn copy_bytes(s: &Vec<u8>, o: usize, n: usize) -> Vec<u8> {
    let mut v = Vec::new();
    push_bytes(&mut v, s, o, n);
    v
}

/// What the store's schema says of entry `name` of table `tb` of every
/// entity of type `ty` (`by_schema` on the key [`ty_key`]).
pub fn ty_by<I>(st: &PStore<I>, ty: &Vec<u8>, tb: Table, name: &Vec<u8>) -> Option<bool> {
    match ty_key(ty) {
        Some(k) => by_schema(st, &k, tb, name),
        None => None,
    }
}

/// The first entity among `cands` with key `k`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(j) ==> j < ents.len()))]
fn find_key(ents: &Vec<PEntity>, cands: &Vec<u32>, k: &Vec<u8>) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases cands.len() - i))]
    while i < cands.len() {
        let j = cands[i] as usize;
        if j < ents.len() && vbytes_eq(&ents[j].key, k) {
            return Some(j);
        }
        i += 1;
    }
    None
}

/// The entity with key `k` (`ents.find?`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(j) ==> j < st.ents.len()))]
pub fn find<I: Index>(st: &PStore<I>, k: &Vec<u8>) -> Option<usize> {
    match st.idx.find(key_hash(k)) {
        Some(c) => find_key(&st.ents, c, k),
        None => None,
    }
}

/// Add an entity (the input's construction, not the run). An entity with
/// the key of one already there is found after it, so never.
pub fn add_entity<I: Index>(st: &mut PStore<I>, e: PEntity) {
    if st.ents.len() < u32::MAX as usize {
        let h = key_hash(&e.key);
        let id = st.ents.len() as u32;
        st.ents.push(e);
        st.idx.add(h, id);
    }
}

/// The value of the first field named `a`.
pub fn find_field(fs: &Vec<(Vec<u8>, u32)>, a: &Vec<u8>) -> Option<u32> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fs.len() - i))]
    while i < fs.len() {
        if vbytes_eq(&fs[i].0, a) {
            return Some(fs[i].1);
        }
        i += 1;
    }
    None
}

pub fn has_field(fs: &Vec<(Vec<u8>, u32)>, a: &Vec<u8>) -> bool {
    match find_field(fs, a) {
        Some(_) => true,
        None => false,
    }
}

pub fn has_key(ks: &Vec<Vec<u8>>, k: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ks.len() - i))]
    while i < ks.len() {
        if vbytes_eq(&ks[i], k) {
            return true;
        }
        i += 1;
    }
    false
}

/// The key bytes of the UID cell `c`.
pub fn uid_cell_key(m: Mem, wk: &Vec<u8>, c: Cell) -> Vec<u8> {
    let a = c.pay as u32;
    let s = seg(m.st, m.rq, m.li, wk, a);
    let (o, n) = uid_key(s, off(a));
    copy_bytes(s, o, n)
}

/// The key bytes of the UID literal `x`, if it is one (`entityOf?`).
pub fn entity_of<I>(m: Mem, wk: &Vec<u8>, t: &Terms<I>, x: u32) -> Option<Vec<u8>> {
    match as_lit(t, x) {
        Some(c) => {
            if c.tag == TAG_UID {
                Some(uid_cell_key(m, wk, c))
            } else {
                None
            }
        }
        None => None,
    }
}

/// The bytes of the string literal `x`, if it is one (`strOf?`).
pub fn str_of<I>(m: Mem, wk: &Vec<u8>, t: &Terms<I>, x: u32) -> Option<Vec<u8>> {
    match as_lit(t, x) {
        Some(c) => {
            if c.tag == TAG_STR {
                let a = c.pay as u32;
                let s = seg(m.st, m.rq, m.li, wk, a);
                let (o, n) = str_view(s, off(a));
                Some(copy_bytes(s, o, n))
            } else {
                None
            }
        }
        None => None,
    }
}

fn app1<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, o: SOp, a: u32) -> u32 {
    intern(m, wk, t, Node::App(o, one(a)))
}

fn app2<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, o: SOp, a: u32, b: u32) -> u32 {
    intern(m, wk, t, Node::App(o, two(a, b)))
}

/// Does the entity with key `k` exist (`existsT`). `ut` is the UID's term.
pub fn exists_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
) -> u32 {
    match find(st, k) {
        Some(i) => {
            let ex = st.ents[i].exists;
            if ex == EX_NO {
                FALSE
            } else if ex == EX_YES {
                TRUE
            } else {
                app1(m, wk, t, SOp::Exists, ut)
            }
        }
        None => {
            if st.is_open {
                app1(m, wk, t, SOp::Exists, ut)
            } else {
                FALSE
            }
        }
    }
}

/// The table an entry read looks at: attributes, tags, ancestors.
#[derive(Clone, Copy)]
pub enum Table {
    Attrs,
    Tags,
    Anc,
}

/// Does the entity list the entry `name` in `tb`.
fn listed(e: &PEntity, tb: Table, name: &Vec<u8>) -> bool {
    match tb {
        Table::Attrs => has_field(&e.attrs, name),
        Table::Tags => has_field(&e.tags, name),
        Table::Anc => has_key(&e.ancestors, name),
    }
}

fn tbl_open(e: &PEntity, tb: Table) -> bool {
    match tb {
        Table::Attrs => e.attrs_open,
        Table::Tags => e.tags_open,
        Table::Anc => e.anc_open,
    }
}

/// What the store says of entry `name` of table `tb` of the entity `k`:
/// `(found, exists, listed, open)`.
fn entry_facts<I: Index>(
    st: &PStore<I>,
    k: &Vec<u8>,
    tb: Table,
    name: &Vec<u8>,
) -> (bool, u8, bool, bool) {
    match find(st, k) {
        Some(i) => {
            let e = &st.ents[i];
            (true, e.exists, listed(e, tb, name), tbl_open(e, tb))
        }
        None => (false, EX_NO, false, false),
    }
}

/// What the store's schema says of entry `name` of table `tb` of the entity
/// `k` (the `byTy` of `entryT`).
pub fn by_schema<I>(st: &PStore<I>, k: &Vec<u8>, tb: Table, name: &Vec<u8>) -> Option<bool> {
    match &st.schema {
        Some(ks) => match tb {
            Table::Attrs => attr_by(ks, k, name),
            Table::Tags => tag_by(ks, k),
            Table::Anc => anc_by(ks, k, name),
        },
        None => None,
    }
}

/// An entry the store does not list, in an open table: what the schema says,
/// else the read `app` (`openT`).
fn open_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    tb: Table,
    name: &Vec<u8>,
    app: Node,
) -> u32 {
    match by_schema(st, k, tb, name) {
        Some(b) => {
            if b {
                exists_t(m, wk, t, st, k, ut)
            } else {
                FALSE
            }
        }
        None => intern(m, wk, t, app),
    }
}

/// A listed entry holds if the entity exists; an unlisted one is absent in a
/// closed table, and in an open one what the schema says (`entryT`). `app` is
/// the read of the entry.
fn entry_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    tb: Table,
    name: &Vec<u8>,
    app: Node,
) -> u32 {
    let (found, ex, l, o) = entry_facts(st, k, tb, name);
    if found {
        if ex == EX_NO {
            FALSE
        } else if l {
            exists_t(m, wk, t, st, k, ut)
        } else if o {
            open_t(m, wk, t, st, k, ut, tb, name, app)
        } else {
            FALSE
        }
    } else {
        if st.is_open {
            open_t(m, wk, t, st, k, ut, tb, name, app)
        } else {
            FALSE
        }
    }
}

/// `u has a` (`hasAttrT`).
pub fn has_attr_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    a: &Vec<u8>,
) -> u32 {
    entry_t(
        m,
        wk,
        t,
        st,
        k,
        ut,
        Table::Attrs,
        a,
        Node::App(SOp::HasAttr(a.clone()), one(ut)),
    )
}

/// The value of the listed field `name` of table `tb` of entity `k`.
fn entry_val<I: Index>(st: &PStore<I>, k: &Vec<u8>, tb: Table, name: &Vec<u8>) -> Option<u32> {
    match find(st, k) {
        Some(i) => match tb {
            Table::Attrs => find_field(&st.ents[i].attrs, name),
            Table::Tags => find_field(&st.ents[i].tags, name),
            Table::Anc => None,
        },
        None => None,
    }
}

/// The value of `u.a`, read where `u` exists and has `a` (`attrT`).
pub fn attr_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    a: &Vec<u8>,
) -> u32 {
    match entry_val(st, k, Table::Attrs, a) {
        Some(v) => v,
        None => app1(m, wk, t, SOp::GetAttr(a.clone()), ut),
    }
}

/// `u.hasTag(s)` (`hasTagT`); `kt` is the term of the tag's string.
pub fn has_tag_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    s: &Vec<u8>,
    kt: u32,
) -> u32 {
    entry_t(
        m,
        wk,
        t,
        st,
        k,
        ut,
        Table::Tags,
        s,
        Node::App(SOp::HasTag, two(ut, kt)),
    )
}

/// `u.getTag(s)`, read where it exists (`tagT`).
pub fn tag_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    s: &Vec<u8>,
    kt: u32,
) -> u32 {
    match entry_val(st, k, Table::Tags, s) {
        Some(v) => v,
        None => app2(m, wk, t, SOp::GetTag, ut, kt),
    }
}

/// `u in v` (`inT`), for the UIDs with keys `k`, `kv` and terms `ut`, `vt`.
pub fn in_t<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    st: &PStore<I>,
    k: &Vec<u8>,
    ut: u32,
    kv: &Vec<u8>,
    vt: u32,
) -> u32 {
    if vbytes_eq(k, kv) {
        TRUE
    } else {
        entry_t(
            m,
            wk,
            t,
            st,
            k,
            ut,
            Table::Anc,
            kv,
            Node::App(SOp::In, two(ut, vt)),
        )
    }
}

/// What [`exists_t`] gives, if it is a boolean.
fn exists_k<I: Index>(st: &PStore<I>, k: &Vec<u8>) -> Option<bool> {
    match find(st, k) {
        Some(i) => {
            let ex = st.ents[i].exists;
            if ex == EX_NO {
                Some(false)
            } else if ex == EX_YES {
                Some(true)
            } else {
                None
            }
        }
        None => {
            if st.is_open {
                None
            } else {
                Some(false)
            }
        }
    }
}

/// What [`open_t`] gives for an ancestor, if it is a boolean.
fn open_k<I: Index>(st: &PStore<I>, k: &Vec<u8>, kv: &Vec<u8>) -> Option<bool> {
    match by_schema(st, k, Table::Anc, kv) {
        Some(b) => {
            if b {
                exists_k(st, k)
            } else {
                Some(false)
            }
        }
        None => None,
    }
}

/// What [`in_t`] gives, if it is a boolean (`(st.inT u v).asBool?`),
/// without building the term.
pub fn in_k<I: Index>(st: &PStore<I>, k: &Vec<u8>, kv: &Vec<u8>) -> Option<bool> {
    if vbytes_eq(k, kv) {
        Some(true)
    } else {
        let (found, ex, l, o) = entry_facts(st, k, Table::Anc, kv);
        if found {
            if ex == EX_NO {
                Some(false)
            } else if l {
                if ex == EX_YES { Some(true) } else { None }
            } else if o {
                open_k(st, k, kv)
            } else {
                Some(false)
            }
        } else {
            if st.is_open {
                open_k(st, k, kv)
            } else {
                Some(false)
            }
        }
    }
}
