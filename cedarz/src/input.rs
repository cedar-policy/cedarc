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

//! Building a partial input (docs/symbolic-vm-design.md §2.1) for the kernel:
//! the segment of its concrete values, its terms, the partial store and the
//! request. The types are the kernel's (`cedarz_kernel::input`); this module
//! packs values and adds terms and entities, outside the verified part.

use std::collections::{BTreeMap, HashMap, HashSet};

use cedarx::kind::Kind;
use cedarx::{Entity, EntityTypeName, EntityUid, Request, Value};
use cedarx_kernel::{
    Cell, Entities, LayoutError, PValue, SEG_STORE, SchemaError, decode_schema, pack_record,
    pack_value,
};
use cedarz_kernel::index::{FastIndex, Index, SimpleIndex};
use cedarz_kernel::input::{EX_YES, PEntity, PRequest, PStore, add_entity};
use cedarz_kernel::term::{
    FALSE, Node, SOp, TRUE, Terms, as_lit, intern, lit, new_terms, node_hash,
};

use crate::PolicySet;
use crate::term::{EMPTY, Segs};

/// An index that can be created empty: implemented by the two indexes of the kernel.
pub trait NewIndex: Index + Clone {
    fn empty() -> Self;
}

impl NewIndex for SimpleIndex {
    fn empty() -> Self {
        SimpleIndex::empty()
    }
}

impl NewIndex for FastIndex {
    fn empty() -> Self {
        FastIndex::empty()
    }
}

/// Builds the entity of key `key` that exists, with every table empty and closed.
pub fn entity(key: Vec<u8>) -> PEntity {
    PEntity {
        key,
        exists: EX_YES,
        attrs: Vec::new(),
        attrs_open: false,
        tags: Vec::new(),
        tags_open: false,
        ancestors: Vec::new(),
        anc_open: false,
    }
}

/// A partial input: the segment of its concrete values, its terms, the
/// store and the request.
#[derive(Clone)]
pub struct PInput<I> {
    pub(crate) st: Vec<u8>,
    pub(crate) terms: Terms<I>,
    pub(crate) store: PStore<I>,
    pub(crate) req: PRequest,
    /// The number of holes; the next hole is `hole(holes)`.
    pub(crate) holes: u32,
}

/// Why [`PInput::set_schema`] rejected a compiled schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SchemaSetError {
    /// The bytes are not a compiled schema.
    Decode(SchemaError),
    /// The compiled schema is not the one the compiled policy set was compiled against: the ids in
    /// their headers differ.
    SchemaMismatch,
}

impl std::fmt::Display for SchemaSetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SchemaSetError::Decode(e) => write!(f, "not a compiled schema: {e:?}"),
            SchemaSetError::SchemaMismatch => {
                f.write_str("the compiled schema is not the schema the compiled policy set was compiled against (the schema ids differ)")
            }
        }
    }
}

impl std::error::Error for SchemaSetError {}

/// Returns the key bytes of the UID `u` (`mem::uid_key`): `[u32 tlen][ty][u32 elen][eid]`.
pub fn uid_key_bytes(u: &EntityUid) -> Vec<u8> {
    u.store_key()
}

/// Packs `v` at the end of the segment `st`, and returns its cell.
pub fn pack_cell(st: &mut Vec<u8>, v: &PValue) -> Result<Cell, LayoutError> {
    let a = pack_value(st, SEG_STORE, v, 0)?;
    Ok(Segs::new(st, &EMPTY, &EMPTY).cell_at(a))
}

impl<I> PInput<I> {
    /// Returns the segment of the concrete values packed by this input.
    pub fn segment(&self) -> &Vec<u8> {
        &self.st
    }

    /// Returns the terms created so far.
    pub fn terms(&self) -> &Terms<I> {
        &self.terms
    }

    /// Returns the partial store.
    pub fn store(&self) -> &PStore<I> {
        &self.store
    }

    /// Returns the partial store, to set its open flag or change its entities.
    pub fn store_mut(&mut self) -> &mut PStore<I> {
        &mut self.store
    }

    /// Returns the request, as terms.
    pub fn request(&self) -> PRequest {
        self.req
    }

    /// Returns the request, to replace a component with a term.
    pub fn request_mut(&mut self) -> &mut PRequest {
        &mut self.req
    }

    /// Returns the number of holes created so far.
    pub fn holes(&self) -> u32 {
        self.holes
    }
}

impl<I: NewIndex> Default for PInput<I> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: NewIndex> PInput<I> {
    /// Creates an input with an empty, closed store and a placeholder request.
    pub fn new() -> Self {
        PInput {
            st: Vec::new(),
            terms: new_terms(I::empty()),
            store: PStore {
                ents: Vec::new(),
                idx: I::empty(),
                is_open: false,
                schema: None,
            },
            req: PRequest {
                principal: FALSE,
                action: FALSE,
                resource: FALSE,
                context: FALSE,
            },
            holes: 0,
        }
    }

    pub fn segs(&self) -> Segs<'_> {
        Segs::new(&self.st, &EMPTY, &EMPTY)
    }

    /// Reads the compiled schema `cesc` written by `cedarc --schema` (`.cesc`). Where the store
    /// leaves a table open, the VM then uses what the schema states about each entity type: the
    /// required attributes are there, the undeclared ones are not, a type without tags has none, and
    /// the ancestors have the allowed types. The runs are then sound for the concrete stores that
    /// pass the checks of this compiled schema (`cedarx::CompiledSchema`).
    ///
    /// `set` is the policy set the input will run on. The id in the header of `cesc` must be the
    /// schema id in the header of its compiled policy set, else [`SchemaSetError::SchemaMismatch`]:
    /// the leaves of a run with the tables of another schema would be wrong.
    pub fn set_schema<K: Kind>(
        &mut self,
        set: &PolicySet<K>,
        cesc: &[u8],
    ) -> Result<(), SchemaSetError> {
        let schema = decode_schema(cesc.to_vec()).map_err(SchemaSetError::Decode)?;
        let at = cedarx_kernel::schema::SCHEMA_ID_AT;
        if cesc[at..at + set.schema_id().len()] != set.schema_id()[..] {
            return Err(SchemaSetError::SchemaMismatch);
        }
        self.store.schema = Some(schema);
        Ok(())
    }

    /// Returns the literal term of a cell of the segment of this input.
    pub fn lit(&mut self, c: Cell) -> u32 {
        let m = Segs::new(&self.st, &EMPTY, &EMPTY).mem();
        lit(m, &EMPTY, &mut self.terms, c)
    }

    fn intern(&mut self, n: Node) -> u32 {
        let m = Segs::new(&self.st, &EMPTY, &EMPTY).mem();
        intern(m, &EMPTY, &mut self.terms, n)
    }

    /// Returns the cell of a literal term.
    pub fn cell(&self, t: u32) -> Option<Cell> {
        as_lit(&self.terms, t)
    }

    /// Pack a value; its literal term.
    fn pvalue(&mut self, v: &PValue) -> Result<u32, LayoutError> {
        let c = pack_cell(&mut self.st, v)?;
        Ok(self.lit(c))
    }

    pub fn value(&mut self, v: &Value) -> Result<u32, LayoutError> {
        self.pvalue(&pvalue(v)?)
    }

    pub fn uid(&mut self, u: &EntityUid) -> Result<u32, LayoutError> {
        self.pvalue(&u.to_pvalue())
    }

    pub fn record(&mut self, m: &BTreeMap<String, Value>) -> Result<u32, LayoutError> {
        self.pvalue(&PValue::Record(record_pvalue(m)?))
    }

    fn fresh(&mut self) -> u32 {
        self.holes += 1;
        self.holes - 1
    }

    /// Creates an unknown value, and returns its term.
    pub fn hole(&mut self) -> u32 {
        let n = self.fresh();
        self.intern(Node::Hole(n))
    }

    /// Creates a UID of type `ty` with an unknown eid, and returns its term.
    pub fn uidh(&mut self, ty: &EntityTypeName) -> u32 {
        self.uidh_encoded(ty.encoded().as_bytes().to_vec())
    }

    /// Same as [`PInput::uidh`], with the encoded type name.
    pub fn uidh_encoded(&mut self, ty: Vec<u8>) -> u32 {
        let n = self.fresh();
        self.intern(Node::Uidh(n, ty))
    }

    /// Creates a record with at least the fields `fs` (sorted by key bytes, no duplicates), and
    /// returns its term.
    pub fn orec(&mut self, fs: Vec<(Vec<u8>, u32)>) -> u32 {
        let n = self.fresh();
        self.intern(Node::Orec(n, fs))
    }

    /// Creates a record with exactly the fields `fs`, some of which may be unknown, and returns its
    /// term.
    pub fn rec_of(&mut self, fs: Vec<(Vec<u8>, u32)>) -> u32 {
        self.intern(Node::Record(fs))
    }

    /// `if c then a else b`, as given (no reduction).
    fn ite(&mut self, c: u32, a: u32, b: u32) -> u32 {
        self.intern(Node::Ite(c, a, b))
    }

    /// Creates a record with the fields `known`, where each field of `maybe` may be there or not,
    /// and every other field is absent. The record is an `ite` on one new hole per field of `maybe`
    /// ("the field is there", a boolean), over the 2ⁿ records with exactly the chosen fields. The VM
    /// reads `has` and attributes through such a tree when it is at most
    /// `cedarz_kernel::vm::ITE_DEPTH` deep. Returns the term and the presence holes, in the order of
    /// `maybe`. The keys of `known` and `maybe` must be distinct.
    pub fn maybe_record(
        &mut self,
        known: Vec<(Vec<u8>, u32)>,
        maybe: Vec<(Vec<u8>, u32)>,
    ) -> (u32, Vec<u32>) {
        let bs: Vec<u32> = maybe.iter().map(|_| self.hole()).collect();
        // The condition is `b == true`, which the reducer knows is a boolean,
        // so that the reads through the tree come out as booleans.
        let cs: Vec<u32> = bs
            .iter()
            .map(|&b| self.intern(Node::App(SOp::Eq, vec![b, TRUE])))
            .collect();
        let t = self.maybe_tree(&known, &maybe, &cs, 0, Vec::new());
        (t, bs)
    }

    fn maybe_tree(
        &mut self,
        known: &[(Vec<u8>, u32)],
        maybe: &[(Vec<u8>, u32)],
        bs: &[u32],
        i: usize,
        chosen: Vec<(Vec<u8>, u32)>,
    ) -> u32 {
        if i == maybe.len() {
            let mut fs: Vec<(Vec<u8>, u32)> = known.iter().cloned().chain(chosen).collect();
            fs.sort_by(|a, b| a.0.cmp(&b.0));
            return self.rec_of(fs);
        }
        let mut with = chosen.clone();
        with.push(maybe[i].clone());
        let a = self.maybe_tree(known, maybe, bs, i + 1, with);
        let b = self.maybe_tree(known, maybe, bs, i + 1, chosen);
        self.ite(bs[i], a, b)
    }

    /// Adds the entity `e` to the store.
    pub fn insert(&mut self, e: PEntity) {
        add_entity(&mut self.store, e);
    }

    /// Replaces the entities of the store. The index of the store only grows, so it is rebuilt.
    pub fn set_entities(&mut self, es: Vec<PEntity>) {
        self.store.ents = Vec::new();
        self.store.idx = I::empty();
        for e in es {
            add_entity(&mut self.store, e);
        }
    }

    /// Returns the same input over another index: the same nodes with the same ids, and the same
    /// entities; only the indexes are rebuilt.
    pub fn reindex<J: NewIndex>(&self) -> PInput<J> {
        let m = Segs::new(&self.st, &EMPTY, &EMPTY).mem();
        let mut idx = J::empty();
        for (k, n) in self.terms.nodes.iter().enumerate() {
            idx.add(node_hash(m, &EMPTY, n), k as u32);
        }
        let mut p = PInput {
            st: self.st.clone(),
            terms: Terms {
                nodes: self.terms.nodes.clone(),
                idx,
                full: self.terms.full,
            },
            store: PStore {
                ents: Vec::new(),
                idx: J::empty(),
                is_open: self.store.is_open,
                schema: self.store.schema.clone(),
            },
            req: self.req,
            holes: self.holes,
        };
        p.set_entities(self.store.ents.clone());
        p
    }

    /// Converts a concrete input to a partial one, with no hole and no open flag. Also returns the
    /// concrete store over the same segment, for [`crate::eval`]. The ancestors are the transitive
    /// closure of the parents.
    ///
    /// In the Lean spec, the conversion is `PStore.ofEntities` and `PRequest.ofRequest`.
    pub fn concrete(es: &[Entity], req: &Request) -> Result<(PInput<I>, Concrete), LayoutError> {
        let mut p = PInput::new();
        let conc = Concrete::pack(&mut p.st, es)?;
        for (e, (attrs, tags, anc)) in es.iter().zip(&conc.data) {
            let field_terms = |p: &mut PInput<I>, r: u32| {
                let fs = p.segs().rec_fields(r);
                fs.into_iter()
                    .map(|(k, c)| (k, p.lit(c)))
                    .collect::<Vec<_>>()
            };
            let mut pe = entity(uid_key_bytes(&e.uid));
            pe.attrs = field_terms(&mut p, *attrs);
            pe.tags = field_terms(&mut p, *tags);
            pe.ancestors = anc.clone();
            p.insert(pe);
        }
        let principal = p.uid(&req.principal)?;
        let action = p.uid(&req.action)?;
        let resource = p.uid(&req.resource)?;
        let context = p.record(&req.context)?;
        p.req = PRequest {
            principal,
            action,
            resource,
            context,
        };
        Ok((p, conc))
    }
}

/// `Value::to_pvalue`, whose only error is `TooDeep`.
pub(crate) fn pvalue(v: &Value) -> Result<PValue, LayoutError> {
    v.to_pvalue().map_err(|_| LayoutError::TooDeep)
}

fn record_pvalue(m: &BTreeMap<String, Value>) -> Result<Vec<(Vec<u8>, PValue)>, LayoutError> {
    m.iter()
        .map(|(k, v)| Ok((k.as_bytes().to_vec(), pvalue(v)?)))
        .collect()
}

/// The key bytes of the direct parents of each entity.
fn parent_keys(es: &[Entity]) -> HashMap<Vec<u8>, Vec<Vec<u8>>> {
    es.iter()
        .map(|e| {
            (
                uid_key_bytes(&e.uid),
                e.parents.iter().map(uid_key_bytes).collect(),
            )
        })
        .collect()
}

/// The ancestors of `k`: the transitive closure of the parents.
fn closure(parents: &HashMap<Vec<u8>, Vec<Vec<u8>>>, k: &[u8]) -> Vec<Vec<u8>> {
    let mut seen: HashSet<Vec<u8>> = HashSet::new();
    let mut out = Vec::new();
    let mut todo: Vec<Vec<u8>> = parents.get(k).cloned().unwrap_or_default();
    while let Some(a) = todo.pop() {
        if seen.insert(a.clone()) {
            todo.extend(parents.get(&a).cloned().unwrap_or_default());
            out.push(a);
        }
    }
    out.sort();
    out
}

/// A concrete store over the segment of a [`PInput`] created by [`PInput::concrete`]: the
/// kernel's [`Entities`], for evaluating terms.
#[derive(Clone, Debug, Default)]
pub struct Concrete {
    ents: HashMap<Vec<u8>, u32>,
    /// Per entity, in the order of the entities packed: the addresses of its
    /// attribute and tag records, and its ancestors, sorted.
    data: Vec<(u32, u32, Vec<Vec<u8>>)>,
}

impl Concrete {
    /// Packs the entities `es` at the end of the segment `st`, and returns their concrete store. The
    /// ancestors are the transitive closure of the parents.
    pub fn pack(st: &mut Vec<u8>, es: &[Entity]) -> Result<Concrete, LayoutError> {
        let mut conc = Concrete::default();
        let parents = parent_keys(es);
        for e in es {
            let key = uid_key_bytes(&e.uid);
            let anc = closure(&parents, &key);
            conc.add(st, e, key, anc)?;
        }
        Ok(conc)
    }

    /// Returns `true` if the ancestors of the entity with key `k` are exactly `ks`.
    pub fn has_ancestors(&self, k: &[u8], ks: &[Vec<u8>]) -> bool {
        let Some(&id) = self.ents.get(k) else {
            return false;
        };
        let got = &self.data[id as usize].2;
        got.len() == ks.len() && ks.iter().all(|a| got.binary_search(a).is_ok())
    }

    /// Pack the attributes and tags of `e`; `anc` are its ancestors, sorted.
    fn add(
        &mut self,
        st: &mut Vec<u8>,
        e: &Entity,
        key: Vec<u8>,
        anc: Vec<Vec<u8>>,
    ) -> Result<(), LayoutError> {
        let attrs = pack_record(st, SEG_STORE, &record_pvalue(&e.attrs)?, 0)?;
        let tags = pack_record(st, SEG_STORE, &record_pvalue(&e.tags)?, 0)?;
        self.ents.insert(key, self.data.len() as u32);
        self.data.push((attrs, tags, anc));
        Ok(())
    }
}

impl Entities for Concrete {
    fn entity(&self, _: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        self.ents.get(s.get(o..o + n)?).copied()
    }
    fn attrs(&self, id: u32) -> u32 {
        self.data[id as usize].0
    }
    fn tags(&self, id: u32) -> u32 {
        self.data[id as usize].1
    }
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        s.get(o..o + n).is_some_and(|k| {
            self.data[id as usize]
                .2
                .binary_search_by(|a| a.as_slice().cmp(k))
                .is_ok()
        })
    }
    fn large(&self) -> bool {
        false
    }
}
