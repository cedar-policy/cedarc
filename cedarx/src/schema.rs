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

//! The compiled schema: a schema compiled by `cedarc --schema` to tables
//! (`spec/CedarcSpec/Exec/SchemaCheck.lean`, `compileSchema`), decoded and run
//! by the kernel (`cedarx_kernel::schema`, proved in
//! `cedarx/verif/KernelProofs/SchemaCheck.lean`).
//!
//! ```text
//! CompiledSchema::from_bytes(cesc)                 once per schema
//! compiled_schema.check_request(&request)          Cedar's `validateRequest`
//! compiled_schema.check_entities(entities)         Cedar's `entitiesMatchEnvironment`
//! ```
//!
//! The `Store` loaders add the action entities the store lacks and run the store check once.
//! With the `internals` feature, `add_actions`, `check_store` and `check_packed` expose the
//! steps on the unchecked types.
//!
//! The checks run on the packed values, where every value has its tag: a
//! `decimal` is not a `Long`. [`crate::PolicySet`] runs them before it
//! authorizes. `check_request` and `check_entities` pack their argument first.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use cedarx_kernel::schema::{
    KSchema, SchemaError as KError, check_any, check_entity, decode_schema, key_is,
};
use cedarx_kernel::{SortedIndex, Vars, off, seg, uid_key};

use crate::arena::PackError;
use crate::load::EntityLoadError;
use crate::program::load_error;
use crate::request::PackedRequest;
use crate::store::{UncheckedStore, index_uid};
use crate::value::{Entity, EntityUid, Request};
use crate::vm::vars;
use crate::wire::LoadError;

/// A compiled schema, decoded from a `.cesc` file written by `cedarc --schema`. It is used to
/// load the policy sets compiled for the same schema ([`crate::PolicySet`]) and to check stores
/// and requests against the schema. A `CompiledSchema` is immutable and can be shared between
/// threads.
#[derive(Debug)]
pub struct CompiledSchema {
    ks: KSchema,
    /// Distinct for each decoded compiled schema: a
    /// [`crate::Store`] records the compiled schema that checked it.
    pub(crate) id: u64,
}

/// The reasons why a request or entities do not conform to the schema.
///
/// The kernel checks the request or the entities as a whole. When they are rejected, the checks
/// are run again on each part (the action, the principal, the resource, the context, each entity)
/// to report the first part that fails. This second pass is tested, not proved; the rejection
/// itself is the kernel's.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SchemaError {
    /// The action of the request is not an action of the schema.
    UnknownAction(EntityUid),
    /// The principal of the request is not of a type the action applies to.
    Principal {
        action: EntityUid,
        principal: EntityUid,
    },
    /// The resource of the request is not of a type the action applies to.
    Resource {
        action: EntityUid,
        resource: EntityUid,
    },
    /// The context of the request does not have the context type of the action.
    Context { action: EntityUid },
    /// This entity does not conform to its entity type or action: its type is not in the
    /// schema, or its id, attributes, tags or ancestors do not match.
    Entity(EntityUid),
    /// The store does not have this action of the schema.
    MissingAction(EntityUid),
    /// The request or the entities could not be packed.
    Pack(PackError),
    /// The JSON or protobuf entities could not be read.
    Load(EntityLoadError),
    /// A cedar-policy value could not be converted (`Store::from_cedar`, feature `cedar`).
    Convert(String),
    /// The store was checked by another compiled schema.
    OtherCompiledSchema,
}

impl fmt::Display for SchemaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SchemaError::UnknownAction(a) => write!(f, "{a} is not an action of the schema"),
            SchemaError::Principal { action, principal } => {
                write!(
                    f,
                    "the action {action} does not apply to the principal {principal}"
                )
            }
            SchemaError::Resource { action, resource } => {
                write!(
                    f,
                    "the action {action} does not apply to the resource {resource}"
                )
            }
            SchemaError::Context { action } => {
                write!(
                    f,
                    "the context does not have the context type of the action {action}"
                )
            }
            SchemaError::Entity(u) => write!(f, "the entity {u} does not conform to the schema"),
            SchemaError::MissingAction(a) => write!(f, "the store does not have the action {a}"),
            SchemaError::Pack(e) => write!(f, "{e}"),
            SchemaError::Load(e) => write!(f, "{e}"),
            SchemaError::Convert(m) => f.write_str(m),
            SchemaError::OtherCompiledSchema => {
                write!(f, "the store was checked by another schema")
            }
        }
    }
}

impl std::error::Error for SchemaError {}

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

fn schema_error(e: KError) -> LoadError {
    let (offset, msg) = match e {
        KError::Decode(e) => return load_error(e),
        KError::Magic => (0, "not a compiled schema".to_string()),
        KError::Version(v) => (
            4,
            format!(
                "compiled schema version {v}, expected {} to {}",
                cedarx_kernel::schema::SCHEMA_MIN_VERSION,
                cedarx_kernel::schema::SCHEMA_VERSION
            ),
        ),
        KError::Node(o, c) => (o, format!("bad node code {c}")),
        KError::Flag(o, c) => (o, format!("bad flag {c}")),
        KError::Trailing(o) => (o, "trailing bytes".to_string()),
    };
    LoadError::decode(offset, msg)
}

impl CompiledSchema {
    /// Decodes the compiled schema `b`. `b` is assumed to be written by `cedarc --schema`: the
    /// tables are not checked against a schema (`GUARANTEES.md`, C2).
    pub fn from_bytes(b: &[u8]) -> Result<CompiledSchema, LoadError> {
        let ks = decode_schema(b.to_vec()).map_err(schema_error)?;
        Ok(CompiledSchema {
            ks,
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
        })
    }

    /// Moves the compiled schema behind an `Arc`, so that it is loaded once and shared between
    /// policy sets and threads ([`crate::PolicySet::from_bytes`]). The tables are not copied.
    pub fn into_shared(self) -> Arc<CompiledSchema> {
        Arc::new(self)
    }

    pub(crate) fn check_packed_impl(&self, req: &PackedRequest) -> Result<(), SchemaError> {
        let e = Vec::new();
        let v = vars(req);
        if cedarx_kernel::check_request(&self.ks, &e, &req.arena.data, &e, &e, &v) {
            Ok(())
        } else {
            Err(self.request_error(&req.arena.data, &v))
        }
    }

    /// Why `check_request` rejected the request `v` of the request segment `rq`: the kernel
    /// checks of its parts, in the order `check_request` runs them.
    fn request_error(&self, rq: &Vec<u8>, v: &Vars) -> SchemaError {
        let (ks, bf, e) = (&self.ks, &self.ks.bytes, &Vec::new());
        let uid = |a: u32| {
            let s = seg(e, rq, e, e, a);
            let (o, n) = uid_key(s, off(a));
            index_uid(&s[o..o + n])
        };
        let action = uid(v.action);
        let sa = seg(e, rq, e, e, v.action);
        let (ko, kl) = uid_key(sa, off(v.action));
        let Some(act) = ks.acts.iter().find(|a| key_is(sa, ko, kl, bf, a.key)) else {
            return SchemaError::UnknownAction(action);
        };
        if !check_any(e, rq, e, e, bf, &ks.nodes, v.principal, &act.principals) {
            SchemaError::Principal {
                action,
                principal: uid(v.principal),
            }
        } else if !check_any(e, rq, e, e, bf, &ks.nodes, v.resource, &act.resources) {
            SchemaError::Resource {
                action,
                resource: uid(v.resource),
            }
        } else {
            SchemaError::Context { action }
        }
    }

    /// The first of the entries `0..n` of `ix` with entity data that `check_entity` rejects, as
    /// a `SchemaError::Entity`.
    fn entity_error(
        &self,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        ix: &SortedIndex,
        n: usize,
    ) -> Option<SchemaError> {
        let e = Vec::new();
        (0..n)
            .find(|&i| ix.has_data[i] && !check_entity(&self.ks, st, rq, &e, &e, ix, i))
            .map(|i| {
                let (o, n) = ix.key(i);
                SchemaError::Entity(index_uid(&ix.keys[o..o + n]))
            })
    }

    pub(crate) fn add_actions_impl(
        &self,
        store: UncheckedStore,
    ) -> Result<UncheckedStore, SchemaError> {
        let bf = &self.ks.bytes;
        let ix = store.index();
        let mut added: Vec<(&[u8], Vec<&[u8]>)> = Vec::new();
        for a in &self.ks.acts {
            let (o, n) = (a.key.o, a.key.n);
            if ix.find(bf, o, n).is_some_and(|j| ix.has_data[j as usize]) {
                continue;
            }
            let key = &bf[o..o + n];
            if !added.iter().any(|(k, _)| *k == key) {
                let ps = a.ancestors.iter().map(|s| &bf[s.o..s.o + s.n]).collect();
                added.push((key, ps));
            }
        }
        if added.is_empty() {
            return Ok(store);
        }
        store.add_entities(&added).map_err(SchemaError::Pack)
    }

    pub(crate) fn check_store_impl(&self, store: &UncheckedStore) -> Result<(), SchemaError> {
        let (st, ix) = (&store.arena.data, store.index());
        if cedarx_kernel::check_entities(&self.ks, st, ix) {
            return Ok(());
        }
        if let Some(err) = self.entity_error(st, &Vec::new(), ix, ix.has_data.len()) {
            return Err(err);
        }
        let bf = &self.ks.bytes;
        let missing = self.ks.acts.iter().find(|a| {
            !ix.find(bf, a.key.o, a.key.n)
                .is_some_and(|j| ix.has_data[j as usize])
        });
        let key = missing.map_or(&[][..], |a| &bf[a.key.o..a.key.o + a.key.n]);
        Err(SchemaError::MissingAction(index_uid(key)))
    }

    #[cfg(feature = "overlay")]
    /// The schema check of the entities an overlay adds to a store that `check_store`
    /// accepted: `ov`'s attribute and tag records are in the request segment `rq`. The store's
    /// entities are not visited.
    pub(crate) fn check_overlay(
        &self,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        ov: &cedarx_kernel::overlay::Overlay,
    ) -> Result<(), SchemaError> {
        if cedarx_kernel::check_overlay(&self.ks, st, rq, ov) {
            return Ok(());
        }
        let err = self.entity_error(st, rq, &ov.ix, ov.k as usize);
        Err(err.unwrap_or(SchemaError::Entity(index_uid(&[]))))
    }

    /// Checks that `req` conforms to the schema: its principal, action and resource types are
    /// allowed together by the schema, and its context has the context type of the action.
    pub fn check_request(&self, req: &Request) -> Result<(), SchemaError> {
        let p = PackedRequest::new(req).map_err(SchemaError::Pack)?;
        self.check_packed_impl(&p)
    }

    /// Checks that the entities `es` conform to the schema: each entity conforms to its entity type
    /// or action, with its ancestors, and every action of the schema is among the entities. The
    /// missing actions are not added, so they give [`SchemaError::MissingAction`]; the checked
    /// [`crate::Store`] loaders add them first.
    pub fn check_entities<'a>(
        &self,
        es: impl IntoIterator<Item = &'a Entity>,
    ) -> Result<(), SchemaError> {
        let store = UncheckedStore::new(es.into_iter().cloned()).map_err(SchemaError::Pack)?;
        self.check_store_impl(&store)
    }

    /// Returns the id of the schema: the SHA-256 hash of the tables of the compiled schema. `cedarc`
    /// writes the same id in the artifacts it compiles for the schema
    /// ([`crate::Metadata::schema_id`]).
    pub fn schema_id(&self) -> [u8; cedarx_kernel::schema::SCHEMA_ID_LEN] {
        let at = cedarx_kernel::schema::SCHEMA_ID_AT;
        let mut id = [0; cedarx_kernel::schema::SCHEMA_ID_LEN];
        // `decode_schema` accepted the bytes, so they hold the id.
        id.copy_from_slice(&self.ks.bytes[at..at + cedarx_kernel::schema::SCHEMA_ID_LEN]);
        id
    }
}

#[cfg(feature = "internals")]
#[doc(hidden)]
impl CompiledSchema {
    /// Cedar's `validateRequest` on a packed request: it is in an environment
    /// of the schema.
    pub fn check_packed(&self, req: &PackedRequest) -> Result<(), SchemaError> {
        self.check_packed_impl(req)
    }

    /// The store with the schema's action entities that it lacks: each action
    /// of the schema that is not an entity of the store is added, with no
    /// attributes or tags and the ancestors the schema gives it as parents.
    /// The action entities of the store are kept, their ancestors closed again
    /// over the added actions, and `check_store` checks them as any
    /// entity. This accepts more stores than cedar-policy (`docs/DESIGN.md`
    /// §4.1). If the store has every action, it is returned as it is, after
    /// one index lookup per action; otherwise the kernel's `build_index`
    /// builds the index again.
    pub fn add_actions(&self, store: UncheckedStore) -> Result<UncheckedStore, SchemaError> {
        self.add_actions_impl(store)
    }

    /// Cedar's `entitiesMatchEnvironment` on a store: every entity conforms to
    /// its entity type or action, with its ancestors (the closure of the
    /// parents), and every action of the schema is an entity. It does not add
    /// the actions the store lacks: the checked [`crate::Store`] loaders
    /// run `add_actions` first.
    pub fn check_store(&self, store: &UncheckedStore) -> Result<(), SchemaError> {
        self.check_store_impl(store)
    }
}
