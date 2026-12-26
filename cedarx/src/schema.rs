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
//! `cedarx/verif/CedarxProofs/SchemaCheck.lean`).
//!
//! ```text
//! CompiledSchema::from_bytes(cesc)                 once per schema
//! compiled_schema.check_request(&request)          Cedar's `validateRequest`
//! compiled_schema.check_entities(entities)         Cedar's `entitiesMatchEnvironment`
//! ```
//!
//! The `Store` loaders run the store check once (`cedarx_kernel::check_store`). It checks the
//! store with the ancestors of its action entities closed over the schema's action hierarchy,
//! then clears the data flag of these entities, and a checked run reads every schema action from
//! the compiled schema's action table (`cedarx_kernel::WithActions`). `check_entities` runs the
//! same check of the entities, `cedarx_kernel::check_entities_closed`. With the `internals`
//! feature, `check_store` and `check_loaded` expose the checks on the unchecked types.
//!
//! The checks run on the packed values, where every value has its tag: a
//! `decimal` is not a `Long`. [`crate::PolicySet`] runs them before it
//! authorizes. `check_request` and `check_entities` pack their argument first.

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use cedarx_kernel::schema::{
    KSchema, SchemaError as KError, check_any, check_entity, check_entity_closed, decode_schema,
};
use cedarx_kernel::{SortedIndex, Vars, off, seg, uid_key};

use crate::arena::LayoutError;
use crate::load::EntityLoadError;
use crate::program::load_error;
use crate::request::LoadedRequest;
use crate::store::{StoreError, UncheckedStore, index_uid};
use crate::value::{Entity, EntityUid, Request};
use crate::vm::vars;
use crate::wire::LoadError;

/// A compiled schema, decoded from a `.cesc` file written by `cedarc --schema`. It is used to
/// load the policy sets compiled for the same schema ([`crate::PolicySet`]) and to check stores
/// and requests against the schema. A `CompiledSchema` is immutable and can be shared between
/// threads.
#[derive(Debug)]
pub struct CompiledSchema {
    /// The decoded tables.
    pub(crate) ks: KSchema,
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
    /// Two entities have the same UID.
    DuplicateEntity(String),
    /// The request or the entities cannot be laid out in the memory of the VM.
    Layout(LayoutError),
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
            SchemaError::DuplicateEntity(u) => write!(f, "duplicate entity {u}"),
            SchemaError::Layout(e) => write!(f, "{e}"),
            SchemaError::Load(e) => write!(f, "{e}"),
            SchemaError::Convert(m) => f.write_str(m),
            SchemaError::OtherCompiledSchema => {
                write!(f, "the store was checked by another schema")
            }
        }
    }
}

impl std::error::Error for SchemaError {}

impl SchemaError {
    /// Returns the schema error of an error of building an `UncheckedStore`.
    pub(crate) fn of_store(e: StoreError) -> SchemaError {
        match e {
            StoreError::DuplicateEntity(u) => SchemaError::DuplicateEntity(u),
            StoreError::Layout(e) => SchemaError::Layout(e),
        }
    }
}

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
        KError::Unsorted(o) => (o, "eid list not in strictly increasing order".to_string()),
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

    pub(crate) fn check_loaded_impl(&self, req: &LoadedRequest) -> Result<(), SchemaError> {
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
        let Some(x) = cedarx_kernel::find_action_sorted(ks, sa, ko, kl) else {
            return SchemaError::UnknownAction(action);
        };
        let act = &ks.acts[x];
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

    /// Returns the first of the entries `0..n` of `ix` with entity data that `check_entity`
    /// rejects, or `check_entity_closed` if `closed`, as a `SchemaError::Entity`.
    fn entity_error(
        &self,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        ix: &SortedIndex,
        n: usize,
        closed: bool,
    ) -> Option<SchemaError> {
        let e = Vec::new();
        (0..n)
            .find(|&i| {
                ix.has_data[i]
                    && !if closed {
                        check_entity_closed(&self.ks, st, ix, i)
                    } else {
                        check_entity(&self.ks, st, rq, &e, &e, ix, i)
                    }
            })
            .map(|i| {
                let (o, n) = ix.key(i);
                SchemaError::Entity(index_uid(&ix.keys[o..o + n]))
            })
    }

    /// Returns the error of a store (`ix`, with the store segment `st`) that
    /// `cedarx_kernel::check_entities_closed` rejects, as [`CompiledSchema::entity_error`] names
    /// it.
    pub(crate) fn store_error(&self, st: &Vec<u8>, ix: &SortedIndex) -> SchemaError {
        self.entity_error(st, &Vec::new(), ix, ix.has_data.len(), true)
            .unwrap_or(SchemaError::Entity(index_uid(&[])))
    }

    /// The schema actions an overlay on a checked store names (`crate::overlay::SchemaActions`):
    /// the first added entity whose UID is a schema action, and the first added entity that has
    /// a schema action as a parent. Neither depends on the store, so a checked overlay gives the
    /// same result on stores that differ only in their action entities. `key` is a buffer for one key;
    /// nothing is allocated once it has the capacity.
    #[cfg(feature = "overlay")]
    pub(crate) fn overlay_actions(
        &self,
        added: &[Entity],
        key: &mut Vec<u8>,
    ) -> crate::overlay::SchemaActions {
        let ks = &self.ks;
        let mut is_action = |u: &crate::value::EntityUid| {
            key.clear();
            crate::store::push_key(key, u.ty.encoded().as_bytes(), u.eid.as_bytes());
            cedarx_kernel::find_action_sorted(ks, key, 0, key.len()).is_some()
        };
        let first = added.iter().position(|e| is_action(&e.uid));
        let parent = added
            .iter()
            .position(|e| e.parents.iter().any(&mut is_action));
        crate::overlay::SchemaActions {
            first: first.map(|i| i as u32),
            parent: parent.map(|i| i as u32),
        }
    }

    fn check_store_impl(&self, store: &UncheckedStore) -> Result<(), SchemaError> {
        let (st, ix) = (&store.arena.data, store.index());
        if cedarx_kernel::check_entities_closed(&self.ks, st, ix) {
            return Ok(());
        }
        Err(self.store_error(st, ix))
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
        let err = self.entity_error(st, rq, &ov.ix, ov.k as usize, false);
        Err(err.unwrap_or(SchemaError::Entity(index_uid(&[]))))
    }

    /// Checks that `req` conforms to the schema: its principal, action and resource types are
    /// allowed together by the schema, and its context has the context type of the action.
    pub fn check_request(&self, req: &Request) -> Result<(), SchemaError> {
        let p = LoadedRequest::new(req).map_err(SchemaError::Layout)?;
        self.check_loaded_impl(&p)
    }

    /// Checks that the entities `es` conform to the schema, with the ancestors of each action
    /// entity of `es` closed over the schema's action hierarchy and the actions of the schema that
    /// are missing from `es` added: every entity conforms to its entity type or action, with its
    /// ancestors. The ancestors of an action entity of `es`, the transitive closure of its parents
    /// in `es` together with the schema ancestors of each of them, must be the ancestors of that
    /// action in the schema. The missing actions do not give an error. This is the check that the
    /// checked [`crate::Store`] loaders run; the function does not change `es`.
    ///
    /// In the Lean spec, this is Cedar's `entitiesMatchEnvironment` on `addActions cs es`, where
    /// `cs` is the compiled schema.
    pub fn check_entities<'a>(
        &self,
        es: impl IntoIterator<Item = &'a Entity>,
    ) -> Result<(), SchemaError> {
        let store = UncheckedStore::new(es.into_iter().cloned()).map_err(SchemaError::of_store)?;
        self.check_store_impl(&store)
    }

    /// Returns the id of the schema: the SHA-256 hash of the tables of the compiled schema. `cedarc`
    /// writes the same id in the compiled policy sets it compiles for the schema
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
    /// Cedar's `validateRequest` on a loaded request: it is in an environment
    /// of the schema.
    pub fn check_loaded(&self, req: &LoadedRequest) -> Result<(), SchemaError> {
        self.check_loaded_impl(req)
    }

    /// Checks that the entities of `store` conform to the schema, with the ancestors of each
    /// action entity of `store` closed over the schema's action hierarchy and the actions of the
    /// schema that are missing from `store` added: every entity conforms to its entity type or
    /// action, with its ancestors. The ancestors of an action entity of `store`, the transitive
    /// closure of its parents in `store` together with the schema ancestors of each of them, must
    /// be the ancestors of that action in the schema. This is the check that the checked
    /// [`crate::Store`] loaders run (`cedarx_kernel::check_entities_closed`); the function does
    /// not change `store`.
    ///
    /// In the Lean spec, this is Cedar's `entitiesMatchEnvironment` on `addActions cs es`, where
    /// `es` is the store and `cs` the compiled schema.
    pub fn check_store(&self, store: &UncheckedStore) -> Result<(), SchemaError> {
        self.check_store_impl(store)
    }
}
