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

use cedarx_kernel::schema::{KSchema, SchemaError as KError, decode_schema};

use crate::arena::PackError;
use crate::load::EntityLoadError;
use crate::program::load_error;
use crate::request::PackedRequest;
use crate::store::UncheckedStore;
use crate::value::{Entity, Request};
use crate::vm::vars;
use crate::wire::LoadError;

/// A schema compiled by `cedarc --schema`. Immutable; share it between
/// threads.
#[derive(Debug)]
pub struct CompiledSchema {
    ks: KSchema,
    /// Distinct for each decoded compiled schema: a
    /// [`crate::Store`] records the compiled schema that checked it.
    pub(crate) id: u64,
}

/// Why a request or entities do not conform to the schema.
///
/// The kernel's `check_request` and `check_entities` answer yes or no, so
/// [`SchemaError::Request`] and [`SchemaError::Entities`] carry no detail and name no
/// entity or attribute. To find the entity that fails, check the entities one at a time.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SchemaError {
    /// The request is in no environment of the schema. The kernel answers yes or no and
    /// names no part of the request.
    Request,
    /// The entities do not match the schema. The kernel answers yes or no and names no
    /// entity.
    Entities,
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
            SchemaError::Request => write!(f, "the request does not conform to the schema"),
            SchemaError::Entities => write!(f, "the entities do not conform to the schema"),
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
    /// Decode a compiled schema written by `cedarc --schema` (the kernel's
    /// `decode_schema`).
    pub fn from_bytes(b: &[u8]) -> Result<CompiledSchema, LoadError> {
        let ks = decode_schema(b.to_vec()).map_err(schema_error)?;
        Ok(CompiledSchema {
            ks,
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
        })
    }

    /// Put the compiled schema behind an `Arc`, to load it once and share it
    /// between policy sets and threads (`PolicySet::from_bytes`). It moves the
    /// tables; nothing is copied.
    pub fn into_shared(self) -> Arc<CompiledSchema> {
        Arc::new(self)
    }

    pub(crate) fn check_packed_impl(&self, req: &PackedRequest) -> Result<(), SchemaError> {
        let e = Vec::new();
        if cedarx_kernel::check_request(&self.ks, &e, &req.arena.data, &e, &e, &vars(req)) {
            Ok(())
        } else {
            Err(SchemaError::Request)
        }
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
        if cedarx_kernel::check_entities(&self.ks, &store.arena.data, store.index()) {
            Ok(())
        } else {
            Err(SchemaError::Entities)
        }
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
    ) -> bool {
        cedarx_kernel::check_overlay(&self.ks, st, rq, ov)
    }

    /// `check_packed` on the packed `req`.
    pub fn check_request(&self, req: &Request) -> Result<(), SchemaError> {
        let p = PackedRequest::new(req).map_err(SchemaError::Pack)?;
        self.check_packed_impl(&p)
    }

    /// `check_store` on the store of `es`.
    pub fn check_entities<'a>(
        &self,
        es: impl IntoIterator<Item = &'a Entity>,
    ) -> Result<(), SchemaError> {
        let store = UncheckedStore::new(es.into_iter().cloned()).map_err(SchemaError::Pack)?;
        self.check_store_impl(&store)
    }

    /// The schema id of the header: the SHA-256 hash of the tables, which
    /// `cedarc` also writes in the artifacts it compiles for the same schema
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
