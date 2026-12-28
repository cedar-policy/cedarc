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

//! cedarx, the Cedar executable runtime: it loads a compiled policy set (`.cepa`)
//! that `cedarc` compiled from a policy set and a schema, and authorizes requests with it.
//!
//! In this documentation, the *compiled policy set* is the `.cepa` file written by
//! `cedarc --full` or `cedarc --decision`, and the *compiled schema* is the `.cesc` file
//! written by `cedarc --schema`.
//!
//! A compiled policy set holds one program: the full program (`cedarc --full`), for
//! Cedar's whole response, or the decision program (`cedarc --decision`).
//! [`PolicySet`] is `PolicySet<kind::FullProgram>`; `PolicySet<kind::DecisionProgram>` runs
//! the decision program. Loading a compiled policy set of the other kind fails.
//!
//! The default API is the checked path: a policy set is loaded from its
//! compiled policy set and its compiled schema (`cedarc --schema`), the store is checked
//! against that compiled schema when it is built, and every request is checked
//! before it is authorized.
//!
//! ```text
//! CompiledSchema::from_bytes(cesc)?.into_shared()  the compiled schema, loaded once, an Arc
//! PolicySet::from_bytes(&schema, cepa)         the compiled policy set, checked against that schema
//! PolicySet::from_bytes_with(&schema, cepa, &LoadOptions { optimize: true })   longer load, shorter requests
//! Store::from_json(&schema, text)              entities checked against the schema
//! set.is_authorized(&store, &request)          one request; dset.decide(&store, &request)
//! Session::new(&set, &store)                   one per thread; checks each request
//! session.is_authorized(&request)              Cedar's response (full); is_authorized_into reuses one
//! session.decide(&request)                     Cedar's decision (decision kind)
//! set.reload(cepa)                             another compiled policy set (e.g. relinked), same compiled schema
//! Store::from_protobuf(&schema, bytes), Store::new(&schema, entities)
//! Store::from_cedar(&schema, &entities)        cedar-policy's `Entities` (feature `cedar`)
//! MultiPolicySet::new(&[&set1, &set2])         several checked full sets of one schema, run as their union
//! MultiSession::new(&multi, &store)            one per thread
//! ```
//!
//! With default features a program can load a compiled policy set and a compiled schema, build a
//! checked [`Store`], authorize and decide on a [`Session`], reload a compiled policy set (drop the
//! `Session` first, since it borrows the set), and swap a whole set by keeping it in an
//! `ArcSwap<PolicySet>` and making a new `Session` after each swap. It cannot compile policies:
//! `cedarc` does that, as a binary or as the `cedarc` crate's `cedarc::compile`. The README of this
//! crate has the section "Capabilities with default features".
//!
//! Features: `cedar` converts cedar-policy values. The experimental features
//! `slicing` (`SlicedPolicySet`, `SlicedDecisionSet`: only what a request for fixed principal,
//! action or resource UIDs runs) and `overlay` (`*_with_entities`: entities added for one request)
//! may change; `experimental` enables both. `internals`, `turbo` and `turbo-memo` are described below.
//!
//! The non-default `internals` feature exposes the unchecked path and the
//! low-level items for benchmarking and external testing: `UncheckedPolicySet`,
//! `UncheckedSession`, `UncheckedStore`, `UncheckedMultiPolicySet`,
//! `UncheckedMultiSession`, the `Vm`, `LoadedRequest`, the decoded `Program`
//! and its `Op`s.
//! Without it there is no public way to authorize without the compiled-schema
//! checks.
//!
//! With templates, a set's policies are the static policies, then the links; a
//! response refers to either by that index. A [`PolicySet`] and a [`Store`] are
//! immutable and `Sync`; a session is per thread.
//!
//! Which enums can grow: the error enums (`SchemaError`, `LayoutError`, `StoreError`, `LoadError`,
//! `EntitiesError` (feature `overlay`), `AuthzError`, `SlicingError` (feature `slicing`),
//! `ConvertError`), `Value` and `VmFailure` are `#[non_exhaustive]`, since a new failure mode
//! or Cedar extension type can be added, so a
//! `match` on them outside this crate needs a `_` arm. `Decision` and `Effect` are exhaustive
//! because Cedar has exactly two of each. `CedarError` is exhaustive because it mirrors
//! `Cedar.Spec.Error`. `VmFailure::OutOfFuel` comes only from the kernel's fuel-bounded
//! `run_prog`; `Session::is_authorized` and `Session::decide` fail with `Fault` or
//! `OutOfMemory` only.
//!
//! The error variants that wrap another error (such as `AuthzError::Invalid`, `AuthzError::Layout`,
//! `SchemaError::Load`) are transparent: their `Display` is that of the wrapped error and
//! `source()` is `None`. Match on the variant to reach the wrapped error.
//!
//! Limits: every runtime loads a compiled policy set within the limits of the format
//! (`docs/BYTECODE_DESIGN.md` §4.5: per program `2^30` literal bytes and
//! `2^32 - 2` instructions, per link `2^30 - 1` bytes of uids), and loading
//! rejects one beyond them. A caller with smaller limits measures the compiled policy set:
//! its length, the policy, template and link counts ([`PolicySet::len`],
//! [`PolicySet::templates`], [`PolicySet::links`]), and, with the `internals`
//! feature, each program's instructions and literal bytes.
//!
//! **Guarantees.** The theorems are about the kernel (`cedarx-kernel`), which the unchecked
//! `is_authorized` and `decide` call. A request and entities *conform* to a
//! schema if the request is in one of its request environments (a principal
//! type, an action and a resource type the schema allows together) and both are
//! an instance of that environment; in particular the entities hold the
//! schema's action entities with the schema's action hierarchy. On a request
//! and entities that conform to the schema the policies were compiled for, the
//! kernel's `is_authorized` returns Cedar's decision and policy lists and its
//! `decide` Cedar's decision, or the VM fails with `VmFailure::OutOfMemory`, for
//! both load paths and with templates (`CedarxProofs.CorrectOnBytes.end_to_end`,
//! `end_to_end_decision`, their `_t` variants; all in `cedarx/verif`). The
//! theorems also assume that the inputs are *canonical*: as Cedar values, their
//! sets and maps are sorted and duplicate-free (as Cedar's `Set.make` and
//! `Map.make` build them); and the entities' ancestor sets are transitively
//! closed, which holds for cedar-policy's `Entities`; the store loaders compute
//! the closure. `ProtoLoad.end_to_end_proto` covers the protobuf loader; the
//! parsers of the extension strings are proved equal to Cedar's (`ext_agree`).
//! The unchecked path does not check conformance; the
//! default [`PolicySet`] and [`Store`] check it with the compiled schema
//! (`CorrectOnBytesChecked.end_to_end_checked`). The kernel's store check
//! (`cedarx_kernel::check_store`) accepts the given action entities whose ancestors, closed over
//! the schema's action hierarchy, are their schema ancestors, and clears their data flag, so that
//! a checked [`Store`] holds no schema action entity and its runs read every schema action from
//! the action table of the compiled schema (`cedarx_kernel::WithActions`). The theorem is about
//! that run, and gives Cedar's response on the given entities with the ancestors of their action
//! entities closed over the schema's action hierarchy and the missing schema action entities
//! added. This crate is not translated: its layout of requests and entities and the choice of
//! program are stated as hypotheses (`docs/DESIGN.md` §3.1 lists them, §3.5 what is trusted),
//! and building [`Response`] from the kernel's lists, the JSON loader and the `cedar`
//! conversions are tested, not proved.

#![forbid(unsafe_code)]
#![deny(rustdoc::broken_intra_doc_links, rustdoc::private_intra_doc_links)]

#[cfg(feature = "internals")]
#[doc(hidden)]
pub mod arena;
#[cfg(not(feature = "internals"))]
mod arena;
mod authz;
mod load;
#[cfg(feature = "turbo-memo")]
mod memo_gate;
mod multi;
#[cfg(feature = "overlay")]
mod overlay;
mod program;
mod request;
mod schema;
#[cfg(feature = "slicing")]
mod slice;
mod store;
mod value;
mod vm;
mod wire;

#[cfg(feature = "cedar")]
pub mod cedar;

#[cfg(feature = "internals")]
#[doc(hidden)]
pub mod disasm;

pub use arena::LayoutError;
pub use authz::{
    AuthzError, Decision, Effect, LinkInfo, LoadOptions, Metadata, PolicyInfo, PolicySet, Response,
    Session, Store, TemplateInfo, kind,
};
pub use load::EntityLoadError;
pub use multi::{MultiPolicySet, MultiSession};
#[cfg(feature = "overlay")]
pub use overlay::EntitiesError;
pub use program::CedarError;
pub use schema::{CompiledSchema, SchemaError};
#[cfg(feature = "slicing")]
pub use slice::{
    SliceOptions, SliceReport, SliceVar, SliceWith, SliceWithHierarchy, SlicedDecisionSession,
    SlicedDecisionSet, SlicedPolicySet, SlicedSession, SlicingError,
};
pub use store::StoreError;
pub use value::{Entity, EntityTypeName, EntityUid, ExtensionParseError, IpNet, Request, Value};
pub use vm::VmFailure;
pub use wire::LoadError;

/// Low-level items for benchmarking and external testing of cedarx's
/// internals, behind the non-default `internals` feature. They give an
/// unchecked path (no compiled-schema checks) and expose the VM and the
/// compiled policy set format; the default API checks every request and store. The
/// `arena` module is public under this feature too.
#[cfg(feature = "internals")]
#[doc(hidden)]
pub use authz::{UncheckedPolicySet, UncheckedSession};
#[cfg(feature = "internals")]
#[doc(hidden)]
pub use multi::{UncheckedMultiPolicySet, UncheckedMultiSession};
#[cfg(feature = "internals")]
#[doc(hidden)]
pub use program::{Op, PatElem, Program, Var};
#[cfg(feature = "internals")]
#[doc(hidden)]
pub use request::LoadedRequest;
#[cfg(all(feature = "internals", feature = "slicing"))]
#[doc(hidden)]
pub use slice::{UncheckedSlicedDecisionSet, UncheckedSlicedPolicySet};
#[cfg(feature = "internals")]
#[doc(hidden)]
pub use store::UncheckedStore;
#[cfg(feature = "internals")]
#[doc(hidden)]
pub use vm::{Cell, Outcome, PolicyResult, Vm};

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
