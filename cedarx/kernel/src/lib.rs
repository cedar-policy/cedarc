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

//! The core of `cedarx`: the value readers, the program checker, the VM loops
//! (`exec`, `run_prog`), the decoders of a program and of an artifact, the
//! reading of a response (`authz`), the templates and links (`links`), the
//! entity index (`build_index`), the protobuf entity loader (`proto`) and the
//! compiled schema (`schema`).
//!
//! This crate is written in the subset of Rust that both Verus and Aeneas
//! accept (no iterators, closures, slice ranges, trait objects, or structs
//! holding borrows behind `&mut`), so that one source is verified by Verus
//! (`verus/verify.sh`: no panic, no overflow, termination, the `verus_spec`
//! facts) and translated to Lean by Charon and Aeneas
//! (`../verif/scripts/extract.sh`), where it is proved against the Lean
//! semantics of the compiled programs. The Verus annotations are
//! `cfg_attr(verus_keep_ghost, …)` attributes and `proof!` blocks, erased
//! without Verus.

#![no_std]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![forbid(unsafe_code)]
// The code is written for Verus and Aeneas: `&Vec` instead of slices (Aeneas
// translates `Vec` operations it models, and the VM's segments are `Vec`s),
// explicit comparisons instead of `matches!`/`contains`/`saturating_sub`,
// nested `if`s where a proof block sits between them, `match` instead of `?`
// and closures on `Option`, and byte arrays written out.
#![allow(
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::ptr_arg,
    clippy::collapsible_if,
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::implicit_saturating_sub,
    clippy::len_zero,
    clippy::manual_map,
    clippy::question_mark,
    clippy::byte_char_slices
)]
#![cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]

// The feature `unverified-32bit` is for the browser demo (wasm32) only: the Lean proofs of this
// kernel model `usize` as 64 bits, so a 32-bit build is not covered by them.
#[cfg(all(not(target_pointer_width = "64"), not(feature = "unverified-32bit")))]
compile_error!(
    "the kernel assumes 64-bit `usize` (numBits = 64); the feature `unverified-32bit` lifts this for the wasm32 demo, without the proofs"
);

extern crate alloc;

/// Without Verus, proof blocks are erased.
#[cfg(not(verus_keep_ghost))]
macro_rules! proof {
    ($($t:tt)*) => {};
}

/// Without Verus, ghost declarations are erased.
#[cfg(not(verus_keep_ghost))]
macro_rules! proof_decl {
    ($($t:tt)*) => {};
}

pub mod actions;
pub mod authz;
pub mod decode;
pub mod exec;
pub mod ext;
pub mod index;
pub mod links;
pub mod mem;
pub mod overlay;
pub mod pack;
pub mod prog;
pub mod slice;
#[cfg(feature = "turbo")]
pub mod turbo;
pub mod utf8;

pub use actions::{StoreError, WithActions, check_store, checked_hier_matches};
pub use authz::{
    FORBID, PERMIT, Parts, decide, is_authorized, is_authorized_f, is_authorized_many, status_error,
};
pub use decode::{DecodeError, LitError, decode_program};
pub use exec::{
    Entities, Outcome, Vars, VmFailure, err_status, exec, exec_prog, exec_prog_f, run_prog,
};
pub use index::SortedIndex;
pub use links::{
    KLink, KLinkIndex, KLinks, KTemplate, TEST_EQ, TEST_IN, TEST_NONE, link_holds, link_index,
    link_statuses,
};
pub use mem::*;
pub use overlay::{
    OVERLAY_MAX, OVERLAY_MAX_ANCS, OVERLAY_MAX_PARENTS, Overlaid, Overlay, OverlayError,
    check_overlay, overlaid_entity, prepare_overlay,
};
pub use pack::{
    MAX_DEPTH, PValue, PackError, pack_record, pack_record_in, pack_set_in, pack_str, pack_uid,
    pack_value, pack_value_in,
};
pub use prog::{CedarError, Cell, MkRec, Op, PatElem, Program, Var, VerifyError, effect, verify};
pub use slice::{
    Pin, SliceError, SliceFix, Sliced, slice_hier_matches, slice_matches, slice_program,
};

pub mod artifact;
pub use artifact::{
    ArtifactError, KIND_DECISION, KIND_FULL, KPolicySet, SECTION_LINK_TYPES, SECTION_LINKS,
    decode_policy_set,
};

pub mod build_index;
pub use build_index::{IndexError, KEntities, build_index};

pub mod proto;
pub use proto::{MAX_NEST, ProtoError, load_entities, load_request};

pub mod schema;
pub use schema::{
    KSchema, SchemaError, check_entities, check_entities_closed, check_entity_closed,
    check_request, decode_schema, find_action_sorted,
};
