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

//! The core of `cedarc`: the passes of the Lean compiler (`../../spec/CedarcSpec/Exec`),
//! one Rust function per Lean function, with error codes instead of messages.
//!
//! This crate is written in the subset of Rust that both Verus and Aeneas accept (no
//! iterators, closures, `?`, derives, trait objects, or loops holding a shared borrow of a
//! struct of borrows), so that one source is verified by Verus (`verus/verify.sh`: no
//! panic, no overflow, termination) and translated to Lean by Charon and Aeneas
//! (`../verif/scripts/extract.sh`), where it is proved to refine the Lean compiler. The
//! Verus annotations are `cfg_attr(verus_keep_ghost, …)` attributes and `proof!` blocks,
//! erased without Verus.

#![no_std]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![forbid(unsafe_code)]
// The code is written for Verus and Aeneas: `&Vec` instead of slices, explicit
// comparisons instead of `matches!`/`contains`, nested `if`s where a proof block sits
// between them, and `match` instead of `?` and closures on `Option`.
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

#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

/// Without Verus, proof blocks are erased.
#[cfg(not(verus_keep_ghost))]
#[allow(unused_macros)]
macro_rules! proof {
    ($($t:tt)*) => {};
}

/// Without Verus, ghost declarations are erased.
#[cfg(not(verus_keep_ghost))]
#[allow(unused_macros)]
macro_rules! proof_decl {
    ($($t:tt)*) => {};
}

pub mod action_holds;
pub mod arena;
pub mod assemble;
pub mod authorizer;
pub mod bytecode;
pub mod canon;
pub mod caps;
pub mod classes;
pub mod clone;
pub mod comb;
pub mod comb_attr;
pub mod comb_call;
pub mod compiler;
pub mod cost;
pub mod decision_path;
pub mod eq;
pub mod err;
pub use cedar_common_kernel::ext;
pub mod full_path;
pub mod ir;
pub mod irhelp;
pub mod limits;
pub mod load;
pub mod lookup;
pub mod lub;
pub mod normalize;
pub mod policy;
pub mod prog;
pub mod read;
pub mod relink;
pub mod restrict;
pub mod rewrite;
pub mod schedule;
pub mod schema_check;
pub mod schema_decode;
pub mod schema_decompile;
pub mod schema_tables;
pub mod simplify;
pub mod sort;
pub mod steps;
pub mod structure;
pub mod subst;
pub mod template;
pub mod tinput;
pub mod tree;
pub mod types;
pub mod typing;
pub mod validate;
pub mod walk;
pub mod walk_c;
pub mod wellformed;
pub mod wire;
