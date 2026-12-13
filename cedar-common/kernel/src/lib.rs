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

//! The extension-value parsers of Cedar (`decimal`, `ip`, `datetime`, `duration`), each
//! proved equal to the Lean parser in `Cedar/Spec/Ext` (`../verif/CommonProofs`). The crate
//! is shared by `cedarc-kernel`, `cedarx-kernel` and the `cedarx` main crate. Each entry point
//! (`decimal::parse`, `ipaddr::ip`, `datetime::parse`, `datetime::duration_parse`) reads the
//! bytes `b[o..q]` in place.
//!
//! It is written in the subset of Rust that both Verus and Aeneas accept, as `cedarc-kernel`
//! is (`verus/verify.sh`, `../verif/scripts/extract.sh`). The Verus annotations are
//! `cfg_attr(verus_keep_ghost, …)` attributes and `proof!` blocks, erased without Verus.

#![no_std]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![forbid(unsafe_code)]
// The code is written for Verus and Aeneas: byte slices and indices instead of iterators and
// `split`, explicit comparisons instead of `matches!`/`contains`, nested `if`s where a proof block sits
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

pub mod ext;
