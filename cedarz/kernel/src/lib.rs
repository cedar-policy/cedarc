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

//! The core of cedarz: the symbolic VM of docs/symbolic-vm-design.md, the
//! Rust counterpart of `spec/CedarzSpec/Exec` (`runSym`), with the same
//! functions and the same cases in the same order.
//!
//! The VM is generic over [`index::Index`], a multimap from hashes to ids, the
//! only part of the tables that differs between the two instances
//! (`docs/symbolic-vm-design.md` §12):
//!
//! - [`index::SimpleIndex`], an association list. The Lean proofs (`../verif`)
//!   of the Aeneas translation show that the VM simulates `runSym` for every
//!   index that meets the spec of [`index::Index`], and that `SimpleIndex`
//!   meets it.
//! - [`index::FastIndex`], a `HashMap`. Verus proves that it meets the same
//!   spec (`verus/verify.sh`), and that the VM does not panic, overflow or
//!   loop for any index.
//!
//! The term arena, the hashing, the comparisons, the store and the worklist
//! are in the shared code, so the Lean proofs cover them.
//!
//! The code is in the Rust subset of `cedarx_kernel`
//! (`../../cedarx/kernel/src/lib.rs`), with two more rules for Aeneas: a borrow
//! of a generic container is not held across the join of a `match` or an `if`
//! (helpers return owned values), and an early `return` appears only in a loop.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![forbid(unsafe_code)]
#![allow(
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::ptr_arg,
    clippy::collapsible_if,
    clippy::collapsible_else_if,
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::implicit_saturating_sub,
    clippy::len_zero,
    clippy::new_without_default,
    clippy::comparison_chain,
    // `vec!`, `Option::map`, `Option::filter`, `unwrap_or_default` and
    // `is_some` are closures, macros or library calls outside the subset. An
    // `if` inside a `match` arm stays an `if`, as in the Lean spec.
    clippy::vec_init_then_push,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::collapsible_match,
    clippy::manual_unwrap_or_default,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::type_complexity
)]
#![cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]

#[cfg(not(target_pointer_width = "64"))]
compile_error!("the kernel assumes 64-bit `usize` (numBits = 64)");

/// Without Verus, proof blocks are erased.
#[cfg(not(verus_keep_ghost))]
#[allow(unused_macros)]
macro_rules! proof {
    ($($t:tt)*) => {};
}

pub mod fold;
pub mod index;
pub mod input;
pub mod reduce;
pub mod term;
pub mod vm;
