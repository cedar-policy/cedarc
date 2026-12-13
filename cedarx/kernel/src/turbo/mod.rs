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

//! Optimized versions of kernel functions, built only with the `turbo` feature.
//!
//! Each function here has the same functional contract in Verus as the kernel function it
//! replaces (the `spec_*` functions of `mem.rs` and `index.rs`), so by transitivity it returns
//! what the kernel's function returns on every input. The Lean proofs are about the kernel's
//! functions, as Aeneas translates them; nothing here is reachable from the entry points of
//! `verif/scripts/extract.sh`, and the kernel does not call this module. `std_models.rs` lists
//! the trusted facts about the standard library this module relies on. `memo.rs` is not a copy
//! of a kernel function: it is a `&mut` structure the caller passes, whose lookups return what
//! the kernel's lookups of `index.rs` return (`spec_entity`, `spec_anc_find`).

pub mod index;
pub mod memo;
pub mod std_models;
