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

//! The trusted models of standard-library functions used by `turbo`: none.
//!
//! Every `assume_specification` and every `external_body` function of the crate would be in
//! this file, each with a comment stating the behaviour of the standard library it assumes and
//! why that behaviour holds. `docs/BYTECODE_DESIGN.md` (the trusted base of the Rust proofs) and
//! `docs/DESIGN.md` (section 3.5) list them.
//!
//! `turbo::index` needs none: it reads words from a subslice taken once (`&v.as_slice()[a..b]`,
//! which vstd specifies as `v@.subrange(a, b)`) and builds the word from eight indexed bytes.
//! Verus does not accept `u32::from_le_bytes`, `u64::from_le_bytes`, `swap_bytes`,
//! `<[u8; N]>::try_from(&[u8])` or `get_unchecked`, and nothing here calls them.
//!
//! `turbo::memo` needs none either: it uses `Vec::new`, `push`, `clear`, indexing, `len` and
//! integer operations. It avoids `wrapping_mul` (its hash is shifts and xors).
