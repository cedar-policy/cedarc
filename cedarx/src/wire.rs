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

//! Reading the compiled policy set written by `cedarc` (`spec/CedarxSpec/Exec/Wire.lean`).
//!
//! ```text
//! cepa     := "CEPA" metadata
//!             [u32 npolicies] npolicies × policy
//!             u8 kind prog                                        -- kind: 0 full, 1 decision
//! metadata := [u32 version = 1] [32 bytes hash] [32 bytes schema id] str payload
//!             [u32 nsections] nsections × ([u32 id] [u32 len][len bytes])
//! policy   := str id, u8 effect                                   -- 0 permit, 1 forbid
//! prog     := [u32 nres] [u32 arenaLen][arenaLen bytes] [u32 ninstrs] ninstrs × instr
//! ```
//!
//! The full program leaves the status of policy `i` in result slot `i`
//! (`nres = npolicies`); the decision program leaves the decision in its one
//! slot (`nres = 1`).
//!
//! A set with templates has one section, the links section (id
//! `0x8000_0001`, critical; layout in `cedarx_kernel::cepa`): the
//! templates' blocks, the links and, on the decision kind, the program of the
//! static forbids. The policy table then lists the static policies and then
//! the links, and the full program has one result slot per static policy.
//! The kernel decodes it (`cedarx_kernel::decode_policy_set`); this module
//! maps the kernel's errors to [`LoadError`]s.

use std::fmt;

use cedarx_kernel::CepaError;

use crate::program::load_error;

/// The errors of loading a compiled policy set or a compiled schema: the bytes are invalid, or the
/// loaded parts do not fit together.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum LoadError {
    /// The bytes are not a valid compiled policy set or compiled schema.
    Decode {
        /// The byte of the input where the problem was found.
        offset: usize,
        /// What is wrong at that byte.
        msg: String,
    },
    /// The bytes decode, but do not fit the schema, the kind, or the other sets they are loaded
    /// with.
    Mismatch(String),
}

impl LoadError {
    pub(crate) fn decode(offset: usize, msg: impl Into<String>) -> Self {
        LoadError::Decode {
            offset,
            msg: msg.into(),
        }
    }

    pub(crate) fn mismatch(msg: impl Into<String>) -> Self {
        LoadError::Mismatch(msg.into())
    }

    /// Returns the message, without the byte offset.
    pub fn message(&self) -> &str {
        match self {
            LoadError::Decode { msg, .. } | LoadError::Mismatch(msg) => msg,
        }
    }

    /// Returns the byte of the input where the problem was found, for a [`LoadError::Decode`].
    pub fn offset(&self) -> Option<usize> {
        match self {
            LoadError::Decode { offset, .. } => Some(*offset),
            LoadError::Mismatch(_) => None,
        }
    }
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadError::Decode { offset, msg } => {
                write!(f, "byte {offset} of the compiled policy set: {msg}")
            }
            LoadError::Mismatch(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for LoadError {}

/// Formats the error on a compiled policy set of `n` bytes, more than
/// [`cedarx_kernel::cepa::POLICY_SET_MAX`]. The message is that of `Wire.checkPolicySetSize` in the
/// Lean spec, which the Lean and the Rust `cedarc` print when their output would be that large.
fn too_large(n: usize) -> String {
    format!(
        "a compiled policy set of {n} bytes, above the limit of {} bytes",
        cedarx_kernel::cepa::POLICY_SET_MAX
    )
}

/// The compiled policy set offset and message of a kernel compiled policy set error.
pub(crate) fn cepa_error(e: CepaError) -> LoadError {
    let (offset, msg) = match e {
        CepaError::Decode(e) => return load_error(e),
        CepaError::Magic => (4, "not a compiled policy set of cedarc".to_string()),
        CepaError::Version(o, v) => (
            o,
            format!(
                "compiled policy set version {v}, expected {} to {}",
                cedarx_kernel::cepa::CEPA_MIN_VERSION,
                cedarx_kernel::cepa::CEPA_VERSION
            ),
        ),
        CepaError::SectionOrder(o, id) => (
            o,
            format!("section {id}: section ids start at 1 and increase"),
        ),
        CepaError::Critical(o, id) => (
            o,
            format!("section {id:#x} is marked critical and is not known to this version"),
        ),
        CepaError::Effect(o, e) => (o, format!("bad effect {e}")),
        CepaError::Kind(o, k) => (o, format!("bad program kind {k}")),
        CepaError::Slots(o, n) => (o, format!("program with {n} result slots")),
        CepaError::Links(o) => (o, "malformed links section".to_string()),
        CepaError::Trailing(o) => (o, "trailing bytes".to_string()),
        CepaError::TooLarge(n) => (0, too_large(n)),
    };
    LoadError::decode(offset, msg)
}
