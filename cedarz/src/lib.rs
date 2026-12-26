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

//! cedarz, the symbolic VM for Cedar policy sets compiled by `cedarc`
//! (`docs/symbolic-vm-design.md`). It loads the compiled policy sets that cedarx loads and runs
//! their programs on a partial input, where any part of the request or of the
//! entity store may be unknown. A run ends with leaves: a guard and an
//! outcome, both terms over the unknowns.
//!
//! In this documentation, the *compiled policy set* is the `.cepa` file written by
//! `cedarc --full` or `cedarc --decision`, and the *compiled schema* is the `.cesc` file
//! written by `cedarc --schema`.
//!
//! The VM is in the kernel crate (`cedarz_kernel::vm::run_sym`, `kernel/`), and is generic over
//! the index of its tables. This crate builds inputs, runs the kernel with [`FastIndex`] (or
//! [`SimpleIndex`], the index that the Lean proofs check), and reads the results. It has no run
//! loop of its own.
//!
//! - [`input`]: building a partial input.
//! - [`term`]: reading cells.
//! - [`eval`]: the value of a term on a concrete input, for tests.
//! - [`pretty`]: terms and result slots as Cedar-like text.
//! - `tpe` (feature `cedar`): from the inputs of Cedar's type-aware partial
//!   evaluation to a partial input.
//!
//! **Guarantees.** The kernel's `run_sym` is the Rust counterpart of the Lean VM `runSym`
//! (`spec/CedarzSpec/Exec`). What is proved (`cedarz/verif`, `CedarzProofs.run_sym_full_sound` and
//! `run_sym_decision_sound`), for a compiled policy set without templates: if `run_sym`
//! returns leaves, then on every concrete request and entities that conform to
//! the schema (are an instance of one of its request environments), are
//! canonical (their sets and maps sorted and duplicate-free) and are consistent
//! with the partial input (each unknown given a value), some leaf's guard holds,
//! and every leaf whose guard holds gives the status of each policy (full
//! program) or Cedar's decision (decision program). Assumed, not proved: that
//! this crate builds the partial input the theorems take (`InputR`, `ArenaOK`;
//! `src/input.rs` is not translated), and that the index meets the spec of
//! [`Index`] (`IndexSpec`; Lean checks [`SimpleIndex`] against it, and for
//! [`FastIndex`] it is the argument of `docs/symbolic-vm-design.md` §12.3).
//! §12.5 of that document lists what the theorems do not cover.

#![deny(rustdoc::broken_intra_doc_links, rustdoc::private_intra_doc_links)]

pub mod eval;
pub mod input;
pub mod pretty;
pub mod term;
#[cfg(feature = "cedar")]
pub mod tpe;

use std::marker::PhantomData;

use cedarx::kind::{self, Kind};
use cedarx_kernel::{CepaError, KPolicySet, Program, TAG_INT, decode_policy_set};
use cedarz_kernel::term::as_lit;
use cedarz_kernel::vm::run_sym;

pub use cedarz_kernel::index::{FastIndex, Index, SimpleIndex};
pub use cedarz_kernel::input::{EX_NO, EX_UNKNOWN, EX_YES, PEntity, PRequest, PStore};
pub use cedarz_kernel::term::{FALSE, Node, SOp, TRUE, Terms};
pub use cedarz_kernel::vm::{ITE_DEPTH, Leaf, Run, SOut, SState, Stats};
pub use input::{Concrete, NewIndex, PInput, SchemaSetError, entity, uid_key_bytes};

use crate::term::{EMPTY, Segs};

/// The errors of [`PolicySet::from_bytes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PolicySetLoadError {
    /// The kernel's decoder rejected the compiled policy set.
    Decode(CepaError),
    /// The program of the compiled policy set is of the other kind: the kind byte of the compiled
    /// policy set.
    WrongKind(u8),
    /// The compiled policy set has templates (the links section,
    /// `cedarx_kernel::cepa::SECTION_LINKS`), which cedarz does not run.
    Templates,
}

impl std::fmt::Display for PolicySetLoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PolicySetLoadError::Decode(e) => write!(f, "not a valid compiled policy set: {e:?}"),
            PolicySetLoadError::WrongKind(k) => {
                let name = if *k == cedarx_kernel::KIND_FULL {
                    "full"
                } else {
                    "decision"
                };
                write!(
                    f,
                    "the compiled policy set holds a {name} program, not the kind requested"
                )
            }
            PolicySetLoadError::Templates => {
                f.write_str("the compiled policy set has templates, which cedarz does not run")
            }
        }
    }
}

impl std::error::Error for PolicySetLoadError {}

/// A policy set loaded from a compiled policy set written by `cedarc`, whose program is of the kind
/// `K`. [`PolicySet::full`] runs a full program symbolically, and [`PolicySet::decide`] a decision
/// program. Compiled policy sets with templates are not supported.
pub struct PolicySet<K: Kind = kind::FullProgram> {
    set: KPolicySet,
    schema_id: [u8; cedarx_kernel::schema::SCHEMA_ID_LEN],
    kind: PhantomData<K>,
}

impl<K: Kind> PolicySet<K> {
    /// Decodes the compiled policy set `bytes`. Fails on a compiled policy set of the other kind,
    /// and on one with templates.
    pub fn from_bytes(bytes: &[u8]) -> Result<PolicySet<K>, PolicySetLoadError> {
        let set = decode_policy_set(&bytes.to_vec()).map_err(PolicySetLoadError::Decode)?;
        if set.kind != K::CODE {
            return Err(PolicySetLoadError::WrongKind(set.kind));
        }
        if !set.links.templates.is_empty() {
            return Err(PolicySetLoadError::Templates);
        }
        // `decode_policy_set` checked that the compiled policy set holds the schema id
        let at = cedarx_kernel::cepa::SCHEMA_ID_AT;
        let mut schema_id = [0; cedarx_kernel::schema::SCHEMA_ID_LEN];
        schema_id.copy_from_slice(&bytes[at..at + cedarx_kernel::schema::SCHEMA_ID_LEN]);
        Ok(PolicySet {
            set,
            schema_id,
            kind: PhantomData,
        })
    }

    /// Returns the decoded compiled policy set, in the kernel's type.
    pub fn kernel_set(&self) -> &KPolicySet {
        &self.set
    }

    /// Returns the schema id in the header of the compiled policy set: the SHA-256 of the tables of
    /// the schema it was compiled for, or zeros if it has none.
    pub fn schema_id(&self) -> &[u8; cedarx_kernel::schema::SCHEMA_ID_LEN] {
        &self.schema_id
    }

    /// Formats the guard of `leaf` as Cedar-like text. `run` is a run of `self` on `input`. The
    /// unknowns are named `?0`, `?1`, in the order in which `input` created them; [`pretty::Pretty`]
    /// can name them otherwise.
    pub fn guard_text<I>(&self, run: &Run<I>, input: &PInput<I>, leaf: &Leaf) -> String {
        let segs = Segs::new(input.segment(), &self.set.prog.lits, &run.wk);
        pretty::Pretty::new(&run.terms, segs, &[]).guard(leaf.guard)
    }

    /// Returns the program.
    pub fn program(&self) -> &Program {
        &self.set.prog
    }

    fn run<I: NewIndex>(&self, nres: usize, input: &PInput<I>) -> Run<I> {
        let p = &self.set.prog;
        let m = Segs::new(input.segment(), &p.lits, &EMPTY).mem();
        run_sym(
            p,
            nres,
            m,
            input.store(),
            input.request(),
            input.terms().clone(),
        )
    }
}

impl PolicySet<kind::DecisionProgram> {
    /// Runs the decision program symbolically on `input` and returns the run. The program has one
    /// result slot, 1 for allow.
    pub fn decide<I: NewIndex>(&self, input: &PInput<I>) -> Run<I> {
        self.run(1, input)
    }
}

impl PolicySet<kind::FullProgram> {
    /// Runs the full program symbolically on `input` and returns the run. Result slot `i` holds the
    /// status of policy `i`.
    pub fn full<I: NewIndex>(&self, input: &PInput<I>) -> Run<I> {
        self.run(self.set.ids.len(), input)
    }
}

/// Returns the decision of the leaf `l` of a run of the decision program, if it is known: `true`
/// for allow.
pub fn leaf_decision<I>(run: &Run<I>, l: &Leaf) -> Option<bool> {
    match &l.out {
        SOut::Done(res) => match res.first().and_then(|&t| as_lit(&run.terms, t)) {
            Some(c) if c.tag == TAG_INT => Some(c.pay == 1),
            _ => None,
        },
        _ => None,
    }
}

/// Returns the decision of a run of the decision program, if every leaf has the same known
/// decision.
pub fn run_decision<I>(run: &Run<I>) -> Option<bool> {
    let ls = run.leaves.as_ref()?;
    let d = leaf_decision(run, ls.first()?)?;
    ls.iter()
        .all(|l| leaf_decision(run, l) == Some(d))
        .then_some(d)
}
