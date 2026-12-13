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
//! (docs/symbolic-vm-design.md). It loads the artifacts cedarx loads and runs
//! their programs on a partial input, where any part of the request or of the
//! entity store may be unknown. A run ends with leaves: a guard and an
//! outcome, both terms over the unknowns.
//!
//! What is proved (`cedarz/verif`, `CedarzProofs.run_sym_full_sound` and
//! `run_sym_decision_sound`), for an artifact without templates: if `run_sym`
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
//!
//! The VM is the kernel's (`cedarz_kernel::vm::run_sym`, `kernel/`), the Rust
//! counterpart of the Lean VM `spec/CedarzSpec/Exec` (`runSym`), generic over
//! the index of its tables. This crate builds inputs, runs the kernel with
//! [`FastIndex`] (or [`SimpleIndex`], the model the Lean proofs check), and
//! reads the results. It has no run loop of its own.
//!
//! - [`input`]: building a partial input.
//! - [`term`]: reading cells.
//! - [`eval`]: the value of a term on a concrete input, for tests.
//! - [`pretty`]: terms and result slots as Cedar-like text.
//! - `tpe` (feature `cedar`): from the inputs of Cedar's type-aware partial
//!   evaluation to a partial input.

#![deny(rustdoc::broken_intra_doc_links, rustdoc::private_intra_doc_links)]

pub mod eval;
pub mod input;
pub mod pretty;
pub mod term;
#[cfg(feature = "cedar")]
pub mod tpe;

use std::marker::PhantomData;

use cedarx::kind::{self, Kind};
use cedarx_kernel::{ArtifactError, KPolicySet, Program, TAG_INT, decode_policy_set};
use cedarz_kernel::term::as_lit;
use cedarz_kernel::vm::run_sym;

pub use cedarz_kernel::index::{FastIndex, Index, SimpleIndex};
pub use cedarz_kernel::input::{EX_NO, EX_UNKNOWN, EX_YES, PEntity, PRequest, PStore};
pub use cedarz_kernel::term::{FALSE, Node, SOp, TRUE, Terms};
pub use cedarz_kernel::vm::{ITE_DEPTH, Leaf, Run, SOut, SState, Stats};
pub use input::{Concrete, NewIndex, PInput, SchemaSetError, entity, uid_key_bytes};

use crate::term::{EMPTY, Segs};

/// Why [`PolicySet::from_bytes`] rejected an artifact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ArtifactLoadError {
    /// The kernel's decoder rejected it.
    Artifact(ArtifactError),
    /// Its program is of the other kind; the kind byte it has.
    WrongKind(u8),
    /// It has templates (the links section, `cedarx_kernel::artifact::SECTION_LINKS`),
    /// which this machine does not run.
    Templates,
}

impl std::fmt::Display for ArtifactLoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ArtifactLoadError::Artifact(e) => write!(f, "not a valid artifact: {e:?}"),
            ArtifactLoadError::WrongKind(k) => {
                let name = if *k == cedarx_kernel::KIND_FULL {
                    "full"
                } else {
                    "decision"
                };
                write!(
                    f,
                    "the artifact holds a {name} program, not the kind requested"
                )
            }
            ArtifactLoadError::Templates => {
                f.write_str("the artifact has templates, which cedarz does not run")
            }
        }
    }
}

impl std::error::Error for ArtifactLoadError {}

/// A decoded artifact (the kernel's [`KPolicySet`]) whose program is of the
/// kind `K`, as for `cedarx::UncheckedPolicySet`: [`PolicySet::full`] runs a full
/// program, [`PolicySet::decide`] a decision program.
pub struct PolicySet<K: Kind = kind::FullProgram> {
    set: KPolicySet,
    schema_id: [u8; cedarx_kernel::schema::SCHEMA_ID_LEN],
    kind: PhantomData<K>,
}

impl<K: Kind> PolicySet<K> {
    /// Decode an artifact; fails on one of the other kind, and on one with
    /// templates.
    pub fn from_bytes(bytes: &[u8]) -> Result<PolicySet<K>, ArtifactLoadError> {
        let set = decode_policy_set(&bytes.to_vec()).map_err(ArtifactLoadError::Artifact)?;
        if set.kind != K::CODE {
            return Err(ArtifactLoadError::WrongKind(set.kind));
        }
        if !set.links.templates.is_empty() {
            return Err(ArtifactLoadError::Templates);
        }
        // `decode_policy_set` checked that the artifact holds the schema id
        let at = cedarx_kernel::artifact::SCHEMA_ID_AT;
        let mut schema_id = [0; cedarx_kernel::schema::SCHEMA_ID_LEN];
        schema_id.copy_from_slice(&bytes[at..at + cedarx_kernel::schema::SCHEMA_ID_LEN]);
        Ok(PolicySet {
            set,
            schema_id,
            kind: PhantomData,
        })
    }

    /// The decoded artifact.
    pub fn kernel_set(&self) -> &KPolicySet {
        &self.set
    }

    /// The schema id in the artifact's header: the SHA-256 of the tables of the schema it was
    /// compiled against, or zeros if it has none.
    pub fn schema_id(&self) -> &[u8; cedarx_kernel::schema::SCHEMA_ID_LEN] {
        &self.schema_id
    }

    /// A guard of `run`, which `self` ran on `input`, as Cedar-like text. The unknowns are
    /// named `?0`, `?1`, in the order `input` made them; [`pretty::Pretty`] names them
    /// otherwise.
    pub fn guard_text<I>(&self, run: &Run<I>, input: &PInput<I>, leaf: &Leaf) -> String {
        let segs = Segs::new(input.segment(), &self.set.prog.lits, &run.wk);
        pretty::Pretty::new(&run.terms, segs, &[]).guard(leaf.guard)
    }

    /// The program.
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
    /// Run the decision program (one result slot, 1 for allow).
    pub fn decide<I: NewIndex>(&self, input: &PInput<I>) -> Run<I> {
        self.run(1, input)
    }
}

impl PolicySet<kind::FullProgram> {
    /// Run the full program (slot `i`: the status of policy `i`).
    pub fn full<I: NewIndex>(&self, input: &PInput<I>) -> Run<I> {
        self.run(self.set.ids.len(), input)
    }
}

/// The decision of a leaf of the decision program, if it is known: `true`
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

/// The decision of a run of the decision program, if every leaf has the
/// same known one.
pub fn run_decision<I>(run: &Run<I>) -> Option<bool> {
    let ls = run.leaves.as_ref()?;
    let d = leaf_decision(run, ls.first()?)?;
    ls.iter()
        .all(|l| leaf_decision(run, l) == Some(d))
        .then_some(d)
}
