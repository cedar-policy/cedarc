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

//! The VM: per-thread scratch buffers around the kernel's loop
//! (`cedarx_kernel::exec`, which documents how its semantics relates to
//! `go` in `spec/CedarxSpec/Exec/VM.lean`).

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use cedarx_kernel::{Vars, exec, exec_prog};

pub use cedarx_kernel::{Cell, Outcome, VmFailure};

use crate::program::{CedarError, Program};
use crate::request::PackedRequest;
use crate::store::{HintTable, UncheckedStore};

/// The result of one policy: Cedar's two outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyResult {
    Bool(bool),
    Error(CedarError),
}

/// Scratch state of the VM, reused across runs. A `Vm` is cheap to create but
/// keeps its buffers' capacity, so a thread that evaluates many requests
/// should keep one. It is `Send`, not shared: use one per thread.
#[derive(Default, Debug)]
pub struct Vm {
    pub(crate) work: Vec<u8>,
    pub(crate) stack: Vec<Cell>,
    pub(crate) refs: Vec<u32>,
    pub(crate) fields: Vec<(u32, u32)>,
    /// The result slots of the last program run.
    pub(crate) res: Vec<u8>,
    /// The result slot of the last template block run (`is_authorized` and
    /// `decide` on a set with templates).
    pub(crate) tres: Vec<u8>,
    /// The permits or the forbids of the last response that were not its
    /// determining policies, kept for their capacity.
    pub(crate) spare: Vec<u32>,
    /// The hints for the entity lookups of the runs ([`crate::store::Hinted`]).
    pub(crate) hints: HintTable,
    /// The memos of the entity and ancestor lookups of the runs
    /// ([`crate::store::Memoized`]).
    #[cfg(feature = "turbo-memo")]
    pub(crate) memo: cedarx_kernel::turbo::memo::Memo,
    /// The permits, forbids and errors of one program of a
    /// [`crate::UncheckedMultiPolicySet`], before they are appended, offset, to the
    /// response (`cedarx_kernel::is_authorized_many`). Empty unless a
    /// `UncheckedMultiPolicySet` ran on this `Vm`.
    pub(crate) mpermits: Vec<u32>,
    pub(crate) mforbids: Vec<u32>,
    pub(crate) merroring: Vec<(u32, CedarError)>,
    /// The scratch of the overlay path (`*_with_entities`), empty until one runs.
    #[cfg(feature = "overlay")]
    pub(crate) ov: crate::overlay::OvState,
}

pub(crate) fn vars(req: &PackedRequest) -> Vars {
    Vars {
        principal: req.principal,
        action: req.action,
        resource: req.resource,
        context: req.context,
    }
}

impl Vm {
    pub fn new() -> Self {
        Self::default()
    }

    /// Run `prog` on `req` and `store`.
    pub fn run(
        &mut self,
        prog: &Program,
        req: &PackedRequest,
        store: &UncheckedStore,
    ) -> Result<Outcome, VmFailure> {
        exec(
            prog,
            &store.arena.data,
            &req.arena.data,
            &mut self.work,
            &mut self.stack,
            &mut self.refs,
            &mut self.fields,
            &vars(req),
            store,
        )
    }

    /// Run a program with `nres` result slots on `req` and `store`; the slots
    /// are then in `self.res` ([`cedarx_kernel::exec_prog`]).
    pub fn run_prog(
        &mut self,
        prog: &Program,
        nres: usize,
        req: &PackedRequest,
        store: &UncheckedStore,
    ) -> Result<(), VmFailure> {
        exec_prog(
            prog,
            nres,
            &store.arena.data,
            &req.arena.data,
            &mut self.work,
            &mut self.stack,
            &mut self.refs,
            &mut self.fields,
            &vars(req),
            store,
            &mut self.res,
        )
    }

    /// The result slots of the last program run.
    pub fn slots(&self) -> &[u8] {
        &self.res
    }
}

#[cfg(test)]
mod tests {
    use cedarx_kernel::ext::*;
    use cedarx_kernel::prog::PatElem;

    fn pat(s: &str) -> Vec<PatElem> {
        s.chars()
            .map(|c| {
                if c == '*' {
                    PatElem::Star
                } else {
                    PatElem::Char(c as u32)
                }
            })
            .collect()
    }

    #[test]
    fn like() {
        for (t, p, r) in [
            ("", "", true),
            ("", "*", true),
            ("a", "", false),
            ("abc", "a*c", true),
            ("abc", "a*b", false),
            ("abcbc", "*bc", true),
            ("aXbXc", "a*b*c", true),
            ("ab", "a**b", true),
            ("éé", "*é", true),
            ("éx", "é?", false),
            ("mississippi", "m*iss*ppi", true),
            ("mississippi", "m*iss*ppx", false),
        ] {
            let s = t.as_bytes().to_vec();
            assert_eq!(wildcard(&s, 0, s.len(), &pat(p)), r, "{t:?} like {p:?}");
        }
    }

    #[test]
    fn dates() {
        assert_eq!(time_of_day(-1), MS_PER_DAY - 1);
        assert_eq!(date_floor(-1), Some(-MS_PER_DAY));
        assert_eq!(date_floor(MS_PER_DAY + 5), Some(MS_PER_DAY));
        assert_eq!(date_floor(i64::MIN), None);
    }

    #[test]
    fn ip_ranges() {
        let v4 = |a: u32, p: u8| (false, p, 0u64, a as u64);
        assert!(ip_in_range(v4(0x0A00_0001, 32), v4(0x0A00_0000, 8)));
        assert!(!ip_in_range(v4(0x0B00_0001, 32), v4(0x0A00_0000, 8)));
        assert!(ip_in_range(v4(0x0A01_0000, 16), v4(0x0A00_0000, 8)));
        assert!(!ip_in_range(v4(0x0A00_0000, 8), v4(0x0A01_0000, 16)));
        assert!(ip_is_loopback(v4(0x7F00_0001, 32)));
        assert!(ip_is_multicast(v4(0xE000_0001, 32)));
        assert!(ip_is_loopback((true, 128, 0, 1)));
        assert!(!ip_in_range((true, 128, 0, 1), v4(0, 0)));
    }
}
