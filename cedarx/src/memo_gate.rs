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

//! The expected number of memo hits in one run of a program: the estimate behind the gate of
//! the memos (`UncheckedPolicySet::memoized`, feature `turbo-memo`). Only speed depends on it.
//!
//! Every policy of a run sees the same principal and resource, so each instruction that looks up
//! the entity of one of them (an attribute, a tag or an `in` on the variable), after the first
//! for that variable, is answered by the memo, and so is each `in` against the same literal
//! entity after the first. The estimate is the number of such sites minus the number of
//! distinct targets, taken on the instructions a run executes.
//!
//! A program that starts with the action table (`jmpact`) runs only the section of the request's
//! action. The action is not known when the estimate is made, so it is the mean over the entries
//! of the table (and its default) of the hits in the instructions from the entry's target to the
//! jump to the end of the program. A program without the table is counted whole. The cost is
//! linear in the program: one walk, then a search of the sites for each distinct target.

use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, Ordering::Relaxed};

use cedarx_kernel::prog::NO_HEIGHT;

use crate::program::{Op, Program, Var};

/// The choice of the memos by measurement, for the stores that have hints (`HINTED_MIN` entities
/// up to `LARGE`). The first `PROBE_RUNS` runs of a set go through the memos and add up the lookups
/// that a slot answered (`Memo::hits`); then the set keeps the memos if those runs averaged at least
/// `MIN_HITS_PER_RUN` hits, and goes back to the hints if not. The static estimate of
/// [`expected_hits`] does not separate the sets on these stores: it counts the sites of the program,
/// and a run executes few of them. Only speed depends on the choice. The counters are relaxed
/// atomics: a thread may see the choice a few runs late, and runs that race may all count.
#[derive(Debug, Default)]
pub(crate) struct MemoProbe {
    mode: AtomicU8,
    runs: AtomicU32,
    hits: AtomicU64,
}

const PROBING: u8 = 0;
const KEEP: u8 = 1;
const DROP: u8 = 2;

impl MemoProbe {
    /// Runs that decide the choice.
    pub(crate) const PROBE_RUNS: u32 = 64;
    /// Hits per run from which the memos pay: the break-even of a synthetic set of H policies that
    /// each read `principal.dept` (one miss and H-1 hits per run) on stores of 64 to 224 entries,
    /// H = 4 (`cedarx/README.md`, the `turbo-memo` feature).
    pub(crate) const MIN_HITS_PER_RUN: u64 = 3;

    /// Should the next run on such a store use the memos (while probing, yes)?
    #[inline(always)]
    pub(crate) fn on(&self) -> bool {
        self.mode.load(Relaxed) != DROP
    }

    /// Count the hits of a run that used the memos, and decide after `PROBE_RUNS` runs.
    #[inline]
    pub(crate) fn record(&self, hits: u32) {
        if self.mode.load(Relaxed) != PROBING {
            return;
        }
        let total = self.hits.fetch_add(hits as u64, Relaxed) + hits as u64;
        if self.runs.fetch_add(1, Relaxed) + 1 == Self::PROBE_RUNS {
            let keep = total >= Self::MIN_HITS_PER_RUN * Self::PROBE_RUNS as u64;
            self.mode.store(if keep { KEEP } else { DROP }, Relaxed);
        }
    }

    /// Fix the choice, for a test.
    pub(crate) fn force(&self, on: bool) {
        self.mode.store(if on { KEEP } else { DROP }, Relaxed);
    }
}

impl Clone for MemoProbe {
    fn clone(&self) -> Self {
        MemoProbe {
            mode: AtomicU8::new(self.mode.load(Relaxed)),
            runs: AtomicU32::new(self.runs.load(Relaxed)),
            hits: AtomicU64::new(self.hits.load(Relaxed)),
        }
    }
}

/// What the abstract stack holds for a cell: the principal, the resource, the literal at an
/// address, or something else.
#[derive(Clone, Copy, PartialEq)]
enum Cell {
    Other,
    Principal,
    Resource,
    Uid(u32),
}

fn var_of(c: Cell) -> u8 {
    match c {
        Cell::Principal => 1,
        Cell::Resource => 2,
        _ => 0,
    }
}

/// The instructions of a program that look up the principal's or the resource's entity, by
/// position, and the instructions that end a section of the action table.
#[derive(Default)]
struct Sites {
    principal: Vec<u32>,
    resource: Vec<u32>,
    /// The `in` of a variable against a literal: position, variable, literal's address.
    against_literal: Vec<(u32, u8, u32)>,
    stops: Vec<u32>,
}

/// The sites of `p`, by one walk with an abstract stack of the cells loaded from a variable or a
/// literal. The stack height before each instruction is the program's, so the walk needs no stack
/// effects. `end` is the target of the jumps that end a section.
fn scan(p: &Program, end: Option<u32>) -> Sites {
    let mut out = Sites::default();
    let mut st: Vec<Cell> = Vec::new();
    for (i, op) in p.ops.iter().enumerate() {
        if matches!(op, Op::Jmp(x) if Some(*x) == end) || matches!(op, Op::Ret | Op::Halt) {
            out.stops.push(i as u32);
        }
        if p.heights[i] == NO_HEIGHT {
            continue;
        }
        st.resize(p.heights[i] as usize, Cell::Other);
        let top = |k: usize| {
            if st.len() > k {
                st[st.len() - 1 - k]
            } else {
                Cell::Other
            }
        };
        let var = match op {
            Op::GetAttr(..) | Op::HasAttr(_) | Op::HasAttrs(_) => var_of(top(0)),
            Op::GetTag | Op::HasTag => var_of(top(1)),
            Op::VarAttr(Var::Principal, ..) => 1,
            Op::VarAttr(Var::Resource, ..) => 2,
            Op::In => {
                let v = var_of(top(1));
                if let (Cell::Uid(a), true) = (top(0), v != 0) {
                    out.against_literal.push((i as u32, v, a));
                }
                v
            }
            _ => 0,
        };
        match var {
            1 => out.principal.push(i as u32),
            2 => out.resource.push(i as u32),
            _ => {}
        }
        match op {
            Op::LoadVar(Var::Principal) => st.push(Cell::Principal),
            Op::LoadVar(Var::Resource) => st.push(Cell::Resource),
            Op::PushRef(_, a) => st.push(Cell::Uid(*a)),
            _ => {
                if let Some(&h) = p.heights.get(i + 1)
                    && h != NO_HEIGHT
                {
                    st.resize(h as usize, Cell::Other);
                    if let Some(c) = st.last_mut() {
                        *c = Cell::Other;
                    }
                }
            }
        }
    }
    out
}

/// How many of the sorted positions `v` are in `from..=to`.
fn count(v: &[u32], from: u32, to: u32) -> usize {
    v.partition_point(|&x| x <= to) - v.partition_point(|&x| x < from)
}

/// The expected hits of the memo in a run of `p`: the sites of the principal and of the resource
/// minus one each (the first lookup of a variable misses), plus the `in` sites against a literal
/// minus the distinct literals of the program.
pub(crate) fn expected_hits(p: &Program) -> f32 {
    // `find_principal` and `find_resource` hold when the program reads an entity and loads the
    // variable; without either there is no lookup of the principal or the resource.
    if !(p.find_principal || p.find_resource) {
        return 0.0;
    }
    let table = match p.ops.first() {
        Some(Op::JmpAct(table, default)) => Some((table, *default)),
        _ => None,
    };
    // The end of the program: the largest target of an unconditional jump. A section ends at the
    // jump to it.
    let end = table.as_ref().map(|_| {
        p.ops
            .iter()
            .filter_map(|o| if let Op::Jmp(t) = o { Some(*t) } else { None })
            .max()
            .unwrap_or(0)
    });
    let sites = scan(p, end);
    let mut literals: Vec<(u8, u32)> = sites.against_literal.iter().map(|s| (s.1, s.2)).collect();
    literals.sort_unstable();
    literals.dedup();
    let hits = |from: u32, to: u32| {
        let (np, nr) = (
            count(&sites.principal, from, to),
            count(&sites.resource, from, to),
        );
        let na = sites.against_literal.partition_point(|s| s.0 <= to)
            - sites.against_literal.partition_point(|s| s.0 < from);
        np.saturating_sub(1) + nr.saturating_sub(1) + na.saturating_sub(literals.len())
    };
    let Some((table, default)) = table else {
        return hits(0, u32::MAX) as f32;
    };
    let mut targets: Vec<u32> = table.iter().map(|e| e.1).collect();
    targets.push(default);
    targets.sort_unstable();
    // Each distinct target once, weighted by the number of entries that go to it.
    let mut total = 0usize;
    let mut i = 0;
    while i < targets.len() {
        let t = targets[i];
        let mut j = i;
        while j < targets.len() && targets[j] == t {
            j += 1;
        }
        let to = sites
            .stops
            .get(sites.stops.partition_point(|&s| s < t))
            .copied()
            .unwrap_or(u32::MAX);
        total += (j - i) * hits(t, to);
        i = j;
    }
    total as f32 / targets.len() as f32
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The probe keeps the memos after `PROBE_RUNS` runs of 3 hits and drops them after runs of 2,
    /// and counts nothing once it has decided.
    #[test]
    fn probe_decides_after_its_runs() {
        let keep = MemoProbe::default();
        let drop = MemoProbe::default();
        for i in 0..MemoProbe::PROBE_RUNS {
            assert!(keep.on() && drop.on(), "run {i}");
            keep.record(3);
            drop.record(2);
        }
        assert!(keep.on());
        assert!(!drop.on());
        keep.record(0);
        drop.record(100);
        assert!(keep.on());
        assert!(!drop.on());
    }

    /// A clone has the state of the original, and `force` fixes the choice.
    #[test]
    fn probe_clone_and_force() {
        let p = MemoProbe::default();
        p.force(false);
        assert!(!p.clone().on());
        p.force(true);
        assert!(p.clone().on());
    }

    fn prog(ops: Vec<Op>, heights: Vec<u32>) -> Program {
        Program {
            ops,
            lits: Vec::new(),
            heights,
            cap: 4,
            find_principal: true,
            find_resource: true,
        }
    }

    fn attr() -> Op {
        Op::GetAttr(b"a".to_vec(), u32::MAX)
    }

    /// Two attribute reads of the principal and one of the resource: three sites, two targets.
    #[test]
    fn whole_program_counts_sites_minus_targets() {
        let ops = vec![
            Op::LoadVar(Var::Principal),
            attr(),
            Op::SetRes(0),
            Op::LoadVar(Var::Principal),
            attr(),
            Op::SetRes(1),
            Op::LoadVar(Var::Resource),
            attr(),
            Op::SetRes(2),
            Op::Halt,
        ];
        let h = vec![0, 1, 1, 0, 1, 1, 0, 1, 1, 0];
        assert_eq!(expected_hits(&prog(ops, h)), 1.0);
    }

    /// An attribute read of a record that is not a variable is no site.
    #[test]
    fn other_cells_are_no_sites() {
        let ops = vec![
            Op::LoadVar(Var::Context),
            attr(),
            Op::SetRes(0),
            Op::LoadVar(Var::Action),
            attr(),
            Op::SetRes(1),
            Op::Halt,
        ];
        let h = vec![0, 1, 1, 0, 1, 1, 0];
        assert_eq!(expected_hits(&prog(ops, h)), 0.0);
    }

    /// `in` of the principal against the same literal twice: two entity sites on one target and
    /// two ancestor sites on one key, so two hits.
    #[test]
    fn in_against_a_literal_counts_both_lookups() {
        let ops = vec![
            Op::LoadVar(Var::Principal),
            Op::PushRef(3, 7),
            Op::In,
            Op::SetRes(0),
            Op::LoadVar(Var::Principal),
            Op::PushRef(3, 7),
            Op::In,
            Op::SetRes(1),
            Op::Halt,
        ];
        let h = vec![0, 1, 2, 1, 0, 1, 2, 1, 0];
        assert_eq!(expected_hits(&prog(ops, h)), 2.0);
    }

    /// With an action table, the mean over the entries and the default of the hits in each
    /// section: sections of 1, 0 and 0 hits.
    #[test]
    fn action_table_averages_the_sections() {
        let ops = vec![
            Op::JmpAct(vec![(0, 1, 0), (1, 8, 0)], 8),
            // section of the first entry: two reads of the principal
            Op::LoadVar(Var::Principal),
            attr(),
            Op::SetRes(0),
            Op::LoadVar(Var::Principal),
            attr(),
            Op::SetRes(1),
            Op::Jmp(11),
            // the second entry and the default: one read of the resource
            Op::LoadVar(Var::Resource),
            attr(),
            Op::SetRes(0),
            Op::Halt,
        ];
        let h = vec![0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0];
        let e = expected_hits(&prog(ops, h));
        assert!((e - 1.0 / 3.0).abs() < 1e-6, "{e}");
    }
}
