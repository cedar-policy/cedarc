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

//! cedarz against cedarx on the fixtures (`fixture::fixture_dirs`: `../benches` and the use
//! cases of cedar-examples, those of `cedarx-integration/tests/differential.rs`), as `spec/Cli/CedarzSpec.lean` tests the
//! Lean VM:
//!
//! - trial 0 runs cedarz on the concrete input, which must give one leaf,
//!   whose guard is `true` and whose result slots are cedarx's;
//! - each other trial runs it on a partial input made from the concrete one
//!   by replacing parts with unknowns, each with probability `P` percent, and
//!   checks the invariant of docs/symbolic-vm-design.md §10 on the concrete
//!   input: some leaf's guard is true, and the result slots of every such
//!   leaf evaluate to cedarx's;
//! - every run is made twice, on the kernel with `FastIndex` (F, what the API
//!   runs) and with `SimpleIndex` (M, what the Lean proofs check), and the two
//!   must give the same leaves, id for id (docs/symbolic-vm-design.md §12.3).
//!
//! `CEDARZ_REQUESTS` (default 40) bounds the requests per fixture,
//! `CEDARZ_TRIALS` (default 4) is the number of partial inputs per request,
//! `CEDARZ_P` (default 30) the probability.

use cedarx_integration::fixture;
mod common;

use cedarx::{Vm, cedar};
use cedarx_kernel::exec::{addr_of, cbool};
use cedarx_kernel::{Cell, TAG_REC};
use cedarz::{EX_UNKNOWN, FastIndex, PInput, Run, SimpleIndex, run_decision};

use common::{check_leaves, compile, same_runs};

type F = FastIndex;
type M = SimpleIndex;

fn env(name: &str, d: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(d)
}

/// `fixture::Rng`, and the probability `P` in percent.
struct Rng(fixture::Rng, usize);

impl Rng {
    fn coin(&mut self, p: usize) -> bool {
        self.0.below(100) < p
    }
    fn chance(&mut self) -> bool {
        self.coin(self.1)
    }
}

/// The holes' values, by hole number: `sigma.len() == input.holes`.
struct Punch<'a> {
    p: &'a mut PInput<F>,
    sigma: Vec<Cell>,
    g: &'a mut Rng,
}

impl Punch<'_> {
    fn hole(&mut self, c: Cell) -> u32 {
        self.sigma.push(c);
        self.p.hole()
    }

    /// A UID: a hole, a UID of known type, or the literal.
    fn uid(&mut self, t: u32) -> u32 {
        if !self.g.chance() {
            return t;
        }
        let c = self.p.cell(t).unwrap();
        if self.g.coin(50) {
            let ty = self.p.segs().uid_ty(addr_of(c));
            self.sigma.push(c);
            self.p.uidh_encoded(ty)
        } else {
            self.hole(c)
        }
    }

    /// A value: a hole, or for a record, a record of punched fields, or an
    /// open record with some fields left out.
    fn val(&mut self, t: u32) -> u32 {
        let c = self.p.cell(t).unwrap();
        if self.g.chance() {
            return self.hole(c);
        }
        if c.tag != TAG_REC {
            return t;
        }
        if self.g.chance() && self.g.coin(30) {
            return self.tree(c);
        }
        let open = self.g.chance();
        let mut changed = open;
        let mut fs = Vec::new();
        for (k, v) in self.p.segs().rec_fields(addr_of(c)) {
            if open && self.g.coin(50) {
                continue;
            }
            if self.g.chance() {
                fs.push((k, self.hole(v)));
                changed = true;
            } else {
                fs.push((k, self.p.lit(v)));
            }
        }
        if !changed {
            t
        } else if open {
            self.sigma.push(c);
            self.p.orec(fs)
        } else {
            self.p.rec_of(fs)
        }
    }

    /// A record as an `ite` over the records with and without some of its
    /// fields, and a field it does not have (`PInput::maybe_record`).
    fn tree(&mut self, c: Cell) -> u32 {
        let mut known = Vec::new();
        let mut maybe = Vec::new();
        let mut there = Vec::new();
        for (k, v) in self.p.segs().rec_fields(addr_of(c)) {
            let lv = self.p.lit(v);
            let t = self.val(lv);
            if maybe.len() < 3 && self.g.coin(40) {
                maybe.push((k, t));
                there.push(true);
            } else {
                known.push((k, t));
            }
        }
        let absent = self.hole(cbool(false));
        maybe.push((b"~absent".to_vec(), absent));
        there.push(false);
        let (t, _) = self.p.maybe_record(known, maybe);
        self.sigma.extend(there.into_iter().map(cbool));
        t
    }

    fn table(&mut self, kvs: Vec<(Vec<u8>, u32)>) -> (Vec<(Vec<u8>, u32)>, bool) {
        let open = self.g.chance();
        let mut out = Vec::new();
        for (k, t) in kvs {
            if open && self.g.coin(50) {
                continue;
            }
            out.push((k, self.val(t)));
        }
        (out, open)
    }

    fn input(&mut self) {
        let mut ents = self.p.store().ents.clone();
        ents.sort_by(|a, b| a.key.cmp(&b.key));
        let open = self.g.chance();
        self.p.store_mut().is_open = open;
        let mut kept = Vec::new();
        for mut e in ents {
            if open && self.g.coin(20) {
                continue;
            }
            if self.g.chance() {
                e.exists = EX_UNKNOWN;
            }
            (e.attrs, e.attrs_open) = self.table(std::mem::take(&mut e.attrs));
            (e.tags, e.tags_open) = self.table(std::mem::take(&mut e.tags));
            e.anc_open = self.g.chance();
            if e.anc_open {
                let g = &mut *self.g;
                e.ancestors.retain(|_| !g.coin(50));
            }
            kept.push(e);
        }
        self.p.set_entities(kept);
        let mut r = self.p.request();
        r.principal = self.uid(r.principal);
        r.action = self.uid(r.action);
        r.resource = self.uid(r.resource);
        r.context = self.val(r.context);
        *self.p.request_mut() = r;
    }
}

/// The slot of a result: 0 or 1 for a boolean, the error status otherwise.
#[derive(Default)]
struct Tally {
    runs: usize,
    leaves: usize,
    max_leaves: usize,
    decided: usize,
}

impl Tally {
    fn add(&mut self, run: &Run<F>, decided: bool) {
        let n = run.leaves.as_ref().map_or(0, Vec::len);
        self.runs += 1;
        self.leaves += n;
        self.max_leaves = self.max_leaves.max(n);
        self.decided += decided as usize;
    }
}

#[test]
fn differential() {
    let max_requests = env("CEDARZ_REQUESTS", 40);
    let trials = env("CEDARZ_TRIALS", 4);
    let p = env("CEDARZ_P", 30);
    let mut g = Rng(fixture::Rng(0x9E37_79B9_7F4A_7C15), p);
    let mut failures = Vec::new();
    for dir in fixture::fixture_dirs() {
        let f = fixture::load(&dir, max_requests);
        if f.policies.templates().next().is_some() {
            // cedarz does not run templates: its loader rejects the compiled policy set.
            let e = compile(&f.schema, &f.policies, &f.entities)
                .err()
                .unwrap_or_else(|| panic!("{}: cedarz accepts an artifact with templates", f.name));
            assert_eq!(e, "Templates", "{}", f.name);
            eprintln!(
                "{}: templates, rejected by cedarz (PolicySetLoadError::Templates)",
                f.name
            );
            continue;
        }
        let c = compile(&f.schema, &f.policies, &f.entities)
            .unwrap_or_else(|e| panic!("{}: {e}", f.name));
        // The schema facts hold of the stores that pass the checks of the
        // compiled schema.
        if !c.schema_ok {
            eprintln!(
                "{}: the store does not pass the compiled schema; no schema trials",
                f.name
            );
        }
        let mut vm = Vm::new();
        let (mut dec, mut full) = (Tally::default(), Tally::default());
        for req in &f.requests {
            let r = cedar::request(req).unwrap();
            let (want_dec, want_full) = c.slots(&mut vm, &r);
            for k in 0..=trials {
                let (mut input, conc) = PInput::<F>::concrete(&c.ents, &r).unwrap();
                let sigma = if k == 0 {
                    Vec::new()
                } else {
                    let mut pu = Punch {
                        p: &mut input,
                        sigma: Vec::new(),
                        g: &mut g,
                    };
                    pu.input();
                    pu.sigma
                };
                if c.schema_ok && k % 2 == 1 {
                    input.set_schema(&c.zdset, &c.cesc).unwrap();
                }
                assert_eq!(sigma.len(), input.holes() as usize);
                let rd = c.zdset.decide(&input);
                let rf = c.zset.full(&input);
                let input_m: PInput<M> = input.reindex();
                for (what, r) in [
                    ("decision", same_runs(&rd, &c.zdset.decide(&input_m))),
                    ("full", same_runs(&rf, &c.zset.full(&input_m))),
                ] {
                    if let Err(m) = r {
                        failures.push(format!("{} {req} trial {k} {what}: {m}", f.name));
                    }
                }
                for (what, run, li, want) in [
                    ("decision", &rd, &c.zdset.program().lits, &want_dec[..]),
                    ("full", &rf, &c.zset.program().lits, &want_full[..]),
                ] {
                    if let Err(m) = check_leaves(run, li, &input, &conc, &sigma, want) {
                        failures.push(format!("{} {req} trial {k} {what}: {m}", f.name));
                    }
                    if k == 0 && run.leaves.as_ref().map(Vec::len) != Some(1) {
                        failures.push(format!(
                            "{} {req} {what}: concrete input gives {:?} leaves",
                            f.name,
                            run.leaves.as_ref().map(Vec::len)
                        ));
                    }
                }
                dec.add(&rd, run_decision(&rd).is_some());
                full.add(&rf, false);
            }
        }
        let avg = |t: &Tally| t.leaves as f64 / t.runs.max(1) as f64;
        eprintln!(
            "{}: {} requests × {} trials; decision leaves avg {:.1} max {} decided {}/{}; full leaves avg {:.1} max {}",
            f.name,
            f.requests.len(),
            trials + 1,
            avg(&dec),
            dec.max_leaves,
            dec.decided,
            dec.runs,
            avg(&full),
            full.max_leaves
        );
    }
    for m in failures.iter().take(30) {
        eprintln!("MISMATCH {m}");
    }
    assert!(failures.is_empty(), "{} mismatches", failures.len());
}
