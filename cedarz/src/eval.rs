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

//! The value of a term on a concrete input (`Term.eval` in
//! `spec/CedarzSpec/Exec/Term.lean`), for testing the invariant of
//! docs/symbolic-vm-design.md §10: on a concrete input consistent with the
//! partial one, some leaf's guard is true, and every such leaf's outcome
//! evaluates to the outcome of the concrete run.

use std::collections::HashMap;

use cedarx_kernel::exec::{
    Stop, bool_res, cbool, ensure_ref, op_get_attr, op_has_attr, op_in, op_tag, push_rec,
};
use cedarx_kernel::{Cell, Entities, SEG_WORK, TAG_BOOL, TAG_REC, TAG_UID, pack_str, uid_key};
use cedarz_kernel::fold::{Folded, build_set, fold, of_cell, of_stop};
use cedarz_kernel::term::{Node, SOp, Terms};
use cedarz_kernel::vm::{Run, SOut};

use crate::term::{EMPTY, Segs};

/// An evaluator for the terms of one run. `sigma[n]` is the value of hole `n`; the values, and
/// the entities read by `ents`, are in `st`; `li` is the literal segment of the program, and `wk`
/// starts as the working arena of the run.
pub struct Eval<'a, I, E: Entities> {
    pub terms: &'a Terms<I>,
    pub st: &'a Vec<u8>,
    pub li: &'a Vec<u8>,
    pub wk: Vec<u8>,
    pub ents: &'a E,
    pub sigma: &'a [Cell],
    memo: HashMap<u32, Cell>,
    /// Set when building a record or a set filled the working arena. The value returned
    /// from then on is not meaningful.
    pub oom: bool,
}

/// Returns `true` if the cell `c` is the boolean `true`. Any other cell gives `false`.
///
/// In the Lean spec, it is `valBool`.
pub fn val_bool(c: Cell) -> bool {
    c.tag == TAG_BOOL && c.pay != 0
}

/// Returns the leaves of `run` whose guard holds on a concrete input, in order, each with the
/// values of its result slots (`None` if it does not end with `haltpg`). The leaves are evaluated
/// as the iterator is consumed; it ends early if the working arena fills. `None` if the run has
/// no leaves.
pub fn holding<'a, I, E: Entities>(
    run: &'a Run<I>,
    st: &'a Vec<u8>,
    li: &'a Vec<u8>,
    ents: &'a E,
    sigma: &'a [Cell],
) -> Option<impl Iterator<Item = (usize, Option<Vec<Cell>>)> + 'a> {
    let mut ev = Eval::new(&run.terms, st, li, &run.wk, ents, sigma);
    let ls = run.leaves.as_ref()?;
    let mut leaves = ls.iter().enumerate();
    Some(std::iter::from_fn(move || {
        loop {
            if ev.oom {
                return None;
            }
            let (i, l) = leaves.next()?;
            if !val_bool(ev.eval(l.guard)) {
                continue;
            }
            let res = match &l.out {
                SOut::Done(res) => Some(res.iter().map(|&t| ev.eval(t)).collect()),
                _ => None,
            };
            if ev.oom {
                return None;
            }
            return Some((i, res));
        }
    }))
}

fn bool_folded(r: Result<bool, Stop>) -> Folded {
    of_cell(bool_res(r))
}

impl<'a, I, E: Entities> Eval<'a, I, E> {
    pub fn new(
        terms: &'a Terms<I>,
        st: &'a Vec<u8>,
        li: &'a Vec<u8>,
        wk: &[u8],
        ents: &'a E,
        sigma: &'a [Cell],
    ) -> Self {
        Eval {
            terms,
            st,
            li,
            wk: wk.to_vec(),
            ents,
            sigma,
            memo: HashMap::new(),
            oom: false,
        }
    }

    fn hole(&self, n: u32) -> Cell {
        self.sigma.get(n as usize).copied().unwrap_or(cbool(false))
    }

    /// `evalOp es`: the operators that read the store with `ents`, the
    /// others with the kernel's `fold`.
    fn op(&mut self, o: &SOp, cs: &[Cell]) -> Folded {
        let (st, li, wk, es) = (self.st, self.li, &self.wk, self.ents);
        let rq = &EMPTY;
        match (o, cs) {
            (SOp::In, [a, b]) => bool_folded(op_in(st, rq, li, wk, es, *a, *b)),
            (SOp::HasTag, [a, b]) => of_cell(op_tag(st, rq, li, wk, es, *a, *b, false)),
            (SOp::GetTag, [a, b]) => of_cell(op_tag(st, rq, li, wk, es, *a, *b, true)),
            (SOp::GetAttr(n), [c]) => of_cell(op_get_attr(st, rq, li, wk, es, *c, n, u32::MAX)),
            (SOp::HasAttr(n), [c]) => bool_folded(op_has_attr(st, rq, li, wk, es, *c, n)),
            (SOp::Exists, [c]) if c.tag == TAG_UID => {
                let a = c.pay as u32;
                let s = Segs::new(st, li, wk).seg(a);
                let (k, n) = uid_key(s, cedarx_kernel::off(a));
                Folded::Val(cbool(es.entity(a, s, k, n).is_some()))
            }
            _ => fold(Segs::new(st, li, wk).mem(), wk, o, &cs.to_vec()),
        }
    }

    fn record(&mut self, fs: Vec<(Vec<u8>, Cell)>) -> Folded {
        let mut fs = fs;
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        fs.dedup_by(|a, b| a.0 == b.0);
        let mut kv = Vec::with_capacity(fs.len());
        for (k, v) in fs {
            let ka = match pack_str(&mut self.wk, SEG_WORK, &k) {
                Ok(a) => a,
                Err(_) => return Folded::Oom,
            };
            match ensure_ref(&mut self.wk, v) {
                Ok(va) => kv.push((ka, va)),
                Err(e) => return of_stop(e),
            }
        }
        of_cell(push_rec(&mut self.wk, &kv).map(|a| cedarx_kernel::exec::cref(TAG_REC, a)))
    }

    pub fn eval(&mut self, t: u32) -> Cell {
        if let Some(&c) = self.memo.get(&t) {
            return c;
        }
        let c = match self.terms.nodes[t as usize].clone() {
            Node::Lit(l) => l,
            Node::Hole(n) | Node::Uidh(n, _) | Node::Orec(n, _) => self.hole(n),
            Node::Record(fs) => {
                let fs: Vec<(Vec<u8>, Cell)> =
                    fs.into_iter().map(|(k, u)| (k, self.eval(u))).collect();
                match self.record(fs) {
                    Folded::Val(c) => c,
                    _ => {
                        self.oom = true;
                        cbool(false)
                    }
                }
            }
            Node::Set(ts) => {
                let cs: Vec<Cell> = ts.into_iter().map(|u| self.eval(u)).collect();
                let m = Segs::new(self.st, self.li, &EMPTY).mem();
                match build_set(m, &mut self.wk, &cs) {
                    Folded::Val(c) => c,
                    _ => {
                        self.oom = true;
                        cbool(false)
                    }
                }
            }
            Node::App(o, ts) => {
                let cs: Vec<Cell> = ts.into_iter().map(|u| self.eval(u)).collect();
                match self.op(&o, &cs) {
                    Folded::Val(c) => c,
                    _ => cbool(false),
                }
            }
            Node::Fails(o, ts, e) => {
                let cs: Vec<Cell> = ts.into_iter().map(|u| self.eval(u)).collect();
                match self.op(&o, &cs) {
                    Folded::Err(e2) => cbool(e2 == e),
                    _ => cbool(false),
                }
            }
            Node::Ite(c, a, b) => {
                if val_bool(self.eval(c)) {
                    self.eval(a)
                } else {
                    self.eval(b)
                }
            }
            Node::Not(a) => cbool(!val_bool(self.eval(a))),
            Node::And(a, b) => {
                let x = val_bool(self.eval(a));
                cbool(x && val_bool(self.eval(b)))
            }
            Node::Or(a, b) => {
                let x = val_bool(self.eval(a));
                cbool(x || val_bool(self.eval(b)))
            }
        };
        self.memo.insert(t, c);
        c
    }
}
