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

//! The dispatch tree, its lowering, `indexTree`, `splitTree` and the schedule, on
//! hand-built items and environments, with test instances of `Lower`, `Split` and `Phase`.

use cedarc_kernel::err::CompileErr;
use cedarc_kernel::ir::Code;
use cedarc_kernel::irhelp::{pin_vars, split_vars};
use cedarc_kernel::schedule::*;
use cedarc_kernel::tree::*;
use cedarc_kernel::types::*;
use std::cell::RefCell;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn name(x: &str) -> Name {
    Name {
        id: Rc::new(s(x)),
        path: Rc::new(Vec::new()),
    }
}

fn uid(ty: &str, eid: &str) -> Uid {
    Uid {
        ty: name(ty),
        eid: Rc::new(s(eid)),
    }
}

fn env(p: &str, a: &str, r: &str) -> Env {
    Env {
        ets: Rc::new(Vec::new()),
        acts: Rc::new(Vec::new()),
        reqty: Rc::new(RequestType {
            principal: name(p),
            action: uid("Action", a),
            resource: name(r),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn policy(e: Effect, ps: Scope, rs: Scope) -> Policy {
    Policy {
        id: s("p"),
        effect: e,
        principal_scope: ps,
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: rs,
        condition: Vec::new(),
    }
}

fn item(pos: usize, e: Effect, ps: Scope) -> Item {
    Item {
        pos,
        policy: Rc::new(policy(e, ps, Scope::Any)),
        typing: Rc::new(MTypedExpr::Lit(Prim::Bool(true), Vec::new())),
    }
}

fn permit(pos: usize) -> Item {
    item(pos, Effect::Permit, Scope::Any)
}

fn leaf(items: Vec<Item>) -> Tree {
    Tree::Leaf(Vec::new(), items)
}

fn positions(l: &[Item]) -> Vec<usize> {
    l.iter().map(|it| it.pos).collect()
}

fn leaves(t: &Tree) -> Vec<Vec<usize>> {
    leaf_items_into(t, Vec::new())
        .iter()
        .map(|l| positions(l))
        .collect()
}

fn eid(u: &Uid) -> String {
    String::from_utf8(u.eid.to_vec()).unwrap()
}

/// A rendering of a code, to compare codes in tests.
fn show(c: &Code) -> String {
    match c {
        Code::UidIn(v, u, t, e) => {
            let us: Vec<String> = u.iter().map(eid).collect();
            format!(
                "uidIn {} [{}] ({}) ({})",
                var(v),
                us.join(","),
                show(t),
                show(e)
            )
        }
        Code::TypeIs(v, n, t, e) => {
            format!(
                "typeIs {} {} ({}) ({})",
                var(v),
                String::from_utf8(n.id.to_vec()).unwrap(),
                show(t),
                show(e)
            )
        }
        Code::SetRes(k) => format!("setRes {k}"),
        Code::SetErr(k) => format!("setErr {k}"),
        Code::Seq(a, b) => format!("seq ({}) ({})", show(a), show(b)),
        Code::Halt => "halt".into(),
        Code::Skip => "skip".into(),
        _ => "other".into(),
    }
}

fn var(v: &RequestVar) -> &'static str {
    match v {
        RequestVar::Principal => "p",
        RequestVar::Action => "a",
        RequestVar::Resource => "r",
        RequestVar::Context => "c",
    }
}

/// `code` is `setRes` of the position, `codeIn us` is `setErr` of it.
struct Blocks;

impl Lower for Blocks {
    fn code_in(&self, _us: &Vec<Uid>, it: &Item) -> Result<Code, CompileErr> {
        Ok(Code::SetErr(it.pos))
    }
    fn code(&self, it: &Item) -> Result<Code, CompileErr> {
        Ok(Code::SetRes(it.pos))
    }
}

/// `seq (action [[a] => [0, 1], [b] => typeIs p [User => [2], Group => []]])
///   (seq (uid r [d => [3]] [4]) halt)`.
fn sample() -> Tree {
    Tree::Seq(
        Box::new(Tree::Action(vec![
            (vec![uid("Action", "a")], leaf(vec![permit(0), permit(1)])),
            (
                vec![uid("Action", "b")],
                Tree::TypeIs(
                    RequestVar::Principal,
                    vec![
                        (name("User"), leaf(vec![permit(2)])),
                        (name("Group"), leaf(vec![])),
                    ],
                ),
            ),
        ])),
        Box::new(Tree::Seq(
            Box::new(Tree::Uid(
                RequestVar::Resource,
                vec![(uid("Doc", "d"), leaf(vec![permit(3)]))],
                Box::new(leaf(vec![permit(4)])),
            )),
            Box::new(Tree::Halt),
        )),
    )
}

#[test]
fn positions_from_k() {
    let pm = |e| {
        (
            policy(e, Scope::Any, Scope::Any),
            MTypedExpr::Lit(Prim::Bool(true), Vec::new()),
        )
    };
    let ps = vec![pm(Effect::Permit), pm(Effect::Forbid)];
    let its = index(3, vec![pm(Effect::Permit), pm(Effect::Forbid)])
        .ok()
        .unwrap();
    assert_eq!(positions(&its), vec![3, 4]);
    assert!(index(5, vec![]).ok().unwrap().is_empty());
    // The last position is `usize::MAX`; one more does not fit.
    assert_eq!(
        positions(&index(usize::MAX, vec![pm(Effect::Permit)]).ok().unwrap()),
        vec![usize::MAX]
    );
    assert!(index(usize::MAX, ps).is_err());
}

#[test]
fn lower() {
    let t = sample();
    assert_eq!(
        show(&lower_tree(&Blocks, None, &t).ok().unwrap()),
        "seq (uidIn a [a] (seq (setErr 0) (seq (setErr 1) (skip))) \
         (typeIs p User (seq (setErr 2) (skip)) (skip))) \
         (seq (seq (seq (setRes 4) (skip)) (uidIn r [d] (seq (setRes 3) (skip)) (skip))) (halt))"
    );
    assert_eq!(
        leaves(&t),
        vec![vec![0, 1], vec![2], vec![], vec![4], vec![3]]
    );
    assert!(leaf_items_into(&Tree::Halt, Vec::new()).is_empty());
}

#[test]
fn schedule_keeps_tree() {
    let t = sample();
    let u = schedule(sample());
    assert_eq!(leaves(&u), leaves(&t));
    assert_eq!(
        show(&lower_tree(&Blocks, None, &u).ok().unwrap()),
        show(&lower_tree(&Blocks, None, &t).ok().unwrap())
    );
}

#[test]
fn index_pinned() {
    let envs = vec![env("User", "read", "Doc")];
    let pin = |k: usize, u: &str| item(k, Effect::Permit, Scope::Eq(uid("User", u)));
    // Eight items pinned to two principals, four each, and one unpinned.
    let mut l: Vec<Item> = (0..8)
        .map(|k| pin(k, if k % 2 == 0 { "x" } else { "y" }))
        .collect();
    l.push(permit(8));
    let t = index_tree(&envs, &pin_vars(), 0, &l).ok().unwrap();
    match &t {
        Tree::Uid(RequestVar::Principal, gs, rest) => {
            let us: Vec<String> = gs.iter().map(|g| eid(&g.0)).collect();
            assert_eq!(us, vec!["x", "y"]);
            // No resource is pinned, so the rest is a leaf.
            assert!(matches!(**rest, Tree::Leaf(_, _)));
        }
        _ => panic!("expected a uid node"),
    }
    assert_eq!(
        leaves(&t),
        vec![vec![8], vec![0, 2, 4, 6], vec![1, 3, 5, 7]]
    );
    // Seven pinned items do not pay: one leaf with all of them.
    let t = index_tree(&envs, &pin_vars(), 0, &clone_items(&l).split_off(1))
        .ok()
        .unwrap();
    assert!(matches!(t, Tree::Leaf(_, _)));
    assert_eq!(leaves(&t), vec![(1..9).collect::<Vec<_>>()]);
}

/// `base` is a leaf, `refine` drops an item scoped to another principal type than the
/// group's, `pays` is `self.pays`; `keeps` records the `keep` of each call of `refine`.
struct Split1 {
    pays: bool,
    keeps: RefCell<Vec<Vec<bool>>>,
}

impl Split for Split1 {
    fn base(&self, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
        Ok(Tree::Leaf(
            cedarc_kernel::irhelp::clone_envs(envs),
            clone_items(l),
        ))
    }
    fn refine(
        &self,
        keep: &Vec<bool>,
        genvs: &Vec<Env>,
        it: &Item,
    ) -> Result<Option<Item>, CompileErr> {
        self.keeps.borrow_mut().push(keep.clone());
        match &it.policy.principal_scope {
            Scope::Is(t) if t.id != genvs[0].reqty.principal.id => Ok(None),
            _ => Ok(Some(clone_item(it))),
        }
    }
    fn pays(&self, _l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
        assert_eq!(grp.len(), 2);
        Ok(self.pays)
    }
}

#[test]
fn split() {
    let envs = vec![env("User", "read", "Doc"), env("Admin", "read", "Doc")];
    let l = vec![
        permit(0),
        item(1, Effect::Permit, Scope::Is(name("Admin"))),
        permit(2),
    ];
    let sp = Split1 {
        pays: true,
        keeps: RefCell::new(Vec::new()),
    };
    let t = split_tree(&sp, &split_vars(), 0, &envs, &l).ok().unwrap();
    match &t {
        Tree::TypeIs(RequestVar::Principal, cs) => {
            let ns: Vec<String> = cs
                .iter()
                .map(|c| String::from_utf8(c.0.id.to_vec()).unwrap())
                .collect();
            assert_eq!(ns, vec!["User", "Admin"]);
            // The resource has one type: no split under the principal's.
            for c in cs {
                match &c.1 {
                    Tree::Leaf(genvs, _) => assert_eq!(genvs.len(), 1),
                    _ => panic!("expected a leaf"),
                }
            }
        }
        _ => panic!("expected a typeIs node"),
    }
    assert_eq!(leaves(&t), vec![vec![0, 2], vec![0, 1, 2]]);
    let keeps = sp.keeps.borrow();
    assert_eq!(keeps.len(), 6);
    assert_eq!(keeps[0], vec![true, false]);
    assert_eq!(keeps[3], vec![false, true]);
    // Not paying: the base of all the environments.
    let sp = Split1 {
        pays: false,
        keeps: RefCell::new(Vec::new()),
    };
    let t = split_tree(&sp, &split_vars(), 0, &envs, &l).ok().unwrap();
    match &t {
        Tree::Leaf(e, _) => assert_eq!(e.len(), 2),
        _ => panic!("expected a leaf"),
    }
    assert_eq!(leaves(&t), vec![vec![0, 1, 2]]);
}

/// `allow` is the effect; `stops` holds of the positions in `self.0`.
struct Phase1(Vec<usize>);

impl Phase for Phase1 {
    fn allow(&self, it: &Item) -> bool {
        matches!(it.policy.effect, Effect::Permit)
    }
    fn stops(&self, it: &Item) -> bool {
        self.0.contains(&it.pos)
    }
}

#[test]
fn run_phases() {
    let forbid = |k| item(k, Effect::Forbid, Scope::Any);
    let l = vec![forbid(0), permit(1), permit(2), forbid(3), forbid(4)];
    let p = Phase1(vec![1, 3]);
    assert_eq!(positions(&run_forbids(&p, &l)), vec![0, 3]);
    assert_eq!(positions(&run_permits(&p, &l)), vec![1]);
    assert_eq!(positions(&cut(&Phase1(vec![]), &l)), vec![0, 1, 2, 3, 4]);
    assert!(cut(&p, &vec![]).is_empty());
}
