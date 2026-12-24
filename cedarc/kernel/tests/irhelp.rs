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

//! The IR helpers, the merge of equal classes and the action scopes, on hand-built
//! codes, environments and policies.

use cedarc_kernel::action_holds::*;
use cedarc_kernel::clone::clone_uid;
use cedarc_kernel::ir::Code;
use cedarc_kernel::irhelp::*;
use cedarc_kernel::simplify::*;
use cedarc_kernel::types::*;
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

fn act(a: &str) -> Uid {
    uid("Action", a)
}

fn env(p: &str, a: &str, r: &str) -> Env {
    Env {
        ets: Rc::new(Vec::new()),
        // `read` is a member of `all`.
        acts: Rc::new(vec![ActsEntry {
            uid: act("read"),
            entry: ActEntry {
                applies_to_principal: Vec::new(),
                applies_to_resource: Vec::new(),
                ancestors: vec![act("all")],
                context: Vec::new(),
            },
        }]),
        reqty: Rc::new(RequestType {
            principal: name(p),
            action: act(a),
            resource: name(r),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn policy(ps: Scope, a: ActionScope, rs: Scope) -> Policy {
    Policy {
        id: s("p"),
        effect: Effect::Permit,
        principal_scope: ps,
        action_scope: a,
        resource_scope: rs,
        condition: Vec::new(),
    }
}

/// A rendering of a code, to compare codes in tests.
fn show(c: &Code) -> String {
    let us = |us: &Vec<Uid>| {
        us.iter()
            .map(|u| String::from_utf8(u.eid.to_vec()).ok().unwrap())
            .collect::<Vec<_>>()
            .join(",")
    };
    match c {
        Code::Expr(_) => "expr".into(),
        Code::ActionEq(u) => format!("actionEq {}", us(&vec![clone_uid(u)])),
        Code::UidIn(v, u, t, e) => {
            format!("uidIn {} [{}] ({}) ({})", var(v), us(u), show(t), show(e))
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
        Code::Lit(b) => format!("lit {b}"),
        Code::Pick(d) => format!("pick {d}"),
        Code::SetRes(k) => format!("setRes {k}"),
        Code::SetErr(k) => format!("setErr {k}"),
        Code::Seq(a, b) => format!("seq ({}) ({})", show(a), show(b)),
        Code::Cond(a, b) => format!("cond ({}) ({})", show(a), show(b)),
        Code::Handle(a, b) => format!("handle ({}) ({})", show(a), show(b)),
        Code::Guard(_, t) => format!("guard ({})", show(t)),
        Code::Halt => "halt".into(),
        Code::Skip => "skip".into(),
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

#[test]
fn chains() {
    assert_eq!(show(&seqs(vec![])), "skip");
    assert_eq!(
        show(&seqs(vec![Code::SetRes(1), Code::SetRes(2)])),
        "seq (setRes 1) (seq (setRes 2) (skip))"
    );
    assert_eq!(show(&dispatch_in(vec![])), "halt");
    assert_eq!(
        show(&dispatch_in(vec![(vec![act("a")], Code::Lit(true))])),
        "lit true"
    );
    assert_eq!(
        show(&dispatch_in(vec![
            (vec![act("a"), act("b")], Code::Lit(true)),
            (vec![act("c")], Code::Lit(false)),
            (vec![act("d")], Code::Skip),
        ])),
        "uidIn a [a,b] (lit true) (uidIn a [c] (lit false) (skip))"
    );
    assert_eq!(
        show(&uid_chain(
            &RequestVar::Principal,
            vec![
                (uid("U", "x"), Code::SetRes(0)),
                (uid("U", "y"), Code::SetRes(1))
            ]
        )),
        "uidIn p [x] (setRes 0) (uidIn p [y] (setRes 1) (skip))"
    );
    assert_eq!(show(&type_chain(&RequestVar::Resource, vec![])), "halt");
    assert_eq!(
        show(&type_chain(
            &RequestVar::Resource,
            vec![
                (name("Doc"), Code::SetRes(0)),
                (name("Pic"), Code::SetRes(1))
            ]
        )),
        "typeIs r Doc (setRes 0) (setRes 1)"
    );
}

#[test]
fn pays() {
    let g = |u: &str, n: usize| (uid("U", u), vec![0u8; n]);
    // Fewer than eight items.
    assert!(!pays_pinned(&vec![g("a", 3), g("b", 4)]).ok().unwrap());
    // Eight items, each group leaves at least two to the others.
    assert!(pays_pinned(&vec![g("a", 4), g("b", 4)]).ok().unwrap());
    // One group has all but one.
    assert!(!pays_pinned(&vec![g("a", 8), g("b", 1)]).ok().unwrap());
    assert!(pays_pinned(&vec![g("a", 7), g("b", 2)]).ok().unwrap());
    assert_eq!(test_cost(0, 3).ok().unwrap(), 3);
    assert_eq!(test_cost(1, 3).ok().unwrap(), 6);
    assert_eq!(test_cost(2, 3).ok().unwrap(), 6);
    assert_eq!(test_cost(5, 0).ok().unwrap(), 0);
}

struct ByNum;

impl Class<usize, (char, usize)> for ByNum {
    fn key_eq(&self, a: &usize, b: &usize) -> bool {
        a == b
    }
    fn dup_key(&self, k: &usize) -> usize {
        *k
    }
    fn dup(&self, x: &(char, usize)) -> (char, usize) {
        *x
    }
}

struct Len;

impl SizeOf<(usize, Vec<(char, usize)>)> for Len {
    fn size(&self, x: &(usize, Vec<(char, usize)>)) -> usize {
        x.1.len()
    }
    fn dup(&self, x: &(usize, Vec<(char, usize)>)) -> (usize, Vec<(char, usize)>) {
        (x.0, x.1.clone())
    }
}

#[test]
fn classes() {
    let xs = vec![('a', 1), ('b', 2), ('c', 1), ('d', 3), ('e', 2), ('f', 2)];
    let keys: Vec<usize> = xs.iter().map(|x| x.1).collect();
    let gs = group_by_key(&ByNum, &keys, &xs);
    let r: Vec<(usize, String)> = gs
        .iter()
        .map(|g| (g.0, g.1.iter().map(|x| x.0).collect()))
        .collect();
    assert_eq!(
        r,
        vec![(1, "ac".into()), (2, "bef".into()), (3, "d".into())]
    );
    let l = largest_last(&Len, &gs);
    assert_eq!(l.iter().map(|g| g.0).collect::<Vec<_>>(), vec![1, 3, 2]);
    // Ties: the last group of the largest size ends last.
    let ys = vec![('a', 1), ('b', 2), ('c', 1), ('d', 2)];
    let ks: Vec<usize> = ys.iter().map(|x| x.1).collect();
    let l = largest_last(&Len, &group_by_key(&ByNum, &ks, &ys));
    assert_eq!(l.iter().map(|g| g.0).collect::<Vec<_>>(), vec![1, 2]);
    assert_eq!(largest_last(&Len, &vec![]).len(), 0);
}

impl Class<Uid, char> for ByNum {
    fn key_eq(&self, a: &Uid, b: &Uid) -> bool {
        cedarc_kernel::eq::uid_eq(a, b)
    }
    fn dup_key(&self, k: &Uid) -> Uid {
        clone_uid(k)
    }
    fn dup(&self, x: &char) -> char {
        *x
    }
}

#[test]
fn pinned() {
    let ps = vec![
        policy(
            Scope::Eq(uid("U", "x")),
            ActionScope::ActionScope(Scope::Any),
            Scope::Any,
        ),
        policy(
            Scope::Any,
            ActionScope::ActionScope(Scope::Any),
            Scope::Eq(uid("D", "d")),
        ),
        policy(
            Scope::Eq(uid("U", "y")),
            ActionScope::ActionScope(Scope::Any),
            Scope::Any,
        ),
        policy(
            Scope::Eq(uid("U", "x")),
            ActionScope::ActionScope(Scope::Any),
            Scope::Any,
        ),
    ];
    let keys: Vec<Option<Uid>> = ps
        .iter()
        .map(|p| pin_of(&RequestVar::Principal, p))
        .collect();
    assert!(keys[1].is_none());
    assert_eq!(
        pin_of(&RequestVar::Resource, &ps[1]).unwrap().eid,
        Rc::new(s("d"))
    );
    let gs = pinned_groups(&ByNum, &keys, &vec!['0', '1', '2', '3']);
    let r: Vec<(Vec<u8>, String)> = gs
        .iter()
        .map(|g| (g.0.eid.to_vec(), g.1.iter().collect()))
        .collect();
    assert_eq!(r, vec![(s("x"), "03".into()), (s("y"), "2".into())]);
}

#[test]
fn environments() {
    let envs = vec![
        env("User", "read", "Doc"),
        env("Admin", "read", "Doc"),
        env("User", "write", "Doc"),
        env("Admin", "write", "Pic"),
        env("Admin", "read", "Pic"),
    ];
    let ids = |es: &Vec<Env>| {
        es.iter()
            .map(|e| {
                String::from_utf8(e.reqty.principal.id.to_vec()).unwrap()
                    + "/"
                    + &String::from_utf8(e.reqty.action.eid.to_vec()).ok().unwrap()
            })
            .collect::<Vec<_>>()
    };
    let acts = env_actions(&envs);
    assert_eq!(
        acts.iter().map(|u| u.eid.to_vec()).collect::<Vec<_>>(),
        vec![s("read"), s("write")]
    );
    assert_eq!(
        ids(&envs_of(&envs, &vec![act("write")])),
        vec!["User/write", "Admin/write"]
    );
    let gs = groups_of(&RequestVar::Principal, &envs);
    assert_eq!(
        gs.iter().map(|g| g.0.id.to_vec()).collect::<Vec<_>>(),
        vec![s("User"), s("Admin")]
    );
    assert_eq!(
        ids(&gs[1].1),
        vec!["Admin/read", "Admin/write", "Admin/read"]
    );
    let gs = groups_of(&RequestVar::Resource, &envs);
    assert_eq!(
        gs.iter().map(|g| g.0.id.to_vec()).collect::<Vec<_>>(),
        vec![s("Pic"), s("Doc")]
    );
    assert_eq!(
        var_type(&RequestVar::Context, &envs[3]).id.to_vec(),
        s("Pic")
    );
    assert_eq!(*var_type(&RequestVar::Action, &envs[3]).id, s("Action"));
}

#[test]
fn action_scopes() {
    let e = env("User", "read", "Doc");
    let a = act("read");
    assert!(scope_holds(&e.acts, &a, &Scope::Any));
    assert!(scope_holds(&e.acts, &a, &Scope::Eq(act("read"))));
    assert!(!scope_holds(&e.acts, &a, &Scope::Eq(act("all"))));
    assert!(scope_holds(&e.acts, &a, &Scope::Mem(act("all"))));
    assert!(scope_holds(&e.acts, &a, &Scope::Is(name("Action"))));
    assert!(!scope_holds(
        &e.acts,
        &a,
        &Scope::IsMem(name("Other"), act("all"))
    ));
    assert!(action_holds(
        &e.acts,
        &a,
        &ActionScope::ActionInAny(vec![act("x"), act("all")])
    ));
    assert!(!action_holds(
        &e.acts,
        &act("write"),
        &ActionScope::ActionInAny(vec![act("all")])
    ));
    let envs = vec![env("User", "read", "Doc"), env("User", "write", "Doc")];
    let p = policy(
        Scope::Any,
        ActionScope::ActionScope(Scope::Mem(act("all"))),
        Scope::Any,
    );
    assert!(may_hold(&envs, &act("read"), &p));
    assert!(!may_hold(&envs, &act("write"), &p));
    assert!(must_hold(&envs, &act("read"), &p));
    assert!(!must_hold(&envs, &act("write"), &p));
    // No environment of the action: `mayHold` is false, `mustHold` true.
    assert!(!may_hold(&envs, &act("other"), &p));
    assert!(must_hold(&envs, &act("other"), &p));
}

fn chain(cs: Vec<(Vec<Uid>, Code)>, f: Code) -> Code {
    chain_build(cs, f)
}

#[test]
fn merge() {
    assert!(code_same(
        &Code::Seq(Box::new(Code::SetRes(1)), Box::new(Code::Halt)),
        &Code::Seq(Box::new(Code::SetRes(1)), Box::new(Code::Halt))
    ));
    assert!(!code_same(&Code::SetRes(1), &Code::SetRes(2)));
    assert!(!code_same(&Code::SetRes(1), &Code::SetErr(1)));
    let x = Code::Expr(Rc::new(MTypedExpr::Lit(Prim::Bool(true), Vec::new())));
    let y = Code::Expr(Rc::new(MTypedExpr::Lit(Prim::Bool(true), Vec::new())));
    assert!(!code_same(&x, &y));
    // Classes a and c have the same code and merge; b has the code of the last and goes.
    let mk = || {
        chain(
            vec![
                (vec![act("a")], Code::SetRes(1)),
                (vec![act("b")], Code::Skip),
                (vec![act("c")], Code::SetRes(1)),
                (vec![act("d")], Code::SetRes(2)),
            ],
            Code::Skip,
        )
    };
    let c = mk();
    let (bs, f) = chain_of(mk());
    assert_eq!(bs.len(), 4);
    assert_eq!(show(&f), "skip");
    assert_eq!(
        show(&merge_action(mk())),
        "uidIn a [a,c] (setRes 1) (uidIn a [d] (setRes 2) (skip))"
    );
    // Under `seq`, and a non-action `uidIn` is not a chain.
    let p = Code::UidIn(
        RequestVar::Principal,
        vec![uid("U", "x")],
        Box::new(Code::Skip),
        Box::new(Code::Skip),
    );
    let s2 = Code::Seq(Box::new(c), Box::new(p));
    assert_eq!(
        show(&merge_action(s2)),
        "seq (uidIn a [a,c] (setRes 1) (uidIn a [d] (setRes 2) (skip))) (uidIn p [x] (skip) (skip))"
    );
    // Classes that share a UID: the chain is unchanged.
    let mk = || {
        chain(
            vec![
                (vec![act("a")], Code::SetRes(1)),
                (vec![act("a")], Code::SetRes(1)),
            ],
            Code::Halt,
        )
    };
    let c = mk();
    assert!(!pairwise_disj(&chain_of(mk()).0));
    assert_eq!(show(&merge_action(mk())), show(&c));
    assert_eq!(merge_eq(vec![]).len(), 0);
}
