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

//! The full program: the classes of actions, the live items, the split by type and
//! `codeOf` in both modes, on hand-built items and environments.

use cedarc_kernel::full_path::*;
use cedarc_kernel::ir::Code;
use cedarc_kernel::tree::Item;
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

fn env(p: &str, a: &str) -> Env {
    Env {
        ets: Rc::new(Vec::new()),
        acts: Rc::new(Vec::new()),
        reqty: Rc::new(RequestType {
            principal: name(p),
            action: uid("Action", a),
            resource: name("Doc"),
            context: Rc::new(Vec::new()),
        }),
    }
}

fn policy(ps: Scope, act: ActionScope) -> Policy {
    Policy {
        id: s("p"),
        effect: Effect::Permit,
        principal_scope: ps,
        action_scope: act,
        resource_scope: Scope::Any,
        condition: Vec::new(),
    }
}

fn act_eq(a: &str) -> ActionScope {
    ActionScope::ActionScope(Scope::Eq(uid("Action", a)))
}

fn any() -> ActionScope {
    ActionScope::ActionScope(Scope::Any)
}

fn slim(ty: &BoolType) -> Ann {
    let ty = match ty {
        BoolType::AnyBool => BoolType::AnyBool,
        BoolType::TT => BoolType::TT,
        BoolType::FF => BoolType::FF,
    };
    Ann::Typed(std::rc::Rc::new(Slim {
        ty: CedarType::Bool(ty),
        safe: true,
        reads: Some(Vec::new()),
        guards: Vec::new(),
    }))
}

/// A policy with the same safe annotation `a` in each of `n` environments.
fn pm(p: Policy, a: BoolType, n: usize) -> (Policy, MTypedExpr) {
    (
        p,
        MTypedExpr::Var(Var::Context, (0..n).map(|_| slim(&a)).collect()),
    )
}

fn eid(u: &Uid) -> String {
    String::from_utf8(u.eid.to_vec()).unwrap()
}

fn show(c: &Code) -> String {
    match c {
        Code::Expr(_) => "e".into(),
        Code::UidIn(_, u, t, e) => {
            let us: Vec<String> = u.iter().map(eid).collect();
            format!("uidIn [{}] ({}) ({})", us.join(","), show(t), show(e))
        }
        Code::TypeIs(_, n, t, e) => {
            format!(
                "typeIs {} ({}) ({})",
                String::from_utf8(n.id.to_vec()).unwrap(),
                show(t),
                show(e)
            )
        }
        Code::SetRes(k) => format!("setRes {k}"),
        Code::Seq(a, b) => format!("seq ({}) ({})", show(a), show(b)),
        Code::Halt => "halt".into(),
        Code::Skip => "skip".into(),
        _ => "other".into(),
    }
}

fn items(ps: Vec<(Policy, MTypedExpr)>) -> Vec<Item> {
    ps.into_iter()
        .enumerate()
        .map(|(pos, (policy, typing))| Item {
            pos,
            policy: Rc::new(policy),
            typing: Rc::new(typing),
        })
        .collect()
}

/// Actions `c, a, d, b`; `c` and `d` have no policy and form the largest class, last.
fn envs4() -> Vec<Env> {
    vec![
        env("User", "c"),
        env("User", "a"),
        env("User", "d"),
        env("User", "b"),
    ]
}

fn sample() -> Vec<(Policy, MTypedExpr)> {
    vec![
        pm(policy(Scope::Any, act_eq("a")), BoolType::AnyBool, 4),
        pm(policy(Scope::Any, act_eq("b")), BoolType::AnyBool, 4),
        pm(policy(Scope::Any, any()), BoolType::AnyBool, 4),
        pm(
            policy(Scope::Eq(uid("User", "u")), any()),
            BoolType::AnyBool,
            4,
        ),
        pm(policy(Scope::Any, any()), BoolType::FF, 4),
    ]
}

#[test]
fn classes_and_live_items() {
    let envs = envs4();
    let its = items(sample());
    let cs = action_classes(&envs, &its);
    let shown: Vec<Vec<String>> = cs.iter().map(|us| us.iter().map(eid).collect()).collect();
    assert_eq!(shown, vec![vec!["a"], vec!["b"], vec!["c", "d"]]);
    let live: Vec<usize> = live_in(&envs, None, &vec![uid("Action", "b")], &its)
        .iter()
        .map(|it| it.pos)
        .collect();
    assert_eq!(live, vec![1, 2, 3, 4]);
    assert!(any_action(&its[2].policy));
    assert!(!any_action(&its[0].policy));
    assert!(false_everywhere(&its[4]));
    assert!(!false_everywhere(&its[2]));
}

#[test]
fn plain_code() {
    let c = code_of(&envs4(), &Mode::Plain, sample()).ok().unwrap();
    assert_eq!(
        show(&c),
        "seq (seq (seq (e) (setRes 0)) (seq (seq (e) (setRes 1)) (seq (seq (e) (setRes 2)) \
         (seq (seq (e) (setRes 3)) (skip))))) (halt)"
    );
}

#[test]
fn dispatch_code() {
    let c = code_of(&envs4(), &Mode::Dispatch, sample()).ok().unwrap();
    assert_eq!(
        show(&c),
        "seq (seq (uidIn [a] (seq (seq (e) (setRes 0)) (skip)) (uidIn [b] (seq (seq (e) (setRes 1)) \
         (skip)) (skip))) (seq (seq (e) (setRes 2)) (seq (seq (e) (setRes 3)) (skip)))) (halt)"
    );
}

/// One action, principals `User` and `Admin`: two policies scoped to each type are typed
/// `false` in the other group, and skipping two blocks (cost 4) pays for one test (cost 3).
#[test]
fn split_by_principal_type() {
    let envs = vec![env("User", "a"), env("Admin", "a")];
    let is = |t: &str| policy(Scope::Is(name(t)), act_eq("a"));
    let ps = |n: usize| -> Vec<(Policy, MTypedExpr)> {
        ["User", "Admin", "User", "Admin"][0..n]
            .iter()
            .map(|t| pm(is(t), BoolType::AnyBool, 2))
            .collect()
    };
    let c = code_of(&envs, &Mode::Dispatch, ps(4)).ok().unwrap();
    assert_eq!(
        show(&c),
        "seq (seq (typeIs User (seq (seq (e) (setRes 0)) (seq (seq (e) (setRes 2)) (skip))) \
         (seq (seq (e) (setRes 1)) (seq (seq (e) (setRes 3)) (skip)))) (skip)) (halt)"
    );
    // With one policy of each type, skipping one block (cost 2) does not pay: no test.
    let c = code_of(&envs, &Mode::Dispatch, ps(2)).ok().unwrap();
    assert_eq!(
        show(&c),
        "seq (seq (seq (seq (e) (setRes 0)) (seq (seq (e) (setRes 1)) (skip))) (skip)) (halt)"
    );
}

fn act(eid: &str, ps: Vec<Name>, ancestors: Vec<Uid>) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: ps,
            applies_to_resource: vec![name("Doc")],
            ancestors,
            context: Vec::new(),
        },
    }
}

/// On `environments(schema)`, the keys of `actionClasses` and `liveIn` with the shared actions
/// (`Some(&schema.acts)`) are those of `mayHold` on every environment (`None`).
#[test]
fn shared_actions() {
    let std = || {
        Entry::Standard(StdEntry {
            ancestors: Vec::new(),
            attrs: Vec::new(),
            tags: None,
        })
    };
    let schema = Schema {
        ets: vec![
            EtsEntry {
                ty: name("Admin"),
                entry: std(),
            },
            EtsEntry {
                ty: name("Doc"),
                entry: std(),
            },
            EtsEntry {
                ty: name("User"),
                entry: std(),
            },
        ],
        acts: vec![
            act("all", Vec::new(), Vec::new()),
            act("list", vec![name("User")], Vec::new()),
            act(
                "read",
                vec![name("User"), name("Admin")],
                vec![uid("Action", "all")],
            ),
            act("write", vec![name("Admin")], vec![uid("Action", "all")]),
        ],
    };
    let envs = cedarc_kernel::validate::environments(&schema);
    assert_eq!(envs.len(), 4);
    let scopes = vec![
        act_eq("read"),
        act_eq("all"),
        ActionScope::ActionScope(Scope::Mem(uid("Action", "all"))),
        ActionScope::ActionScope(Scope::Is(name("Action"))),
        ActionScope::ActionScope(Scope::IsMem(name("Other"), uid("Action", "all"))),
        ActionScope::ActionInAny(vec![uid("Action", "list"), uid("Action", "write")]),
        ActionScope::ActionInAny(Vec::new()),
        any(),
    ];
    let its = items(
        scopes
            .into_iter()
            .map(|a| pm(policy(Scope::Any, a), BoolType::AnyBool, 4))
            .collect(),
    );
    let acts: Vec<Uid> = ["all", "list", "read", "write", "none"]
        .iter()
        .map(|a| uid("Action", a))
        .collect();
    let sa = Some(&schema.acts);
    assert!(action_keys(&envs, None, &acts, &its) == action_keys(&envs, sa, &acts, &its));
    assert_eq!(action_keys(&envs, sa, &acts, &its)[2], vec![0, 2, 3, 7]);
    for us in [
        vec![],
        vec![0],
        vec![1, 3],
        vec![2],
        vec![0, 4],
        vec![0, 1, 2, 3, 4],
    ] {
        let us: Vec<Uid> = us
            .iter()
            .map(|&i: &usize| cedarc_kernel::clone::clone_uid(&acts[i]))
            .collect();
        let a: Vec<usize> = live_in(&envs, None, &us, &its)
            .iter()
            .map(|it| it.pos)
            .collect();
        let b: Vec<usize> = live_in(&envs, sa, &us, &its)
            .iter()
            .map(|it| it.pos)
            .collect();
        assert_eq!(a, b);
    }
}
