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

//! `compile_policy_set` and `compile_artifact` on the schema of `tests/typing.rs` (an entity
//! type `User`, actions `edit` and `view`, `view` with context `n: Long`).

use cedarc_kernel::authorizer::*;
use cedarc_kernel::bytecode::*;
use cedarc_kernel::err::*;
use cedarc_kernel::full_path::Mode;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn name(id: &str) -> Name {
    Name {
        id: Rc::new(s(id)),
        path: Rc::new(Vec::new()),
    }
}

fn uid(ty: &str, eid: &str) -> Uid {
    Uid {
        ty: name(ty),
        eid: Rc::new(s(eid)),
    }
}

fn b(x: Expr) -> std::rc::Rc<Expr> {
    std::rc::Rc::new(x)
}

fn act(eid: &str, context: Vec<Field>) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: vec![name("User")],
            applies_to_resource: vec![name("User")],
            ancestors: Vec::new(),
            context,
        },
    }
}

fn schema() -> Schema {
    let user = StdEntry {
        ancestors: Vec::new(),
        attrs: Vec::new(),
        tags: None,
    };
    Schema {
        ets: vec![EtsEntry {
            ty: name("User"),
            entry: Entry::Standard(user),
        }],
        acts: vec![
            act("edit", Vec::new()),
            act(
                "view",
                vec![Field {
                    attr: s("n"),
                    required: true,
                    ty: CedarType::Int,
                }],
            ),
        ],
    }
}

fn n_lt_1() -> Expr {
    let n = Expr::GetAttr(b(Expr::Var(Var::Context)), s("n"));
    Expr::BinaryApp(BinaryOp::Less, b(n), b(Expr::Lit(Prim::Int(1))))
}

fn policy(id: &str, effect: Effect, action: ActionScope, cond: Expr) -> Policy {
    Policy {
        id: s(id),
        effect,
        principal_scope: Scope::Any,
        action_scope: action,
        resource_scope: Scope::Any,
        condition: vec![Condition {
            kind: ConditionKind::When,
            body: cond,
        }],
    }
}

fn policies() -> Vec<Policy> {
    vec![
        policy(
            "a",
            Effect::Permit,
            ActionScope::ActionScope(Scope::Eq(uid("Action", "view"))),
            n_lt_1(),
        ),
        policy(
            "b",
            Effect::Forbid,
            ActionScope::ActionScope(Scope::Any),
            Expr::Lit(Prim::Bool(false)),
        ),
    ]
}

fn md(hash: usize) -> Metadata {
    Metadata {
        hash: vec![7; hash],
        schema_id: vec![0; 32],
        payload: Vec::new(),
        sections: Vec::new(),
    }
}

#[test]
fn policy_sets() {
    let ps = policies();
    let full = match compile_policy_set(&ps, &schema(), Kind::Full, &Mode::Dispatch) {
        Ok(c) => c,
        Err(_) => panic!("full"),
    };
    assert!(matches!(full.kind, Kind::Full));
    assert_eq!(full.prog.nres, 2);
    let heads: Vec<(Vec<u8>, bool)> = full
        .policies
        .iter()
        .map(|(id, e)| (id.clone(), matches!(e, Effect::Permit)))
        .collect();
    assert_eq!(heads, vec![(s("a"), true), (s("b"), false)]);
    assert!(full.templates.is_empty() && full.links.is_empty() && full.forbids.is_none());
    let dec = match compile_policy_set(&ps, &schema(), Kind::Decision, &Mode::Dispatch) {
        Ok(c) => c,
        Err(_) => panic!("decision"),
    };
    assert!(matches!(dec.kind, Kind::Decision));
    assert_eq!(dec.prog.nres, 1);
    assert!(compile_decision(&ps, &schema()).is_ok());
    // `context.n` in `edit`, which has no context attributes.
    let bad = vec![policy(
        "c",
        Effect::Permit,
        ActionScope::ActionScope(Scope::Any),
        n_lt_1(),
    )];
    assert!(matches!(
        compile_policy_set(&bad, &schema(), Kind::Full, &Mode::Plain),
        Err(PolicySetErr::Typing(Err::TypeError(0, 0)))
    ));
}

#[test]
fn artifacts() {
    let ps = policies();
    for kind in [Kind::Full, Kind::Decision] {
        match compile_artifact(&ps, &schema(), kind, &md(32)) {
            Ok(bytes) => assert_eq!(&bytes[..4], b"CEPA"),
            Err(_) => panic!("artifact"),
        }
    }
    assert!(matches!(
        compile_artifact(&ps, &schema(), Kind::Full, &md(31)),
        Err(PolicySetErr::Wire(WireErr::HashSize(31, 32)))
    ));
}
