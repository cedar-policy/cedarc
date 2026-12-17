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

//! `schema_wf` (`Schema.validateWellFormed`) on a well-formed schema and on one change of it
//! per error, and `request_type_wf` on request types that do not match their action. The
//! schema has entity types `Color` (an enum), `Group` and `User` (ancestor `Group`, two
//! attributes, string tags), and actions `edit` (ancestor `view`) and `view`.

use cedarc_kernel::err::*;
use cedarc_kernel::types::*;
use cedarc_kernel::validate::*;
use cedarc_kernel::wellformed::*;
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

fn field(a: &str, required: bool, ty: CedarType) -> Field {
    Field {
        attr: s(a),
        required,
        ty,
    }
}

fn std_entry(
    ty: &str,
    ancestors: Vec<Name>,
    attrs: Vec<Field>,
    tags: Option<CedarType>,
) -> EtsEntry {
    EtsEntry {
        ty: name(ty),
        entry: Entry::Standard(StdEntry {
            ancestors,
            attrs,
            tags,
        }),
    }
}

fn act(
    eid: &str,
    ps: Vec<Name>,
    rs: Vec<Name>,
    ancestors: Vec<Uid>,
    context: Vec<Field>,
) -> ActsEntry {
    ActsEntry {
        uid: uid("Action", eid),
        entry: ActEntry {
            applies_to_principal: ps,
            applies_to_resource: rs,
            ancestors,
            context,
        },
    }
}

fn user_attrs() -> Vec<Field> {
    vec![
        field("age", true, CedarType::Int),
        field("name", false, CedarType::Str),
    ]
}

fn schema_with(user_attrs: Vec<Field>, user_tags: Option<CedarType>) -> Schema {
    Schema {
        ets: vec![
            EtsEntry {
                ty: name("Color"),
                entry: Entry::Enum(vec![s("blue"), s("red")]),
            },
            std_entry("Group", Vec::new(), Vec::new(), None),
            std_entry("User", vec![name("Group")], user_attrs, user_tags),
        ],
        acts: vec![
            act(
                "edit",
                vec![name("User")],
                vec![name("Group")],
                vec![uid("Action", "view")],
                Vec::new(),
            ),
            act(
                "view",
                vec![name("User")],
                vec![name("Color"), name("User")],
                Vec::new(),
                vec![field("n", true, CedarType::Int)],
            ),
        ],
    }
}

fn schema() -> Schema {
    schema_with(user_attrs(), Some(CedarType::Str))
}

fn show_name(n: &Name) -> String {
    String::from_utf8(n.id.to_vec()).unwrap()
}

fn show_uid(u: &Uid) -> String {
    format!(
        "{}::{}",
        show_name(&u.ty),
        String::from_utf8(u.eid.to_vec()).unwrap()
    )
}

fn show(r: Result<(), WfErr>) -> String {
    match r {
        Ok(()) => "ok".into(),
        Err(e) => match e {
            WfErr::UndefinedEntityType(n) => format!("undefined entity type {}", show_name(&n)),
            WfErr::RecordNotWellFormed => "record".into(),
            WfErr::BoolNotLifted => "bool".into(),
            WfErr::AncestorsNotWellFormed => "ancestors".into(),
            WfErr::UndefinedAncestor(n) => format!("undefined ancestor {}", show_name(&n)),
            WfErr::EnumNotWellFormed => "enum".into(),
            WfErr::EnumEmpty => "enum empty".into(),
            WfErr::EntitySchemaNotWellFormed => "ets".into(),
            WfErr::PrincipalsNotWellFormed => "principals".into(),
            WfErr::ResourcesNotWellFormed => "resources".into(),
            WfErr::NonActionAncestor(u) => format!("non-action ancestor {}", show_uid(&u)),
            WfErr::Cyclic(u) => format!("cyclic {}", show_uid(&u)),
            WfErr::NotTransitive(u1, u2) => {
                format!("not transitive {} {}", show_uid(&u1), show_uid(&u2))
            }
            WfErr::ActionSchemaNotWellFormed => "acts".into(),
            WfErr::ActionTypeInEntitySchema(n) => format!("action type {}", show_name(&n)),
            WfErr::PrincipalNotApplied(u, n) => {
                format!("principal {} {}", show_uid(&u), show_name(&n))
            }
            WfErr::ResourceNotApplied(u, n) => {
                format!("resource {} {}", show_uid(&u), show_name(&n))
            }
            WfErr::ContextMismatch(u) => format!("context {}", show_uid(&u)),
            WfErr::UndefinedAction(u) => format!("undefined action {}", show_uid(&u)),
        },
    }
}

#[test]
fn well_formed_schema() {
    assert_eq!(show(schema_wf(&schema())), "ok");
    // An attribute of an action type is declared.
    let mut fs = user_attrs();
    fs.push(field("owner", true, CedarType::Entity(name("Action"))));
    assert_eq!(show(schema_wf(&schema_with(fs, None))), "ok");
}

#[test]
fn entity_type_errors() {
    let mut fs = user_attrs();
    fs.push(field(
        "org",
        true,
        CedarType::Set(Box::new(CedarType::Entity(name("Org")))),
    ));
    assert_eq!(
        show(schema_wf(&schema_with(fs, None))),
        "undefined entity type Org"
    );
    let unsorted = vec![
        field("name", false, CedarType::Str),
        field("age", true, CedarType::Int),
    ];
    assert_eq!(show(schema_wf(&schema_with(unsorted, None))), "record");
    let dup = vec![
        field("age", true, CedarType::Int),
        field("age", true, CedarType::Int),
    ];
    assert_eq!(show(schema_wf(&schema_with(dup, None))), "record");
    let nested = vec![field(
        "r",
        true,
        CedarType::Set(Box::new(CedarType::Record(Rc::new(vec![
            field("b", true, CedarType::Int),
            field("a", true, CedarType::Int),
        ])))),
    )];
    assert_eq!(show(schema_wf(&schema_with(nested, None))), "record");
    let tt = vec![field(
        "r",
        true,
        CedarType::Record(Rc::new(vec![field(
            "b",
            true,
            CedarType::Bool(BoolType::TT),
        )])),
    )];
    assert_eq!(show(schema_wf(&schema_with(tt, None))), "bool");
    let any = vec![field("b", true, CedarType::Bool(BoolType::AnyBool))];
    assert_eq!(
        show(schema_wf(&schema_with(
            any,
            Some(CedarType::Bool(BoolType::AnyBool))
        ))),
        "ok"
    );
    assert_eq!(
        show(schema_wf(&schema_with(
            user_attrs(),
            Some(CedarType::Bool(BoolType::FF))
        ))),
        "bool"
    );
    assert_eq!(
        show(schema_wf(&schema_with(
            user_attrs(),
            Some(CedarType::Entity(name("Org")))
        ))),
        "undefined entity type Org"
    );

    let mut sc = schema();
    sc.ets[2] = std_entry("User", vec![name("Group"), name("Color")], Vec::new(), None);
    assert_eq!(show(schema_wf(&sc)), "ancestors");
    sc.ets[2] = std_entry("User", vec![name("Org")], Vec::new(), None);
    assert_eq!(show(schema_wf(&sc)), "undefined ancestor Org");

    let mut sc = schema();
    sc.ets[0].entry = Entry::Enum(vec![s("red"), s("blue")]);
    assert_eq!(show(schema_wf(&sc)), "enum");
    sc.ets[0].entry = Entry::Enum(Vec::new());
    assert_eq!(show(schema_wf(&sc)), "enum empty");

    let mut sc = schema();
    sc.ets.swap(0, 1);
    assert_eq!(show(schema_wf(&sc)), "ets");
}

#[test]
fn action_errors() {
    let mut sc = schema();
    sc.acts[1].entry.applies_to_resource = vec![name("User"), name("Color")];
    assert_eq!(show(schema_wf(&sc)), "resources");
    let mut sc = schema();
    sc.acts[1].entry.applies_to_principal = vec![name("User"), name("User")];
    assert_eq!(show(schema_wf(&sc)), "principals");
    let mut sc = schema();
    sc.acts[0].entry.ancestors = vec![uid("Action", "view"), uid("Action", "edit")];
    assert_eq!(show(schema_wf(&sc)), "ancestors");
    let mut sc = schema();
    sc.acts[0].entry.applies_to_principal = vec![name("Org")];
    assert_eq!(show(schema_wf(&sc)), "undefined entity type Org");
    let mut sc = schema();
    sc.acts[0].entry.ancestors = vec![uid("Action", "delete")];
    assert_eq!(show(schema_wf(&sc)), "non-action ancestor Action::delete");
    let mut sc = schema();
    sc.acts[1].entry.context = vec![field("t", true, CedarType::Bool(BoolType::TT))];
    assert_eq!(show(schema_wf(&sc)), "bool");

    let mut sc = schema();
    sc.acts[1].entry.ancestors = vec![uid("Action", "view")];
    assert_eq!(show(schema_wf(&sc)), "cyclic Action::view");

    let mut sc = schema();
    sc.acts.insert(
        0,
        act("admin", Vec::new(), Vec::new(), Vec::new(), Vec::new()),
    );
    sc.acts[2].entry.ancestors = vec![uid("Action", "admin")];
    assert_eq!(
        show(schema_wf(&sc)),
        "not transitive Action::edit Action::view"
    );
    sc.acts[1].entry.ancestors = vec![uid("Action", "admin"), uid("Action", "view")];
    assert_eq!(show(schema_wf(&sc)), "ok");

    let mut sc = schema();
    sc.acts.swap(0, 1);
    assert_eq!(show(schema_wf(&sc)), "acts");

    let mut sc = schema();
    sc.ets
        .insert(0, std_entry("Action", Vec::new(), Vec::new(), None));
    assert_eq!(show(schema_wf(&sc)), "action type Action");
}

#[test]
fn no_environments() {
    // `Schema.validateWellFormed` checks each environment; with no request type nothing is
    // checked.
    let mut sc = schema();
    sc.ets.swap(0, 1);
    sc.acts[0].entry.applies_to_principal = Vec::new();
    sc.acts[1].entry.applies_to_principal = Vec::new();
    assert_eq!(environments(&sc).len(), 0);
    assert_eq!(show(schema_wf(&sc)), "ok");
}

#[test]
fn request_type_errors() {
    let sc = schema();
    let envs = environments(&sc);
    assert_eq!(envs.len(), 3);
    let mut env = environments(&sc).remove(0);
    assert_eq!(show(request_type_wf(&env, &env.reqty)), "ok");
    let mut r = Rc::try_unwrap(environments(&sc).remove(0).reqty)
        .ok()
        .unwrap();
    r.principal = name("Group");
    assert_eq!(
        show(request_type_wf(&env, &r)),
        "principal Action::edit Group"
    );
    let mut r = Rc::try_unwrap(environments(&sc).remove(0).reqty)
        .ok()
        .unwrap();
    r.resource = name("User");
    assert_eq!(
        show(request_type_wf(&env, &r)),
        "resource Action::edit User"
    );
    let mut r = Rc::try_unwrap(environments(&sc).remove(0).reqty)
        .ok()
        .unwrap();
    r.context = Rc::new(vec![field("n", true, CedarType::Int)]);
    assert_eq!(show(request_type_wf(&env, &r)), "context Action::edit");
    Rc::get_mut(&mut env.reqty).unwrap().action = uid("Action", "delete");
    assert_eq!(
        show(request_type_wf(&env, &env.reqty)),
        "undefined action Action::delete"
    );
}

#[test]
fn orders() {
    let n = |id: &str, path: &[&str]| Name {
        id: Rc::new(s(id)),
        path: Rc::new(path.iter().map(|p| s(p)).collect()),
    };
    assert!(name_lt(&n("A", &[]), &n("A", &["B"])));
    assert!(name_lt(&n("A", &["Z"]), &n("B", &[])));
    assert!(name_lt(&n("A", &["B", "C"]), &n("A", &["C"])));
    assert!(!name_lt(&n("A", &["B"]), &n("A", &["B"])));
    assert!(!name_lt(&n("A", &["B"]), &n("A", &[])));
    assert!(uid_lt(&uid("A", "z"), &uid("B", "a")));
    assert!(uid_lt(&uid("A", "a"), &uid("A", "b")));
    assert!(!uid_lt(&uid("A", "a"), &uid("A", "a")));
}
