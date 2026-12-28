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

//! Node interning of `CedarcSpec/Exec/SchemaCheck.lean:108-144`: `eidsOf`, `intern`
//! with the last-occurrence lookup, `keysSorted`; the compilation and the writers
//!.

use cedarc_kernel::schema_check::*;
use cedarc_kernel::schema_tables::*;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn name(id: &str) -> Name {
    Name {
        id: Rc::new(id.as_bytes().to_vec()),
        path: Rc::new(Vec::new()),
    }
}

fn act(ty: &str, eid: &str) -> ActsEntry {
    ActsEntry {
        uid: Uid {
            ty: name(ty),
            eid: Rc::new(eid.as_bytes().to_vec()),
        },
        entry: ActEntry {
            applies_to_principal: Vec::new(),
            applies_to_resource: Vec::new(),
            ancestors: Vec::new(),
            context: Vec::new(),
        },
    }
}

fn field(a: &str) -> Field {
    Field {
        attr: a.as_bytes().to_vec(),
        required: true,
        ty: CedarType::Int,
    }
}

fn oneof(es: &[&str]) -> Eids {
    Eids::OneOf(es.iter().map(|e| e.as_bytes().to_vec()).collect())
}

#[test]
fn eids() {
    let s = Schema {
        ets: vec![
            EtsEntry {
                ty: name("User"),
                entry: Entry::Standard(StdEntry {
                    ancestors: Vec::new(),
                    attrs: Vec::new(),
                    tags: None,
                }),
            },
            EtsEntry {
                ty: name("Color"),
                entry: Entry::Enum(vec![b"red".to_vec()]),
            },
            EtsEntry {
                ty: name("Color"),
                entry: Entry::Standard(StdEntry {
                    ancestors: Vec::new(),
                    attrs: Vec::new(),
                    tags: None,
                }),
            },
        ],
        acts: vec![
            act("Action", "view"),
            act("Color", "blue"),
            act("Action", "edit"),
        ],
    };
    assert!(eids_eq(&eids_of(&s, &name("User")), &Eids::Any));
    // The first entry of a type is used (`Map.find?`), then the action eids of that type.
    assert!(eids_eq(
        &eids_of(&s, &name("Color")),
        &oneof(&["red", "blue"])
    ));
    assert!(eids_eq(
        &eids_of(&s, &name("Action")),
        &oneof(&["view", "edit"])
    ));
    assert!(eids_eq(&eids_of(&s, &name("None")), &oneof(&[])));
}

#[test]
fn interning() {
    let t = empty_tbl();
    let (t, a) = intern(t, Node::Long);
    let (t, b) = intern(t, Node::Set(0));
    let (t, c) = intern(t, Node::Long);
    let (t, d) = intern(t, Node::Set(0));
    assert_eq!((a, b, c, d, t.nodes.len()), (0, 1, 0, 1, 2));
    // `Set(5)` is pushed at 2; it is not below 2, so the second intern pushes a copy at 3.
    let (t, e) = intern(t, Node::Set(5));
    let (t, f) = intern(t, Node::Set(5));
    assert_eq!((e, f, t.nodes.len()), (2, 3, 4));
    let (t, g) = intern(t, Node::Set(3));
    let (t, h) = intern(t, Node::Set(3));
    // `Set(3)` at 4 is below 4 and shared.
    assert_eq!((g, h, t.nodes.len()), (4, 4, 5));
    let r = |k: &str, i: usize| (k.as_bytes().to_vec(), true, i);
    let (t, i) = intern(t, Node::Record(vec![r("a", 0), r("b", 1)]));
    let (t, j) = intern(t, Node::Record(vec![r("a", 0), r("b", 1)]));
    let (t, k) = intern(t, Node::Record(vec![r("a", 0), (b"b".to_vec(), false, 1)]));
    let (t, l) = intern(t, Node::Entity(name("User"), oneof(&["x"])));
    let (t, m) = intern(t, Node::Entity(name("User"), Eids::Any));
    let (t, n) = intern(t, Node::Entity(name("User"), oneof(&["x"])));
    assert_eq!((i, j, k, l, m, n, t.nodes.len()), (5, 5, 6, 7, 8, 7, 9));
    assert_eq!(last_index_of(&t.nodes, &Node::Set(5)), Some(3));
    assert_eq!(last_index_of(&t.nodes, &Node::Ipaddr), None);
    assert!(node_below(3, &Node::Record(vec![r("a", 0), r("b", 2)])));
    assert!(!node_below(2, &Node::Record(vec![r("a", 0), r("b", 2)])));
}

/// 200 distinct nodes (several `grow`s), each interned again at its first index; then copies
/// of `Set(k)` that are not below their index, where the last copy is returned.
#[test]
fn interning_indexed() {
    let node = |i: usize| {
        if i == 0 {
            Node::Long
        } else if i.is_multiple_of(2) {
            Node::Set(i / 2)
        } else {
            Node::Record(vec![(alloc_attr(i), i.is_multiple_of(3), 0)])
        }
    };
    let mut t = empty_tbl();
    for i in 0..200 {
        let (t1, j) = intern(t, node(i));
        assert_eq!(j, i);
        t = t1;
    }
    for i in 0..200 {
        let n = node(i);
        let last = last_index_of(&t.nodes, &n);
        let (t1, j) = intern(t, n);
        assert_eq!((Some(j), t1.nodes.len()), (last, 200));
        t = t1;
    }
    for c in 0..40 {
        let (t1, j) = intern(t, Node::Set(1000));
        assert_eq!((j, t1.nodes.len()), (200 + c, 201 + c));
        assert_eq!(last_index_of(&t1.nodes, &Node::Set(1000)), Some(j));
        t = t1;
    }
}

/// The last index of `n` in `ns`, which `lookup` answers.
fn last_index_of(ns: &[Node], n: &Node) -> Option<usize> {
    ns.iter().rposition(|m| node_eq(m, n))
}

fn alloc_attr(i: usize) -> Vec<u8> {
    format!("a{i}").into_bytes()
}

#[test]
fn sorted() {
    assert!(keys_sorted(&vec![]));
    assert!(keys_sorted(&vec![field("a")]));
    assert!(keys_sorted(&vec![field("a"), field("ab"), field("b")]));
    assert!(!keys_sorted(&vec![field("a"), field("a")]));
    assert!(!keys_sorted(&vec![field("b"), field("a")]));
    // `é` (0xc3 0xa9) after `z`: the order of `String` is that of the code points.
    assert!(keys_sorted(&vec![field("z"), field("é")]));
    assert_eq!(MAX_DEPTH, 1000);
}

fn std_entry(ty: &str, ancestors: &[&str], attrs: Vec<Field>, tags: Option<CedarType>) -> EtsEntry {
    EtsEntry {
        ty: name(ty),
        entry: Entry::Standard(StdEntry {
            ancestors: ancestors.iter().map(|a| name(a)).collect(),
            attrs,
            tags,
        }),
    }
}

fn fld(a: &str, required: bool, ty: CedarType) -> Field {
    Field {
        attr: a.as_bytes().to_vec(),
        required,
        ty,
    }
}

fn nested(d: usize) -> CedarType {
    let mut t = CedarType::Int;
    for _ in 0..d {
        t = CedarType::Set(Box::new(t));
    }
    t
}

fn is_err<T>(r: Result<T, cedarc_kernel::err::SchemaErr>) -> &'static str {
    use cedarc_kernel::err::SchemaErr::*;
    match r {
        Ok(_) => "ok",
        Err(NotWellFormed(_)) => "wf",
        Err(NoEnvironment) => "no environment",
        Err(TooDeep) => "deep",
        Err(UnsortedKeys) => "unsorted",
        Err(ActionAncestors) => "ancestors",
        Err(NotU32(_)) => "u32",
        Err(IdSize(_)) => "idsize",
        Err(TooLarge(_)) => "large",
    }
}

#[test]
fn tables() {
    // User { age: Long, tags: Set<Long>? } in Group; Color enum; one action on User.
    let user = std_entry(
        "User",
        &["Group"],
        vec![
            fld("age", true, CedarType::Int),
            fld("tags", false, CedarType::Set(Box::new(CedarType::Int))),
        ],
        Some(CedarType::Str),
    );
    let mut view = act("Action", "view");
    view.entry.applies_to_principal = vec![name("User")];
    view.entry.applies_to_resource = vec![name("Color")];
    view.entry.context = vec![fld("ok", true, CedarType::Bool(BoolType::AnyBool))];
    let s = Schema {
        ets: vec![
            EtsEntry {
                ty: name("Color"),
                entry: Entry::Enum(vec![b"red".to_vec()]),
            },
            std_entry("Group", &[], Vec::new(), None),
            user,
        ],
        acts: vec![view],
    };
    let cs = match compile_tables(&s) {
        Ok(cs) => cs,
        Err(_) => panic!("compile_tables failed"),
    };
    // Color: 0 empty record; Group: shares 0; User: 1 Long, 2 Set(1), 3 record, 4 Group,
    // 5 String; action: 6 User, 7 Color, 8 Bool, 9 record.
    assert_eq!(cs.nodes.len(), 10);
    assert!(node_eq(&cs.nodes[0], &Node::Record(Vec::new())));
    assert!(node_eq(&cs.nodes[2], &Node::Set(1)));
    let r = |k: &str, q: bool, i: usize| (k.as_bytes().to_vec(), q, i);
    assert!(node_eq(
        &cs.nodes[3],
        &Node::Record(vec![r("age", true, 1), r("tags", false, 2)])
    ));
    assert!(node_eq(
        &cs.nodes[4],
        &Node::Entity(name("Group"), Eids::Any)
    ));
    assert!(node_eq(
        &cs.nodes[7],
        &Node::Entity(name("Color"), oneof(&["red"]))
    ));
    assert!(node_eq(&cs.nodes[9], &Node::Record(vec![r("ok", true, 8)])));
    assert_eq!(cs.ets.len(), 3);
    assert!(eids_eq(&cs.ets[0].eids, &oneof(&["red"])));
    assert_eq!(
        (cs.ets[0].attrs, cs.ets[0].ancestors.len(), cs.ets[0].tags),
        (0, 0, None)
    );
    assert_eq!(
        (cs.ets[1].attrs, cs.ets[1].ancestors.len(), cs.ets[1].tags),
        (0, 0, None)
    );
    assert_eq!(
        (cs.ets[2].attrs, cs.ets[2].ancestors.clone(), cs.ets[2].tags),
        (3, vec![4], Some(5))
    );
    assert_eq!(cs.acts.len(), 1);
    let a = &cs.acts[0];
    assert_eq!(
        (a.principals.clone(), a.resources.clone(), a.context),
        (vec![6], vec![7], 9)
    );
}

#[test]
fn errors() {
    let with_attrs = |attrs: Vec<Field>| Schema {
        ets: vec![std_entry("User", &[], attrs, None)],
        acts: Vec::new(),
    };
    // The record of the attributes is at depth 1000, so a field type of nesting 998 fits
    // (Long at depth 1) and one of 999 does not.
    assert_eq!(
        is_err(compile_tables(&with_attrs(vec![fld(
            "a",
            true,
            nested(998)
        )]))),
        "ok"
    );
    assert_eq!(
        is_err(compile_tables(&with_attrs(vec![fld(
            "a",
            true,
            nested(999)
        )]))),
        "deep"
    );
    assert_eq!(
        is_err(compile_tables(&with_attrs(vec![
            fld("b", true, CedarType::Int),
            fld("a", true, CedarType::Int)
        ]))),
        "unsorted"
    );
    let mut a = act("Action", "view");
    a.entry.ancestors = vec![
        Uid {
            ty: name("Action"),
            eid: Rc::new(b"b".to_vec()),
        },
        Uid {
            ty: name("Action"),
            eid: Rc::new(b"a".to_vec()),
        },
    ];
    let s = Schema {
        ets: Vec::new(),
        acts: vec![a],
    };
    assert_eq!(is_err(compile_tables(&s)), "ancestors");
    // An undeclared ancestor type fails `validateWellFormed` before the tables. The action
    // gives the schema an environment; with none, `validateWellFormed` checks nothing.
    let mut a = act("Action", "view");
    a.entry.applies_to_principal = vec![name("User")];
    a.entry.applies_to_resource = vec![name("User")];
    let mut s = Schema {
        ets: vec![std_entry("User", &[], Vec::new(), None)],
        acts: vec![a],
    };
    assert_eq!(is_err(compile_schema(&s)), "ok");
    s.ets = vec![std_entry("User", &["Nope"], Vec::new(), None)];
    assert_eq!(is_err(compile_schema(&s)), "wf");
    assert_eq!(is_err(compile_tables(&s)), "ok");
}

#[test]
fn no_environment() {
    // The only action applies to no principal type, so the schema has no request environment.
    let mut a = act("Action", "view");
    a.entry.applies_to_resource = vec![name("User")];
    let s = Schema {
        ets: vec![std_entry("User", &[], Vec::new(), None)],
        acts: vec![a],
    };
    assert_eq!(is_err(compile_schema(&s)), "no environment");
    assert_eq!(is_err(compile_tables(&s)), "ok");
    let empty = Schema {
        ets: Vec::new(),
        acts: Vec::new(),
    };
    assert_eq!(is_err(compile_schema(&empty)), "no environment");
}

fn u32le(b: &mut Vec<u8>, n: u32) {
    b.extend_from_slice(&n.to_le_bytes());
}

fn str(b: &mut Vec<u8>, s: &[u8]) {
    u32le(b, s.len() as u32);
    b.extend_from_slice(s);
}

#[test]
fn writers() {
    // Color enum { red }; one action Action::"view" on Color, Color, with no context.
    let mut view = act("Action", "view");
    view.entry.applies_to_principal = vec![name("Color")];
    view.entry.applies_to_resource = vec![name("Color")];
    let s = Schema {
        ets: vec![EtsEntry {
            ty: name("Color"),
            entry: Entry::Enum(vec![b"red".to_vec()]),
        }],
        acts: vec![view],
    };
    // Nodes: 0 the empty record, 1 Color with eids [red].
    let mut t = Vec::new();
    u32le(&mut t, 2);
    t.push(7);
    u32le(&mut t, 0);
    t.push(5);
    str(&mut t, b"Color");
    t.push(1);
    u32le(&mut t, 1);
    str(&mut t, b"red");
    // The entry of Color: eids [red], attrs 0, no ancestors, no tags.
    u32le(&mut t, 1);
    str(&mut t, b"Color");
    t.push(1);
    u32le(&mut t, 1);
    str(&mut t, b"red");
    u32le(&mut t, 0);
    u32le(&mut t, 0);
    t.push(0);
    // The action: uid, no ancestors, principals [1], resources [1], context 0; order [0].
    u32le(&mut t, 1);
    str(&mut t, b"Action");
    str(&mut t, b"view");
    u32le(&mut t, 0);
    u32le(&mut t, 1);
    u32le(&mut t, 1);
    u32le(&mut t, 1);
    u32le(&mut t, 1);
    u32le(&mut t, 0);
    u32le(&mut t, 1);
    u32le(&mut t, 0);
    let tables = match tables_of(&s) {
        Ok(b) => b,
        Err(_) => panic!("tables_of failed"),
    };
    assert_eq!(tables, t);
    let id: Vec<u8> = (0..32).collect();
    let mut want = b"CESC".to_vec();
    u32le(&mut want, 1);
    want.extend_from_slice(&id);
    want.extend_from_slice(&t);
    match compile_schema_encoded(&id, &s) {
        Ok(b) => assert_eq!(b, want),
        Err(_) => panic!("compile_schema_encoded failed"),
    }
    assert_eq!(
        is_err(compile_schema_encoded(&id[..31].to_vec(), &s)),
        "idsize"
    );
    assert_eq!(is_err(wu32(Vec::new(), 1usize << 32)), "u32");
    assert_eq!(is_err(wu32(Vec::new(), (1usize << 32) - 1)), "ok");
    // a compiled schema of `SCHEMA_MAX` bytes is accepted, one byte more is rejected
    assert_eq!(is_err(check_schema_size(vec![0u8; SCHEMA_MAX])), "ok");
    assert_eq!(
        is_err(check_schema_size(vec![0u8; SCHEMA_MAX + 1])),
        "large"
    );
}
