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

//! The merge sort, the name and key encodings and the assembler. The expected
//! values are worked out by hand from `List.mergeSort` and `Assemble.lean`.

use cedarc_kernel::arena::*;
use cedarc_kernel::assemble::*;
use cedarc_kernel::bytecode::*;
use cedarc_kernel::ir::*;
use cedarc_kernel::sort::*;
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

fn var(v: &RequestVar) -> &'static str {
    match v {
        RequestVar::Principal => "principal",
        RequestVar::Action => "action",
        RequestVar::Resource => "resource",
        RequestVar::Context => "context",
    }
}

fn show(i: &Instr) -> String {
    match i {
        Instr::PushBool(b) => format!("bool {b}"),
        Instr::PushUid(r) => format!("uid {r}"),
        Instr::LoadVar(v) => format!("load {}", var(v)),
        Instr::Jmp(t) => format!("jmp {t}"),
        Instr::JmpIfFalse(t) => format!("jf {t}"),
        Instr::JmpAct(v, tbl, d) => format!("act {} {tbl:?} {d}", var(v)),
        Instr::IsType(n) => format!("is {}", String::from_utf8_lossy(&n.id)),
        Instr::Eq => "eq".into(),
        Instr::SetRes(k) => format!("res {k}"),
        Instr::TryBeg(t) => format!("try {t}"),
        Instr::TryEnd => "tryend".into(),
        Instr::Halt => "halt".into(),
        _ => "?".into(),
    }
}

fn code(c: &Code) -> (Vec<Lit>, Vec<String>) {
    match assemble(0, c) {
        Ok(p) => (p.lits, p.instrs.iter().map(show).collect()),
        Err(_) => panic!("assemble failed"),
    }
}

struct FstLe;

impl Le<(u32, char)> for FstLe {
    fn le(&self, x: &(u32, char), y: &(u32, char)) -> bool {
        x.0 <= y.0
    }
    fn dup(&self, x: &(u32, char)) -> (u32, char) {
        *x
    }
}

#[test]
fn merge_sort_is_stable() {
    let xs = vec![(3, 'a'), (1, 'b'), (3, 'c'), (2, 'd'), (1, 'e')];
    let ys = merge_sort(&FstLe, &xs);
    assert_eq!(ys, vec![(1, 'b'), (1, 'e'), (2, 'd'), (3, 'a'), (3, 'c')]);
    assert_eq!(merge_sort(&FstLe, &Vec::new()), Vec::new());
    assert_eq!(merge_sort(&FstLe, &vec![(7, 'x')]), vec![(7, 'x')]);
}

#[test]
fn names_and_keys() {
    let n = Name {
        id: Rc::new(s("C")),
        path: Rc::new(vec![s("A:B")]),
    };
    assert_eq!(enc_name(&n), s("A::B:/C"));
    let k = uid_key(&uid("User", "a"));
    assert_eq!(
        k,
        vec![4, 0, 0, 0, b'U', b's', b'e', b'r', 1, 0, 0, 0, b'a']
    );
    let l: Vec<u8> = (0..13).collect();
    let w0 = u64::from_le_bytes([0, 1, 2, 3, 4, 5, 6, 7]);
    let fp = u64::from_le_bytes([5, 6, 7, 8, 9, 10, 11, 12]);
    assert_eq!(key_view(&l), vec![fp, 13, w0]);
    assert_eq!(key_view(&vec![1, 2]), vec![0, 2]);
    assert!(nats_le(&vec![1, 2], &vec![1, 2, 0]));
    assert!(!nats_le(&vec![1, 2, 0], &vec![1, 2]));
    assert!(nats_le(&vec![1, 5], &vec![2, 0]));
}

#[test]
fn canon_tbl_dedups_and_sorts() {
    let lits = vec![
        Lit::Uid(uid("User", "b")),
        Lit::Uid(uid("User", "a")),
        Lit::Str(s("s")),
    ];
    // The first entry of each UID, sorted by the key view: the eid is the high byte of the
    // fingerprint, so "a" comes first.
    assert_eq!(
        canon_tbl(&lits, &vec![(0, 5), (1, 6), (0, 7)]),
        vec![(1, 6), (0, 5)]
    );
    // A table with a non-UID literal is unchanged.
    assert_eq!(
        canon_tbl(&lits, &vec![(0, 5), (2, 1), (0, 7)]),
        vec![(0, 5), (2, 1), (0, 7)]
    );
}

#[test]
fn assemble_control_flow() {
    let (_, c) = code(&Code::Cond(Box::new(Code::Lit(true)), Box::new(Code::Halt)));
    assert_eq!(c, vec!["jf 3", "bool true", "jmp 4", "halt"]);
    let (_, c) = code(&Code::Handle(Box::new(Code::Halt), Box::new(Code::Skip)));
    assert_eq!(c, vec!["try 4", "halt", "tryend", "jmp 4"]);
    let (lits, c) = code(&Code::ActionEq(uid("Action", "view")));
    assert_eq!(
        (lits.len(), c),
        (1, vec!["load action".into(), "uid 0".into(), "eq".into()])
    );
    let (_, c) = code(&Code::TypeIs(
        RequestVar::Principal,
        name("User"),
        Box::new(Code::Lit(true)),
        Box::new(Code::Lit(false)),
    ));
    assert_eq!(
        c,
        vec![
            "load principal",
            "is User",
            "jf 5",
            "bool true",
            "jmp 6",
            "bool false"
        ]
    );
}

#[test]
fn assemble_joins_uid_in_chain() {
    // uidIn action [b] (res 0) (uidIn action [a, b] (res 1) skip): the inner `uidIn` joins
    // the head of the outer one; `b` keeps its first target, and the table is sorted.
    let inner = Code::UidIn(
        RequestVar::Action,
        vec![uid("Action", "a"), uid("Action", "b")],
        Box::new(Code::SetRes(1)),
        Box::new(Code::Skip),
    );
    let c = Code::UidIn(
        RequestVar::Action,
        vec![uid("Action", "b")],
        Box::new(Code::SetRes(0)),
        Box::new(inner),
    );
    let (lits, c) = code(&c);
    assert_eq!(lits.len(), 2);
    assert_eq!(
        c,
        vec![
            "act action [(1, 3), (0, 1)] 5",
            "res 0",
            "jmp 5",
            "res 1",
            "jmp 5"
        ]
    );
    // With a different variable the `els` branch keeps its own head.
    let inner = Code::UidIn(
        RequestVar::Principal,
        vec![uid("User", "a")],
        Box::new(Code::SetRes(1)),
        Box::new(Code::Skip),
    );
    let c = Code::UidIn(
        RequestVar::Action,
        vec![uid("Action", "b")],
        Box::new(Code::SetRes(0)),
        Box::new(inner),
    );
    let (_, c) = code(&c);
    assert_eq!(
        c,
        vec![
            "act action [(0, 1)] 3",
            "res 0",
            "jmp 6",
            "act principal [(1, 4)] 6",
            "res 1",
            "jmp 6"
        ]
    );
}
