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

//! The arena appenders, the loader and the packing. The expected bytes are worked
//! out by hand from `Arena.lean`, `Load.lean` and `Authorizer.lean:35-51`.

use cedarc_kernel::bytecode::*;
use cedarc_kernel::ext::ipaddr::*;
use cedarc_kernel::ir::*;
use cedarc_kernel::load::*;
use cedarc_kernel::prog::*;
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

fn hint(h: &AttrHint) -> String {
    match h {
        AttrHint::None => "none".into(),
        AttrHint::Pos(i) => format!("pos {i}"),
        AttrHint::Ety(t) => format!("ety {}", String::from_utf8_lossy(&t.id)),
    }
}

#[test]
fn seed_lits_writes_the_layout() {
    let lits = vec![
        Lit::Str(s("ab")),
        Lit::Uid(Uid {
            ty: Name {
                id: Rc::new(s("U")),
                path: Rc::new(vec![s("N")]),
            },
            eid: Rc::new(s("x")),
        }),
        Lit::Ip(IpNet::V4(Cidr4 {
            addr: 0x0A00_0001,
            pre: Some(8),
        })),
        Lit::Ip(IpNet::V6(Cidr6 {
            addr: (5u128 << 64) | 7,
            pre: None,
        })),
    ];
    let (a, refs) = seed_lits(&lits);
    assert_eq!(refs, vec![0, 7, 21, 40]);
    let mut want = vec![2, 2, 0, 0, 0, b'a', b'b'];
    want.extend([3, 4, 0, 0, 0, b'N', b':', b'/', b'U', 1, 0, 0, 0, b'x']);
    want.extend([6, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0x0A, 0, 0, 0, 0]);
    want.extend([6, 1, 128, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(a.data, want);
}

#[test]
fn keep_first_drops_repeats() {
    let ks = vec![s("a"), s("b"), s("a"), s("c"), s("b")];
    assert_eq!(
        keep_first(&ks),
        vec![Some(s("a")), Some(s("b")), None, Some(s("c")), None]
    );
    assert_eq!(keep_first(&Vec::new()), Vec::new());
}

#[test]
fn to_p_instr_resolves_refs_and_hints() {
    let refs = vec![0, 7, 21];
    assert!(matches!(
        to_p_instr(&refs, &Instr::PushUid(1)),
        PInstr::Pshref(3, 7)
    ));
    assert!(matches!(
        to_p_instr(&refs, &Instr::PushStr(5)),
        PInstr::Pshref(2, 0)
    ));
    assert!(matches!(
        to_p_instr(&refs, &Instr::PushIp(2)),
        PInstr::Pshref(6, 21)
    ));
    assert!(matches!(
        to_p_instr(&refs, &Instr::PushNum(NumKind::Datetime, -3)),
        PInstr::Pshnum(8, -3)
    ));
    match to_p_instr(&refs, &Instr::GetAttr(s("a"), AttrHint::Pos(5_000_000_000))) {
        PInstr::Getatr(a, w) => assert_eq!((a, w), (s("a"), 4294967295)),
        _ => panic!(),
    }
    match to_p_instr(&refs, &Instr::GetAttr(s("a"), AttrHint::Pos(3))) {
        PInstr::Getatr(_, w) => assert_eq!(w, 3),
        _ => panic!(),
    }
    match to_p_instr(&refs, &Instr::GetAttr(s("a"), AttrHint::Ety(name("User")))) {
        PInstr::Getatr(_, w) => assert_eq!(w, 4294967295),
        _ => panic!(),
    }
    match to_p_instr(
        &refs,
        &Instr::JmpAct(RequestVar::Action, vec![(1, 10), (9, 11)], 12),
    ) {
        PInstr::Jmpact(RequestVar::Action, tbl, 12) => assert_eq!(tbl, vec![(7, 10), (0, 11)]),
        _ => panic!(),
    }
    match to_p_instr(&refs, &Instr::MkRecord(vec![s("k"), s("k")])) {
        PInstr::Mkrec(ks) => assert_eq!(ks, vec![Some(s("k")), None]),
        _ => panic!(),
    }
    match to_p_instr(
        &refs,
        &Instr::IsType(Name {
            id: Rc::new(s("B")),
            path: Rc::new(vec![s("A")]),
        }),
    ) {
        PInstr::Istype(n) => assert_eq!(n, s("A:/B")),
        _ => panic!(),
    }
    assert!(matches!(
        to_p_instr(&refs, &Instr::Ext(ExtOp::IsInRange(4))),
        PInstr::Iprnge(4)
    ));
}

fn field(a: &str) -> Field {
    Field {
        attr: s(a),
        required: true,
        ty: CedarType::Bool(BoolType::AnyBool),
    }
}

fn ets() -> Vec<EtsEntry> {
    vec![
        EtsEntry {
            ty: name("User"),
            entry: Entry::Standard(StdEntry {
                ancestors: Vec::new(),
                attrs: vec![field("b"), field("a")],
                tags: None,
            }),
        },
        EtsEntry {
            ty: name("Color"),
            entry: Entry::Enum(vec![s("red")]),
        },
    ]
}

#[test]
fn resolve_hint_uses_the_entity_schema() {
    let e = ets();
    let get = |t: &str| match resolve_hint(&e, &Instr::GetAttr(s("a"), AttrHint::Ety(name(t)))) {
        Instr::GetAttr(_, h) => hint(&h),
        _ => panic!(),
    };
    assert_eq!(get("User"), "pos 1");
    assert_eq!(get("Color"), "none");
    assert_eq!(get("Other"), "none");
    match resolve_hint(&e, &Instr::GetAttr(s("a"), AttrHint::Pos(2))) {
        Instr::GetAttr(_, h) => assert_eq!(hint(&h), "pos 2"),
        _ => panic!(),
    }
}

#[test]
fn compile_prog_packs_the_assembled_code() {
    let c = Code::Seq(Box::new(Code::Lit(true)), Box::new(Code::SetRes(0)));
    match compile_prog(&ets(), 1, &c) {
        Ok(p) => {
            assert_eq!(p.nres, 1);
            assert!(p.arena.data.is_empty());
            assert_eq!(p.prog.len(), 2);
            assert!(matches!(p.prog[0], PInstr::Pshbol(true)));
            assert!(matches!(p.prog[1], PInstr::Setres(0)));
        }
        Err(_) => panic!("compile_prog failed"),
    }
}
