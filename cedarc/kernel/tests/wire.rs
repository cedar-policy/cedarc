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

//! The encoder of the compiled policy set. The expected bytes are worked out by hand from
//! `CedarxSpec/Exec/Wire.lean`.

use cedarc_kernel::bytecode::*;
use cedarc_kernel::err::WireErr;
use cedarc_kernel::types::*;
use cedarc_kernel::wire::*;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn enc(i: PInstr) -> Vec<u8> {
    match encode_instr(Vec::new(), &i) {
        Ok(b) => b,
        Err(_) => panic!("encode_instr failed"),
    }
}

#[test]
fn u32_and_str() {
    assert!(matches!(u32(Vec::new(), 4294967295), Ok(b) if b == vec![255, 255, 255, 255]));
    assert!(matches!(
        u32(Vec::new(), 4294967296),
        Err(WireErr::NotU32(4294967296))
    ));
    assert!(matches!(str(vec![9], &s("ab")), Ok(b) if b == vec![9, 2, 0, 0, 0, b'a', b'b']));
}

#[test]
fn instructions() {
    assert_eq!(enc(PInstr::Pshbol(true)), vec![0, 1]);
    assert_eq!(
        enc(PInstr::Pshint(-2)),
        vec![1, 254, 255, 255, 255, 255, 255, 255, 255]
    );
    assert_eq!(enc(PInstr::Pshref(3, 0x0102)), vec![2, 3, 2, 1, 0, 0]);
    assert_eq!(enc(PInstr::Ldvar(RequestVar::Context)), vec![3, 3]);
    assert_eq!(enc(PInstr::Jmpfal(7)), vec![5, 7, 0, 0, 0]);
    assert_eq!(
        enc(PInstr::Istype(s("A:/B"))),
        vec![11, 4, 0, 0, 0, b'A', b':', b'/', b'B']
    );
    assert_eq!(
        enc(PInstr::Strlik(vec![
            LikePatElem::Star,
            LikePatElem::JustChar(0x1F600)
        ])),
        vec![12, 2, 0, 0, 0, 0, 1, 0x00, 0xF6, 0x01, 0]
    );
    assert_eq!(
        enc(PInstr::Getatr(s("a"), 4294967295)),
        vec![25, 1, 0, 0, 0, b'a', 255, 255, 255, 255]
    );
    assert_eq!(
        enc(PInstr::Hasatc(s("a"), vec![s("b")])),
        vec![27, 2, 0, 0, 0, 1, 0, 0, 0, b'a', 1, 0, 0, 0, b'b']
    );
    assert_eq!(
        enc(PInstr::Mkrec(vec![Some(s("k")), None])),
        vec![29, 2, 0, 0, 0, 1, 1, 0, 0, 0, b'k', 0]
    );
    assert_eq!(enc(PInstr::Errhlt(Error::ExtensionError)), vec![47, 5]);
    assert_eq!(
        enc(PInstr::Jmpact(RequestVar::Action, vec![(4, 9)], 2)),
        vec![56, 1, 0, 0, 0, 4, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0]
    );
    assert_eq!(
        enc(PInstr::Jmpact(RequestVar::Resource, vec![], 1)),
        vec![61, 2, 0, 0, 0, 0, 1, 0, 0, 0]
    );
    assert!(matches!(
        encode_instr(Vec::new(), &PInstr::Jmpact(RequestVar::Context, vec![], 1)),
        Err(WireErr::JmpactContext)
    ));
    assert!(matches!(
        encode_instr(
            Vec::new(),
            &PInstr::Jmpact(RequestVar::Action, vec![(0, 1 << 33)], 1)
        ),
        Err(WireErr::NotU32(_))
    ));
    assert_eq!(
        enc(PInstr::Pshnum(8, 1)),
        vec![57, 8, 1, 0, 0, 0, 0, 0, 0, 0]
    );
    assert_eq!(enc(PInstr::Dumsec), vec![58]);
    assert_eq!(enc(PInstr::Dusecs), vec![36]);
}

fn md(sections: Vec<(u32, Vec<u8>)>) -> Metadata {
    Metadata {
        hash: vec![0xAA; 32],
        schema_id: vec![0; 32],
        payload: s("p"),
        sections,
    }
}

fn cps(prog: PProg) -> PCompiledPolicySet {
    PCompiledPolicySet {
        kind: Kind::Decision,
        prog,
        policies: vec![(s("p0"), Effect::Forbid)],
        templates: Vec::new(),
        links: Vec::new(),
        forbids: None,
        links_digest: Vec::new(),
    }
}

#[test]
fn policy_set() {
    let prog = PProg {
        prog: vec![PInstr::Retval],
        arena: Arena { data: vec![7] },
        nres: 1,
    };
    let b = match encode_policy_set(&md(vec![(2, vec![5])]), &cps(prog)) {
        Ok(b) => b,
        Err(_) => panic!("encode_policy_set failed"),
    };
    let mut want = s("CEPA");
    want.extend([1, 0, 0, 0]);
    want.extend([0xAA; 32]);
    want.extend([0; 32]);
    want.extend([1, 0, 0, 0, b'p']);
    want.extend([1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 5]);
    want.extend([1, 0, 0, 0, 2, 0, 0, 0, b'p', b'0', 1]);
    want.push(1);
    want.extend([1, 0, 0, 0, 1, 0, 0, 0, 7, 1, 0, 0, 0, 7]);
    assert_eq!(b, want);
}

#[test]
fn policy_set_errors() {
    let prog = || PProg {
        prog: Vec::new(),
        arena: Arena { data: Vec::new() },
        nres: 0,
    };
    assert!(matches!(
        encode_policy_set(&md(vec![(0x80000001, Vec::new())]), &cps(prog())),
        Err(WireErr::CriticalSection)
    ));
    let mut m = md(Vec::new());
    m.hash = vec![0; 31];
    assert!(matches!(
        encode_policy_set(&m, &cps(prog())),
        Err(WireErr::HashSize(31, 32))
    ));
}

fn empty_prog() -> PProg {
    PProg {
        prog: Vec::new(),
        arena: Arena { data: Vec::new() },
        nres: 0,
    }
}

fn uid(ty: &str, eid: &str) -> Uid {
    Uid {
        ty: Name {
            id: Rc::new(s(ty)),
            path: Rc::new(Vec::new()),
        },
        eid: Rc::new(s(eid)),
    }
}

fn with_template(kind: Kind) -> PCompiledPolicySet {
    PCompiledPolicySet {
        kind,
        prog: empty_prog(),
        policies: vec![(s("l"), Effect::Permit)],
        templates: vec![PTemplate {
            id: s("t"),
            effect: Effect::Permit,
            ptest: SlotTest::Eq,
            rtest: SlotTest::None,
            prog: empty_prog(),
        }],
        links: vec![PLink {
            id: s("l"),
            tpl: 0,
            uids: vec![uid("User", "a")],
        }],
        forbids: None,
        links_digest: vec![7; 32],
    }
}

#[test]
fn bytes_order() {
    assert!(bytes_le(&Vec::new(), &vec![1]));
    assert!(!bytes_le(&vec![1], &Vec::new()));
    assert!(bytes_le(&vec![1, 2], &vec![1, 3]));
    assert!(!bytes_le(&vec![2], &vec![1, 9]));
    assert!(bytes_le(&vec![1, 2], &vec![1, 2]));
    assert_eq!(
        dedup_adj(&vec![vec![1], vec![1], vec![2], vec![1]]),
        vec![vec![1], vec![2], vec![1]]
    );
}

#[test]
fn link_types() {
    let es = vec![(
        vec![s("?principal")],
        vec![vec![s("User")], vec![s("Admin")], vec![s("User")]],
    )];
    let b = match encode_link_types(&es) {
        Ok(b) => b,
        Err(_) => panic!("encode_link_types failed"),
    };
    let mut want = vec![1, 0, 0, 0, 10, 0, 0, 0];
    want.extend(s("?principal"));
    want.extend([2, 0, 0, 0, 4, 0, 0, 0]);
    want.extend(s("User"));
    want.extend([5, 0, 0, 0]);
    want.extend(s("Admin"));
    assert_eq!(b, want);
}

#[test]
fn links_section() {
    let c = with_template(Kind::Full);
    let b = match encode_links(&c) {
        Ok(b) => b,
        Err(_) => panic!("encode_links failed"),
    };
    let mut want = vec![7; 32];
    want.extend([1, 0, 0, 0, 1, 0, 0, 0, b't', 0, 1, 0, 12, 0, 0, 0]);
    want.extend([0; 12]);
    want.extend([1, 0, 0, 0, 1, 0, 0, 0, b'l', 0, 0, 0, 0, 4, 0, 0, 0]);
    want.extend(s("User"));
    want.extend([1, 0, 0, 0, b'a']);
    assert_eq!(b, want);
    let mut di = vec![1, 0, 0, 0, b'l', 1, 0, 0, 0, b't', 1, 0, 0, 0, 4, 0, 0, 0];
    di.extend(s("User"));
    di.extend([1, 0, 0, 0, b'a']);
    assert!(matches!(links_digest_input(&c), Ok(x) if x == di));
    let mut out = c;
    out.links[0].tpl = 1;
    assert!(matches!(links_digest_input(&out), Err(WireErr::TplRange(id, 1)) if id == s("l")));
    assert!(matches!(
        encode_links(&with_template(Kind::Decision)),
        Err(WireErr::NoForbids)
    ));
    let mut dec = with_template(Kind::Decision);
    dec.forbids = Some(empty_prog());
    assert!(matches!(encode_links(&dec), Ok(x) if x.len() == want.len() + 12));
    let mut short = with_template(Kind::Full);
    short.links_digest = vec![7; 31];
    assert!(matches!(encode_links(&short), Err(WireErr::DigestSize(31))));
}

#[test]
fn policy_set_with_templates() {
    let c = with_template(Kind::Full);
    let lb = match encode_links(&c) {
        Ok(b) => b,
        Err(_) => panic!("encode_links failed"),
    };
    let b = match encode_policy_set(&md(vec![(2, vec![5])]), &c) {
        Ok(b) => b,
        Err(_) => panic!("encode_policy_set failed"),
    };
    let mut plain = with_template(Kind::Full);
    plain.templates = Vec::new();
    let m = md(vec![(2, vec![5]), (SECTION_LINKS, lb)]);
    assert!(matches!(
        encode_policy_set(&m, &plain),
        Err(WireErr::CriticalSection)
    ));
    match encode_set_body(&m, &plain) {
        Ok(want) => assert_eq!(b, want),
        Err(_) => panic!("encode_set_body failed"),
    }
}

#[test]
fn policy_set_size() {
    // a compiled policy set of `POLICY_SET_MAX` bytes is accepted, one byte more is rejected
    let b = vec![0u8; POLICY_SET_MAX];
    assert!(matches!(check_policy_set_size(b), Ok(b) if b.len() == POLICY_SET_MAX));
    assert!(matches!(
        check_policy_set_size(vec![0u8; POLICY_SET_MAX + 1]),
        Err(WireErr::SetTooLarge(n)) if n == POLICY_SET_MAX + 1
    ));
}
