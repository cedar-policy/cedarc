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

//! The compiled policy set readers of `relink.rs` on bytes laid out by hand after
//! `CedarxSpec/Exec/Wire.lean` (`encodeLinks`, `encodeLinkTypes`), for the paths the
//! compiled policy sets of `cedarc` do not take: each error of `Relink.lean:97-237`. The compiled policy sets the
//! Lean `cedarc` writes are read in `cedarc/tests/relink_read.rs`. The checks and writers
//! of `Relink.lean`: the order of the errors of `freshCheck` and
//! `relinkCheck`, `addedRow`, and the bytes of `encodeRawLinks` and `encodeHeader`; the
//! relink of the compiled policy sets of the Lean compiler is in `cedarc/tests/relink_write.rs`.

use cedarc_kernel::bytecode::{Kind, PLink, SlotTest};
use cedarc_kernel::err::{ReadErr, RelinkErr, WireErr};
use cedarc_kernel::relink::*;
use cedarc_kernel::schema_tables::{CompiledSchema, Eids, EntityEntry};
use cedarc_kernel::tinput::TemplateLinkedPolicy;
use cedarc_kernel::types::{Effect, Name, Uid};
use std::rc::Rc;

fn w32(b: &mut Vec<u8>, n: u32) {
    b.extend_from_slice(&n.to_le_bytes());
}

fn wstr(b: &mut Vec<u8>, s: &[u8]) {
    w32(b, s.len() as u32);
    b.extend_from_slice(s);
}

fn section(b: &mut Vec<u8>, id: u32, s: &[u8]) {
    w32(b, id);
    wstr(b, s);
}

fn tpl(id: &[u8], effect: Effect, ptest: SlotTest, rtest: SlotTest) -> RawTemplate {
    RawTemplate {
        id: id.to_vec(),
        effect,
        ptest,
        rtest,
        block: Vec::new(),
    }
}

#[test]
fn sections() {
    let mut b = Vec::new();
    section(&mut b, 1, b"a");
    section(&mut b, 2, b"bc");
    section(&mut b, 0x80000001, b"L");
    match rd_sections(&b, 3, 0) {
        Ok(((ss, Some(l)), q)) => {
            assert_eq!(q, b.len());
            assert_eq!(l, b"L".to_vec());
            assert_eq!(ss.len(), 2);
            assert!(ss[0].0 == 1 && ss[0].1 == b"a".to_vec() && ss[1].0 == 2);
        }
        _ => panic!("rd_sections failed"),
    }
    assert!(matches!(rd_sections(&b, 2, 0), Ok(((_, None), _))));
    let mut b = Vec::new();
    section(&mut b, 2, b"");
    section(&mut b, 2, b"");
    assert!(matches!(
        rd_sections(&b, 2, 0),
        Err(ReadErr::SectionOrder(2, 8))
    ));
    let mut b = Vec::new();
    section(&mut b, 0, b"");
    assert!(matches!(
        rd_sections(&b, 1, 0),
        Err(ReadErr::SectionOrder(0, 0))
    ));
    let mut b = Vec::new();
    section(&mut b, 1, b"");
    section(&mut b, 0x80000002, b"");
    assert!(matches!(
        rd_sections(&b, 2, 0),
        Err(ReadErr::CriticalSection(0x80000002, 8))
    ));
}

#[test]
fn templates_and_rows() {
    let mut b = Vec::new();
    wstr(&mut b, b"t");
    b.extend_from_slice(&[1, 0, 2]);
    wstr(&mut b, &[9, 9]);
    match rd_template(&b, 0) {
        Ok((t, q)) => {
            assert_eq!(q, b.len());
            assert!(t.id == b"t".to_vec() && matches!(t.effect, Effect::Forbid));
            assert!(matches!(
                (t.ptest, t.rtest),
                (SlotTest::None, SlotTest::Mem)
            ));
            assert_eq!(t.block, vec![9, 9]);
        }
        _ => panic!("rd_template failed"),
    }
    let mut b = Vec::new();
    wstr(&mut b, b"t");
    b.extend_from_slice(&[0, 0, 0]);
    assert!(matches!(rd_template(&b, 0), Err(ReadErr::NoSlot(ref id)) if *id == b"t".to_vec()));
    b[6] = 3;
    assert!(matches!(rd_template(&b, 0), Err(ReadErr::SlotTestCode(3))));
    b[5] = 2;
    assert!(matches!(rd_template(&b, 0), Err(ReadErr::EffectCode(2))));
    let ts = vec![tpl(b"t", Effect::Permit, SlotTest::Eq, SlotTest::Mem)];
    let mut b = Vec::new();
    wstr(&mut b, b"l");
    w32(&mut b, 0);
    for eid in [b"x", b"y"] {
        wstr(&mut b, b"User");
        wstr(&mut b, eid);
    }
    match rd_row(&b, &ts, 0) {
        Ok((r, q)) => assert!(
            q == b.len() && r.tpl == 0 && r.uids.len() == 2 && *r.uids[1].eid == b"y".to_vec()
        ),
        _ => panic!("rd_row failed"),
    }
    b[5] = 1;
    assert!(matches!(
        rd_row(&b, &ts, 0),
        Err(ReadErr::TemplateIndex(_, 1, 1))
    ));
    assert!(matches!(rd_kind(&vec![1], 0), Ok((Kind::Decision, 1))));
    assert!(matches!(rd_kind(&vec![2], 0), Err(ReadErr::KindCode(2))));
}

/// A links section with one template (one slot) and `nl` rows; `tail` is appended.
fn links_bytes(nt: u32, nl: u32, tail: &[u8]) -> Vec<u8> {
    let mut b = vec![5; 32];
    w32(&mut b, nt);
    if nt > 0 {
        wstr(&mut b, b"t");
        b.extend_from_slice(&[1, 1, 0]);
        wstr(&mut b, &[]);
    }
    w32(&mut b, nl);
    for _ in 0..nl {
        wstr(&mut b, b"l");
        w32(&mut b, 0);
        wstr(&mut b, b"User");
        wstr(&mut b, b"x");
    }
    b.extend_from_slice(tail);
    b
}

#[test]
fn links() {
    match rd_links(&links_bytes(1, 1, &[]), &Kind::Full, 1, 0) {
        Ok((l, _)) => assert!(
            l.digest == vec![5; 32]
                && l.templates.len() == 1
                && l.rows.len() == 1
                && l.forbids.is_empty()
        ),
        _ => panic!("rd_links failed"),
    }
    match rd_links(&links_bytes(1, 1, &[7, 8]), &Kind::Decision, 1, 0) {
        Ok((l, _)) => assert_eq!(l.forbids, vec![7, 8]),
        _ => panic!("rd_links failed"),
    }
    let n = links_bytes(1, 1, &[]).len();
    assert!(
        matches!(rd_links(&links_bytes(1, 1, &[7]), &Kind::Full, 1, 0), Err(ReadErr::Trailing(1, p)) if p == n)
    );
    assert!(matches!(
        rd_links(&links_bytes(0, 0, &[]), &Kind::Full, 1, 0),
        Err(ReadErr::NoTemplate)
    ));
    assert!(matches!(
        rd_links(&links_bytes(1, 2, &[]), &Kind::Full, 1, 0),
        Err(ReadErr::TooManyLinks(2, 1))
    ));
}

#[test]
fn header() {
    let mut ls = match rd_links(&links_bytes(1, 1, &[]), &Kind::Full, 2, 0) {
        Ok((l, _)) => l,
        _ => panic!("rd_links failed"),
    };
    let ps = vec![
        (b"s".to_vec(), Effect::Permit),
        (b"l".to_vec(), Effect::Forbid),
    ];
    assert!(header_links_ok(&ps, &ls));
    let ps2 = vec![
        (b"s".to_vec(), Effect::Permit),
        (b"l".to_vec(), Effect::Permit),
    ];
    assert!(!header_links_ok(&ps2, &ls));
    assert!(!header_links_ok(
        &vec![(b"s".to_vec(), Effect::Permit)],
        &ls
    ));
    ls.rows.push(PLink {
        id: b"m".to_vec(),
        tpl: 7,
        uids: Vec::new(),
    });
    let ps3 = vec![
        (b"l".to_vec(), Effect::Forbid),
        (b"m".to_vec(), Effect::Permit),
    ];
    assert!(header_links_ok(&ps3, &ls));
    assert!(!header_links_ok(
        &vec![(b"l".to_vec(), Effect::Forbid)],
        &ls
    ));
}

#[test]
fn link_types() {
    let ts = vec![tpl(b"t", Effect::Permit, SlotTest::Eq, SlotTest::Mem)];
    let sig = |b: &mut Vec<u8>, p: &[u8], r: &[u8]| {
        wstr(b, p);
        wstr(b, r);
    };
    let mut b = Vec::new();
    w32(&mut b, 1);
    wstr(&mut b, b"?principal");
    wstr(&mut b, b"?resource");
    w32(&mut b, 2);
    sig(&mut b, b"A", b"B");
    sig(&mut b, b"A", b"C");
    match decode_link_types(&b, &ts) {
        Ok(es) => {
            assert_eq!(es.len(), 1);
            assert_eq!(es[0].0, vec![b"?principal".to_vec(), b"?resource".to_vec()]);
            assert!(es[0].1.len() == 2 && es[0].1[1][1].id.as_slice() == b"C");
        }
        _ => panic!("decode_link_types failed"),
    }
    let mut c = b.clone();
    c.push(0);
    assert!(matches!(
        decode_link_types(&c, &ts),
        Err(ReadErr::Trailing(1, _))
    ));
    let mut c = b.clone();
    c[0] = 2;
    assert!(matches!(
        decode_link_types(&c, &ts),
        Err(ReadErr::LinkTypesCount(2, 1))
    ));
    let mut c = Vec::new();
    w32(&mut c, 1);
    wstr(&mut c, b"?principal");
    wstr(&mut c, b"?resource");
    w32(&mut c, 2);
    let p = c.len() + 10;
    sig(&mut c, b"A", b"C");
    sig(&mut c, b"A", b"C");
    assert!(matches!(decode_link_types(&c, &ts), Err(ReadErr::SigOrder(q)) if q == p));
}

#[test]
fn extract() {
    let s = vec![1, 2, 3, 4];
    assert_eq!(extract_range(&s, 1, 3), vec![2, 3]);
    assert_eq!(extract_range(&s, 2, 9), vec![3, 4]);
    assert!(extract_range(&s, 3, 2).is_empty() && extract_range(&s, 5, 9).is_empty());
}

fn ids(xs: &[&str]) -> Vec<Vec<u8>> {
    xs.iter().map(|x| x.as_bytes().to_vec()).collect()
}

#[test]
fn fresh() {
    let (st, ts, kept) = (ids(&["s"]), ids(&["t"]), ids(&["k"]));
    assert!(fresh_check(&st, &ts, &kept, &ids(&["a", "b"])).is_ok());
    // `as.contains a` comes first: `s` twice is `AddedTwice`, not `IsStatic`.
    assert!(
        matches!(fresh_check(&st, &ts, &kept, &ids(&["s", "s"])), Err(RelinkErr::AddedTwice(a)) if a == b"s")
    );
    assert!(
        matches!(fresh_check(&st, &ts, &kept, &ids(&["a", "s"])), Err(RelinkErr::IsStatic(a)) if a == b"s")
    );
    assert!(
        matches!(fresh_check(&st, &ts, &kept, &ids(&["t"])), Err(RelinkErr::IsTemplate(a)) if a == b"t")
    );
    assert!(
        matches!(fresh_check(&st, &ts, &kept, &ids(&["k"])), Err(RelinkErr::IsLink(a)) if a == b"k")
    );
}

fn name(id: &str) -> Name {
    Name {
        id: Rc::new(id.as_bytes().to_vec()),
        path: Rc::new(Vec::new()),
    }
}

fn uid(ty: &str, eid: &str) -> Uid {
    Uid {
        ty: name(ty),
        eid: Rc::new(eid.as_bytes().to_vec()),
    }
}

fn row(id: &str, tpl: usize) -> PLink {
    PLink {
        id: id.as_bytes().to_vec(),
        tpl,
        uids: vec![uid("U", "u")],
    }
}

fn split(policies: &[(&str, Effect)], rows: Vec<PLink>) -> Split {
    Split {
        md: cedarc_kernel::bytecode::Metadata {
            hash: vec![0; 32],
            schema_id: vec![0; 32],
            payload: Vec::new(),
            sections: Vec::new(),
        },
        policies: policies
            .iter()
            .map(|(i, e)| {
                (
                    i.as_bytes().to_vec(),
                    match e {
                        Effect::Permit => Effect::Permit,
                        Effect::Forbid => Effect::Forbid,
                    },
                )
            })
            .collect(),
        kind: Kind::Full,
        prog: Vec::new(),
        links: RawLinks {
            digest: vec![0; 32],
            templates: vec![tpl(b"t", Effect::Permit, SlotTest::Eq, SlotTest::None)],
            rows,
            forbids: Vec::new(),
        },
    }
}

fn link(id: &str, tid: &str, env: Vec<(&str, Uid)>) -> TemplateLinkedPolicy {
    TemplateLinkedPolicy {
        id: id.as_bytes().to_vec(),
        template_id: tid.as_bytes().to_vec(),
        slot_env: env
            .into_iter()
            .map(|(s, u)| (s.as_bytes().to_vec(), u))
            .collect(),
    }
}

#[test]
fn checks() {
    let sp = split(
        &[
            ("s", Effect::Permit),
            ("l1", Effect::Permit),
            ("l2", Effect::Permit),
        ],
        vec![row("l1", 0), row("l2", 0)],
    );
    assert!(
        matches!(relink_check(&sp, &Vec::new(), &ids(&["l3"])), Err(RelinkErr::NotInPolicySet(r)) if r == b"l3")
    );
    // The statics are the header entries before the rows: `s`, not `l1`.
    assert!(matches!(
        relink_check(&sp, &vec![link("s", "t", vec![])], &Vec::new()),
        Err(RelinkErr::IsStatic(_))
    ));
    assert!(matches!(
        relink_check(&sp, &vec![link("l1", "t", vec![])], &Vec::new()),
        Err(RelinkErr::IsLink(_))
    ));
    assert!(relink_check(&sp, &vec![link("l1", "t", vec![])], &ids(&["l1"])).is_ok());
    assert!(matches!(
        relink_check(&sp, &vec![link("t", "t", vec![])], &Vec::new()),
        Err(RelinkErr::IsTemplate(_))
    ));
    let rows = new_rows(&sp.links.rows, &ids(&["l1"]), &vec![row("l3", 0)]);
    assert_eq!(
        rows.iter().map(|r| r.id.clone()).collect::<Vec<_>>(),
        ids(&["l2", "l3"])
    );
}

#[test]
fn added() {
    let ts = vec![tpl(b"t", Effect::Permit, SlotTest::Eq, SlotTest::None)];
    let lt = vec![(ids(&["?principal"]), vec![vec![name("U")]])];
    let cs = CompiledSchema {
        nodes: Vec::new(),
        ets: vec![EntityEntry {
            ety: name("U"),
            eids: Eids::Any,
            attrs: 0,
            ancestors: Vec::new(),
            tags: None,
        }],
        acts: Vec::new(),
    };
    match added_row(
        &ts,
        &lt,
        &cs,
        &link("a", "t", vec![("?principal", uid("U", "x"))]),
    ) {
        Ok(r) => assert!(r.id == b"a" && r.tpl == 0 && r.uids.len() == 1),
        Err(_) => panic!("added_row fails"),
    }
    assert!(
        matches!(added_row(&ts, &lt, &cs, &link("a", "u", vec![])), Err(RelinkErr::TemplateNotFound(t)) if t == b"u")
    );
    assert!(
        matches!(added_row(&ts, &lt, &cs, &link("a", "t", vec![])), Err(RelinkErr::MissingSlot(a, s)) if a == b"a" && s == b"?principal")
    );
    assert!(matches!(
        added_row(
            &ts,
            &lt,
            &cs,
            &link("a", "t", vec![("?principal", uid("V", "x"))])
        ),
        Err(RelinkErr::InvalidUid(..))
    ));
    let lt2 = vec![(ids(&["?principal"]), vec![vec![name("W")]])];
    assert!(matches!(
        added_row(
            &ts,
            &lt2,
            &cs,
            &link("a", "t", vec![("?principal", uid("U", "x"))])
        ),
        Err(RelinkErr::LinkNotValid(_))
    ));
    assert!(matches!(
        added_row(&ts, &Vec::new(), &cs, &link("a", "t", vec![])),
        Err(RelinkErr::NoLinkTypesFor(_))
    ));
}

#[test]
fn writers() {
    let mut t = tpl(b"t", Effect::Forbid, SlotTest::Eq, SlotTest::Mem);
    t.block = b"BLK".to_vec();
    let d = vec![7u8; 32];
    let b = match encode_raw_links(&d, &vec![t], &vec![row("l", 0)], &b"F".to_vec()) {
        Ok(b) => b,
        Err(_) => panic!("encode_raw_links fails"),
    };
    let mut e = d.clone();
    w32(&mut e, 1);
    wstr(&mut e, b"t");
    e.extend_from_slice(&[1, 1, 2]);
    wstr(&mut e, b"BLK");
    w32(&mut e, 1);
    wstr(&mut e, b"l");
    w32(&mut e, 0);
    wstr(&mut e, b"U");
    wstr(&mut e, b"u");
    e.push(b'F');
    assert_eq!(b, e);
    assert!(matches!(
        encode_raw_links(&vec![0; 3], &Vec::new(), &Vec::new(), &Vec::new()),
        Err(WireErr::DigestSize(3))
    ));
    let h = match encode_header(Vec::new(), &vec![(b"p".to_vec(), Effect::Forbid)]) {
        Ok(h) => h,
        Err(_) => panic!("encode_header fails"),
    };
    let mut e = Vec::new();
    w32(&mut e, 1);
    wstr(&mut e, b"p");
    e.push(1);
    assert_eq!(h, e);
}
