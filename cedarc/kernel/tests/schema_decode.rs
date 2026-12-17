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

//! The readers and the compiled-schema decoder, on bytes laid out by hand after
//! `CedarcSpec/Exec/SchemaCheck.lean` (`encodeSchema`). The 52 compiled schemas the Lean
//! `cedarc --schema` writes are decoded in `cedarc/tests/schema_decode.rs`.

use cedarc_kernel::err::ReadErr;
use cedarc_kernel::read::*;
use cedarc_kernel::schema_decode::*;
use cedarc_kernel::schema_tables::*;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn w32(b: &mut Vec<u8>, n: u32) {
    b.extend_from_slice(&n.to_le_bytes());
}

fn wstr(b: &mut Vec<u8>, s: &[u8]) {
    w32(b, s.len() as u32);
    b.extend_from_slice(s);
}

fn name(id: &str) -> Name {
    Name {
        id: Rc::new(id.as_bytes().to_vec()),
        path: Rc::new(Vec::new()),
    }
}

/// A schema with a node of each code, one entity type `A::User` (an enum of `alice`,
/// with tags) and two actions `Action::"b"`, `Action::"a"` (order `[1, 0]`, as `"a"`
/// sorts first). `order` replaces the order list, `tail` is appended.
fn schema_bytes(order: &[u32], tail: &[u8]) -> Vec<u8> {
    let mut b = b"CESC".to_vec();
    w32(&mut b, 1);
    b.extend_from_slice(&[7; 32]);
    w32(&mut b, 12);
    for c in [0u8, 1, 2, 3, 4] {
        b.push(c);
    }
    b.push(5);
    wstr(&mut b, b"A:/User");
    b.push(1);
    w32(&mut b, 1);
    wstr(&mut b, b"alice");
    b.push(6);
    w32(&mut b, 3);
    b.push(7);
    w32(&mut b, 1);
    wstr(&mut b, b"k");
    b.push(1);
    w32(&mut b, 4);
    for c in [8u8, 9, 10, 11] {
        b.push(c);
    }
    w32(&mut b, 1);
    wstr(&mut b, b"A:/User");
    b.push(1);
    w32(&mut b, 1);
    wstr(&mut b, b"alice");
    w32(&mut b, 7);
    w32(&mut b, 1);
    w32(&mut b, 5);
    b.push(1);
    w32(&mut b, 4);
    w32(&mut b, 2);
    for (eid, anc) in [(b"b", true), (b"a", false)] {
        wstr(&mut b, b"Action");
        wstr(&mut b, eid);
        if anc {
            w32(&mut b, 1);
            wstr(&mut b, b"Action");
            wstr(&mut b, b"a");
        } else {
            w32(&mut b, 0);
        }
        w32(&mut b, 1);
        w32(&mut b, 5);
        w32(&mut b, 0);
        w32(&mut b, 7);
    }
    w32(&mut b, order.len() as u32);
    for &i in order {
        w32(&mut b, i);
    }
    b.extend_from_slice(tail);
    b
}

#[test]
fn readers() {
    assert!(matches!(u8(&vec![9], 0), Ok((9, 1))));
    assert!(matches!(u8(&vec![9], 1), Err(ReadErr::Truncated(1))));
    assert!(matches!(u32(&vec![0, 1, 2, 3, 4], 1), Ok((0x04030201, 5))));
    assert!(matches!(
        u32(&vec![0, 1, 2], 0),
        Err(ReadErr::TruncatedU32(0))
    ));
    assert!(matches!(u32(&vec![0], 5), Err(ReadErr::TruncatedU32(5))));
    assert!(matches!(bytes(&vec![1, 2, 3], 2, 1), Ok((ref v, 3)) if *v == vec![2, 3]));
    assert!(matches!(
        bytes(&vec![1, 2, 3], 3, 1),
        Err(ReadErr::TruncatedBytes(1, 3))
    ));
    assert!(matches!(
        at_end(&vec![1, 2, 3], 1),
        Err(ReadErr::Trailing(2, 1))
    ));
    assert!(matches!(at_end(&vec![1, 2, 3], 3), Ok(((), 3))));
    let mut b = Vec::new();
    w32(&mut b, 2);
    wstr(&mut b, "é".as_bytes());
    wstr(&mut b, b"x");
    assert!(
        matches!(list(&b, &RdStr, 0), Ok((ref v, 15)) if *v == vec!["é".as_bytes().to_vec(), b"x".to_vec()])
    );
}

#[test]
fn utf8() {
    let ok: [&[u8]; 5] = [b"", b"abc", "é".as_bytes(), "€".as_bytes(), "😀".as_bytes()];
    for s in ok {
        assert!(validate_utf8(&s.to_vec()));
    }
    // Overlong `/`, a surrogate, above U+10FFFF, a lone continuation byte, a cut sequence.
    let bad: [&[u8]; 5] = [
        &[0xc0, 0xaf],
        &[0xed, 0xa0, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0x80],
        &[0xe2, 0x82],
    ];
    for s in bad {
        assert!(!validate_utf8(&s.to_vec()));
        assert_eq!(std::str::from_utf8(s).is_ok(), false);
    }
    let mut b = Vec::new();
    wstr(&mut b, &[0xff]);
    assert!(matches!(str(&b, 0), Err(ReadErr::NotUtf8(4))));
}

#[test]
fn names() {
    let n = dec_name(&b"A::B:/C:/D".to_vec()).unwrap();
    assert_eq!(*n.id, b"D".to_vec());
    assert_eq!(*n.path, vec![b"A:B".to_vec(), b"C".to_vec()]);
    assert!(dec_name(&b"A:B".to_vec()).is_none());
    assert!(dec_name(&b"A:".to_vec()).is_none());
    let e = dec_name(&Vec::new()).unwrap();
    assert!(e.id.is_empty() && e.path.is_empty());
}

#[test]
fn decode() {
    let b = schema_bytes(&[1, 0], &[]);
    let (id, cs) = match decode_schema(&b) {
        Ok(r) => r,
        Err(_) => panic!("decode_schema failed"),
    };
    assert_eq!(id, vec![7; 32]);
    assert_eq!(cs.nodes.len(), 12);
    assert!(
        matches!(&cs.nodes[5], Node::Entity(n, Eids::OneOf(es)) if *n.path == vec![b"A".to_vec()] && es.len() == 1)
    );
    assert!(matches!(&cs.nodes[6], Node::Set(3)));
    assert!(matches!(&cs.nodes[7], Node::Record(fs) if fs.len() == 1 && fs[0].1 && fs[0].2 == 4));
    assert!(matches!(&cs.nodes[11], Node::Ipaddr));
    assert_eq!(cs.ets.len(), 1);
    assert!(cs.ets[0].attrs == 7 && cs.ets[0].ancestors == vec![5] && cs.ets[0].tags == Some(4));
    assert_eq!(cs.acts.len(), 2);
    assert_eq!(cs.acts[0].ancestors.len(), 1);
    let user = |eid: &str| Uid {
        ty: Name {
            id: Rc::new(b"User".to_vec()),
            path: Rc::new(vec![b"A".to_vec()]),
        },
        eid: Rc::new(eid.as_bytes().to_vec()),
    };
    let act = |eid: &str| Uid {
        ty: name("Action"),
        eid: Rc::new(eid.as_bytes().to_vec()),
    };
    assert!(uid_valid_in(&cs, &user("alice")));
    assert!(!uid_valid_in(&cs, &user("bob")));
    assert!(uid_valid_in(&cs, &act("a")));
    assert!(!uid_valid_in(&cs, &act("c")));
    assert!(!uid_valid_in(
        &cs,
        &Uid {
            ty: name("User"),
            eid: Rc::new(b"alice".to_vec())
        }
    ));
}

#[test]
fn decode_errors() {
    assert!(matches!(
        decode_schema(&schema_bytes(&[0, 1], &[])),
        Err(ReadErr::ActionOrder)
    ));
    let n = schema_bytes(&[1, 0], &[]).len();
    assert!(
        matches!(decode_schema(&schema_bytes(&[1, 0], &[0, 0])), Err(ReadErr::Trailing(2, p)) if p == n)
    );
    let mut b = schema_bytes(&[1, 0], &[]);
    b[0] = b'X';
    assert!(matches!(decode_schema(&b), Err(ReadErr::BadMagic)));
    let mut b = schema_bytes(&[1, 0], &[]);
    b[4] = 2;
    assert!(matches!(decode_schema(&b), Err(ReadErr::Version(2))));
    let mut b = schema_bytes(&[1, 0], &[]);
    b[44] = 12;
    assert!(matches!(decode_schema(&b), Err(ReadErr::NodeCode(12))));
    let mut b = schema_bytes(&[1, 0], &[]);
    b[56] = b'x';
    assert!(matches!(decode_schema(&b), Err(ReadErr::NotName(_, 50))));
    assert!(matches!(
        decode_schema(&b"CES".to_vec()),
        Err(ReadErr::TruncatedBytes(0, 4))
    ));
}
