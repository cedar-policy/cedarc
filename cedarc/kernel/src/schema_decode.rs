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

//! The decoder of the compiled schema (`spec/CedarcSpec/Exec/SchemaDecode.lean:44-132`):
//! `decodeSchema` and `uidValidIn`, with the readers of `read.rs`.

use crate::eq::{bytes_eq, name_eq, uid_eq};
use crate::err::ReadErr;
use crate::read::*;
use crate::schema_check::{ID_SIZE, VERSION, action_order};
use crate::schema_tables::*;
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `decName` (`Arena.lean:249`), on the UTF-8 bytes of `s`: `::` is a `:` of a component,
/// `:/` ends a component, any other `:` is rejected. `go` reads characters; the bytes `:`
/// (`0x3a`) and `/` (`0x2f`) are those characters, and no other character has them in its
/// UTF-8 encoding, so reading bytes splits at the same places.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_name(s: &Vec<u8>) -> Option<Name> {
    let mut cur = Vec::new();
    let mut acc = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(),
        decreases s.len() - i
    ))]
    while i < s.len() {
        if s[i] == b':' {
            if s.len() - i > 1 && s[i + 1] == b':' {
                cur.push(b':');
                i += 2;
            } else if s.len() - i > 1 && s[i + 1] == b'/' {
                acc.push(cur);
                cur = Vec::new();
                i += 2;
            } else {
                return None;
            }
        } else {
            cur.push(s[i]);
            i += 1;
        }
    }
    Some(Name {
        id: Rc::new(cur),
        path: Rc::new(acc),
    })
}

/// `rdName` (`SchemaDecode.lean:44`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_name(b: &Vec<u8>, p: usize) -> Result<(Name, usize), ReadErr> {
    match str(b, p) {
        Ok((s, q)) => match dec_name(&s) {
            Some(n) => Ok((n, q)),
            None => Err(ReadErr::NotName(s, p)),
        },
        Err(e) => Err(e),
    }
}

/// `rdEids` (`SchemaDecode.lean:51`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_eids(b: &Vec<u8>, p: usize) -> Result<(Eids, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((Eids::Any, q)),
        Ok((1, q)) => match list(b, &RdStr, q) {
            Ok((es, r)) => Ok((Eids::OneOf(es), r)),
            Err(e) => Err(e),
        },
        Ok((t, _)) => Err(ReadErr::EidsCode(t)),
        Err(e) => Err(e),
    }
}

/// The required bit of `rdField`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_req(b: &Vec<u8>, p: usize) -> Result<(bool, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((false, q)),
        Ok((1, q)) => Ok((true, q)),
        Ok((t, _)) => Err(ReadErr::RequiredBit(t)),
        Err(e) => Err(e),
    }
}

/// `rdField` (`SchemaDecode.lean:57`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_field(b: &Vec<u8>, p: usize) -> Result<((Vec<u8>, bool, usize), usize), ReadErr> {
    match str(b, p) {
        Ok((k, q)) => match rd_req(b, q) {
            Ok((r, q2)) => match u32(b, q2) {
                Ok((i, q3)) => Ok(((k, r, i), q3)),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The reader `rdField b`.
pub struct RdField;

impl Rd<(Vec<u8>, bool, usize)> for RdField {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<((Vec<u8>, bool, usize), usize), ReadErr> {
        rd_field(b, p)
    }
}

/// The entity node of `rdNode` (code 5).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_entity_node(b: &Vec<u8>, p: usize) -> Result<(Node, usize), ReadErr> {
    match rd_name(b, p) {
        Ok((t, q)) => match rd_eids(b, q) {
            Ok((es, r)) => Ok((Node::Entity(t, es), r)),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `rdNode` (`SchemaDecode.lean:66`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_node(b: &Vec<u8>, p: usize) -> Result<(Node, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((Node::BoolAny, q)),
        Ok((1, q)) => Ok((Node::BoolTrue, q)),
        Ok((2, q)) => Ok((Node::BoolFalse, q)),
        Ok((3, q)) => Ok((Node::Long, q)),
        Ok((4, q)) => Ok((Node::String, q)),
        Ok((5, q)) => rd_entity_node(b, q),
        Ok((6, q)) => match u32(b, q) {
            Ok((i, r)) => Ok((Node::Set(i), r)),
            Err(e) => Err(e),
        },
        Ok((7, q)) => match list(b, &RdField, q) {
            Ok((fs, r)) => Ok((Node::Record(fs), r)),
            Err(e) => Err(e),
        },
        Ok((8, q)) => Ok((Node::Decimal, q)),
        Ok((9, q)) => Ok((Node::Datetime, q)),
        Ok((10, q)) => Ok((Node::Duration, q)),
        Ok((11, q)) => Ok((Node::Ipaddr, q)),
        Ok((c, _)) => Err(ReadErr::NodeCode(c)),
        Err(e) => Err(e),
    }
}

/// The reader `rdNode b`.
pub struct RdNode;

impl Rd<Node> for RdNode {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(Node, usize), ReadErr> {
        rd_node(b, p)
    }
}

/// The tags of `rdEntry`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_tags(b: &Vec<u8>, p: usize) -> Result<(Option<usize>, usize), ReadErr> {
    match u8(b, p) {
        Ok((0, q)) => Ok((None, q)),
        Ok((1, q)) => match u32(b, q) {
            Ok((i, r)) => Ok((Some(i), r)),
            Err(e) => Err(e),
        },
        Ok((t, _)) => Err(ReadErr::TagsCode(t)),
        Err(e) => Err(e),
    }
}

/// `rdEntry` (`SchemaDecode.lean:82`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_entry(b: &Vec<u8>, p: usize) -> Result<(EntityEntry, usize), ReadErr> {
    match rd_name(b, p) {
        Ok((ety, q1)) => match rd_eids(b, q1) {
            Ok((eids, q2)) => match u32(b, q2) {
                Ok((attrs, q3)) => match list(b, &RdU32, q3) {
                    Ok((ancestors, q4)) => match rd_tags(b, q4) {
                        Ok((tags, q5)) => Ok((
                            EntityEntry {
                                ety,
                                eids,
                                attrs,
                                ancestors,
                                tags,
                            },
                            q5,
                        )),
                        Err(e) => Err(e),
                    },
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The reader `rdEntry b`.
pub struct RdEntry;

impl Rd<EntityEntry> for RdEntry {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(EntityEntry, usize), ReadErr> {
        rd_entry(b, p)
    }
}

/// `rdUid` (`SchemaDecode.lean:93`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_uid(b: &Vec<u8>, p: usize) -> Result<(Uid, usize), ReadErr> {
    match rd_name(b, p) {
        Ok((ty, q)) => match str(b, q) {
            Ok((eid, r)) => Ok((
                Uid {
                    ty,
                    eid: Rc::new(eid),
                },
                r,
            )),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The reader `rdUid b`.
pub struct RdUid;

impl Rd<Uid> for RdUid {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(Uid, usize), ReadErr> {
        rd_uid(b, p)
    }
}

/// `rdAction` (`SchemaDecode.lean:98`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_action(b: &Vec<u8>, p: usize) -> Result<(ActionEntry, usize), ReadErr> {
    match rd_uid(b, p) {
        Ok((uid, q1)) => match list(b, &RdUid, q1) {
            Ok((ancestors, q2)) => match list(b, &RdU32, q2) {
                Ok((principals, q3)) => match list(b, &RdU32, q3) {
                    Ok((resources, q4)) => match u32(b, q4) {
                        Ok((context, q5)) => Ok((
                            ActionEntry {
                                uid,
                                ancestors,
                                principals,
                                resources,
                                context,
                            },
                            q5,
                        )),
                        Err(e) => Err(e),
                    },
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The reader `rdAction b`.
pub struct RdAction;

impl Rd<ActionEntry> for RdAction {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(ActionEntry, usize), ReadErr> {
        rd_action(b, p)
    }
}

/// `xs == ys` on `List Nat`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn nats_eq(xs: &Vec<usize>, ys: &Vec<usize>) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), xs.len() == ys.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if xs[i] != ys[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The bytes of `"CESC".toUTF8`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cesc_magic() -> Vec<u8> {
    let mut m = Vec::new();
    m.push(b'C');
    m.push(b'E');
    m.push(b'S');
    m.push(b'C');
    m
}

/// The tables of `rdSchema` after the header, from the node list to the end.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_tables(b: &Vec<u8>, p: usize) -> Result<(CompiledSchema, usize), ReadErr> {
    match list(b, &RdNode, p) {
        Ok((nodes, q1)) => match list(b, &RdEntry, q1) {
            Ok((ets, q2)) => match list(b, &RdAction, q2) {
                Ok((acts, q3)) => match list(b, &RdU32, q3) {
                    Ok((order, q4)) => {
                        if nats_eq(&order, &action_order(&acts)) {
                            match at_end(b, q4) {
                                Ok((_, q5)) => Ok((CompiledSchema { nodes, ets, acts }, q5)),
                                Err(e) => Err(e),
                            }
                        } else {
                            Err(ReadErr::ActionOrder)
                        }
                    }
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `rdSchema` (`SchemaDecode.lean:106`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rd_schema(b: &Vec<u8>, p: usize) -> Result<((Vec<u8>, CompiledSchema), usize), ReadErr> {
    match bytes(b, 4, p) {
        Ok((m, q1)) => {
            if bytes_eq(&m, &cesc_magic()) {
                match u32(b, q1) {
                    Ok((v, q2)) => {
                        if v == VERSION {
                            match bytes(b, ID_SIZE, q2) {
                                Ok((id, q3)) => match rd_tables(b, q3) {
                                    Ok((cs, q4)) => Ok(((id, cs), q4)),
                                    Err(e) => Err(e),
                                },
                                Err(e) => Err(e),
                            }
                        } else {
                            Err(ReadErr::Version(v))
                        }
                    }
                    Err(e) => Err(e),
                }
            } else {
                Err(ReadErr::BadMagic)
            }
        }
        Err(e) => Err(e),
    }
}

/// `decodeSchema` (`SchemaDecode.lean:121`): the schema id and the tables.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn decode_schema(b: &Vec<u8>) -> Result<(Vec<u8>, CompiledSchema), ReadErr> {
    match rd_schema(b, 0) {
        Ok((r, _)) => Ok(r),
        Err(e) => Err(e),
    }
}

/// `cs.ets.find? (·.ety == ty)`, as an index.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(i) ==> i < ets.len()))]
pub fn find_ety(ets: &Vec<EntityEntry>, ty: &Name) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ets.len(),
        decreases ets.len() - i
    ))]
    while i < ets.len() {
        if name_eq(&ets[i].ety, ty) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `cs.acts.any (·.uid == u)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_action(acts: &Vec<ActionEntry>, u: &Uid) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if uid_eq(&acts[i].uid, u) {
            return true;
        }
        i += 1;
    }
    false
}

/// The first disjunct of `uidValidIn`: an eid of the entity type of `u`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entity_valid_in(cs: &CompiledSchema, u: &Uid) -> bool {
    match find_ety(&cs.ets, &u.ty) {
        Some(i) => eid_ok(&cs.ets[i].eids, &u.eid),
        None => false,
    }
}

/// `uidValidIn` (`SchemaDecode.lean:126`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uid_valid_in(cs: &CompiledSchema, u: &Uid) -> bool {
    entity_valid_in(cs, u) || any_action(&cs.acts, u)
}
