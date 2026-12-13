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

//! The tables of a compiled schema (`spec/CedarxSpec/Exec/SchemaTables.lean:35-83`). A node
//! index or a field's node is a `Nat` in Lean, a `usize` here.

use crate::eq::bytes_eq;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `Eids` (`SchemaTables.lean:35`).
pub enum Eids {
    Any,
    OneOf(Vec<Vec<u8>>),
}

/// `Node` (`SchemaTables.lean:40`); a record field is key, required, node.
pub enum Node {
    BoolAny,
    BoolTrue,
    BoolFalse,
    Long,
    String,
    Entity(Name, Eids),
    Set(usize),
    Record(Vec<(Vec<u8>, bool, usize)>),
    Decimal,
    Datetime,
    Duration,
    Ipaddr,
}

/// `EntityEntry` (`SchemaTables.lean:52`).
pub struct EntityEntry {
    pub ety: Name,
    pub eids: Eids,
    pub attrs: usize,
    pub ancestors: Vec<usize>,
    pub tags: Option<usize>,
}

/// `ActionEntry` (`SchemaTables.lean:63`).
pub struct ActionEntry {
    pub uid: Uid,
    pub ancestors: Vec<Uid>,
    pub principals: Vec<usize>,
    pub resources: Vec<usize>,
    pub context: usize,
}

/// `CompiledSchema` (`SchemaTables.lean:73`).
pub struct CompiledSchema {
    pub nodes: Vec<Node>,
    pub ets: Vec<EntityEntry>,
    pub acts: Vec<ActionEntry>,
}

/// `es.contains e`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn contains_bytes(es: &Vec<Vec<u8>>, e: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= es.len(),
        decreases es.len() - i
    ))]
    while i < es.len() {
        if bytes_eq(&es[i], e) {
            return true;
        }
        i += 1;
    }
    false
}

/// `eidOk` (`SchemaTables.lean:81`).
pub fn eid_ok(es: &Eids, e: &Vec<u8>) -> bool {
    match es {
        Eids::Any => true,
        Eids::OneOf(es) => contains_bytes(es, e),
    }
}
