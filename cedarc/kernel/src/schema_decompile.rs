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

//! `spec/CedarcSpec/Exec/SchemaDecompile.lean`: the schema of the tables of a compiled
//! schema (`decompileSchema`). `dec_type` and `dec_fields` are `decType` and `decFields`;
//! the fuel `d` is the Lean one. `decompileType ns i` is `dec_type(ns, i + 1, i)`
//! (`i + 1` does not overflow once `i < ns.len()`), and `decRecord` reads the fields of a
//! record node into a `Vec<Field>`, where Lean makes a `Map`.
//!
//! The tables are assumed to come from `compileSchema` (`Exec/Provenance.lean`,
//! `FromCompileSchema`): on those, the function returns the schema they were compiled from
//! (`decompileSchema_compileSchema`, `Thm/SchemaDecompile.lean`). On other tables it gives
//! some schema or an error, and nothing more is claimed.

use crate::clone::{clone_bytes, clone_fields, clone_name, clone_path, clone_uid, clone_uids};
use crate::err::DecompileErr;
use crate::schema_tables::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `entityOf`: the entity type of an entity node.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entity_of(ns: &Vec<Node>, i: usize) -> Result<Name, DecompileErr> {
    if i >= ns.len() {
        return Err(DecompileErr::Malformed);
    }
    match &ns[i] {
        Node::Entity(t, _) => Ok(clone_name(t)),
        _ => Err(DecompileErr::Malformed),
    }
}

/// `decType` (`SchemaDecompile.lean:59`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 2nat
))]
pub fn dec_type(ns: &Vec<Node>, d: usize, i: usize) -> Result<CedarType, DecompileErr> {
    if d == 0 {
        return Err(DecompileErr::Malformed);
    }
    if i >= ns.len() {
        return Err(DecompileErr::Malformed);
    }
    match &ns[i] {
        Node::BoolAny => Ok(CedarType::Bool(BoolType::AnyBool)),
        Node::BoolTrue => Ok(CedarType::Bool(BoolType::TT)),
        Node::BoolFalse => Ok(CedarType::Bool(BoolType::FF)),
        Node::Long => Ok(CedarType::Int),
        Node::String => Ok(CedarType::Str),
        Node::Entity(t, _) => Ok(CedarType::Entity(clone_name(t))),
        Node::Decimal => Ok(CedarType::Ext(ExtType::Decimal)),
        Node::Datetime => Ok(CedarType::Ext(ExtType::Datetime)),
        Node::Duration => Ok(CedarType::Ext(ExtType::Duration)),
        Node::Ipaddr => Ok(CedarType::Ext(ExtType::IpAddr)),
        Node::Set(j) => {
            if *j < i {
                match dec_type(ns, d - 1, *j) {
                    Ok(t) => Ok(CedarType::Set(Box::new(t))),
                    Err(e) => Err(e),
                }
            } else {
                Err(DecompileErr::Malformed)
            }
        }
        Node::Record(fs) => match dec_fields(ns, d - 1, i, fs) {
            Ok(rs) => Ok(CedarType::Record(Rc::new(rs))),
            Err(e) => Err(e),
        },
    }
}

/// `decFields` (`SchemaDecompile.lean:84`): the fields of the record node `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 3nat
))]
pub fn dec_fields(
    ns: &Vec<Node>,
    d: usize,
    i: usize,
    fs: &Vec<(Vec<u8>, bool, usize)>,
) -> Result<Vec<Field>, DecompileErr> {
    let mut out = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= fs.len(),
        decreases fs.len() - k
    ))]
    while k < fs.len() {
        if fs[k].2 < i {
            match dec_type(ns, d, fs[k].2) {
                Ok(t) => out.push(Field {
                    attr: clone_bytes(&fs[k].0),
                    required: fs[k].1,
                    ty: t,
                }),
                Err(e) => return Err(e),
            }
        } else {
            return Err(DecompileErr::Malformed);
        }
        k += 1;
    }
    Ok(out)
}

/// `decRecord` (`SchemaDecompile.lean:100`): the fields of the record type of node `i`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_record(ns: &Vec<Node>, i: usize) -> Result<Vec<Field>, DecompileErr> {
    if i >= ns.len() {
        return Err(DecompileErr::Malformed);
    }
    match dec_type(ns, i + 1, i) {
        Ok(CedarType::Record(fs)) => Ok(clone_fields(&fs)),
        Ok(_) => Err(DecompileErr::Malformed),
        Err(e) => Err(e),
    }
}

/// `entitiesOf` (`SchemaDecompile.lean:105`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entities_of(ns: &Vec<Node>, is: &Vec<usize>) -> Result<Vec<Name>, DecompileErr> {
    let mut out = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= is.len(),
        decreases is.len() - k
    ))]
    while k < is.len() {
        match entity_of(ns, is[k]) {
            Ok(t) => out.push(t),
            Err(e) => return Err(e),
        }
        k += 1;
    }
    Ok(out)
}

/// `decTags` (`SchemaDecompile.lean:112`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_tags(ns: &Vec<Node>, t: &Option<usize>) -> Result<Option<CedarType>, DecompileErr> {
    match t {
        None => Ok(None),
        Some(i) => {
            if *i >= ns.len() {
                return Err(DecompileErr::Malformed);
            }
            match dec_type(ns, *i + 1, *i) {
                Ok(t) => Ok(Some(t)),
                Err(e) => Err(e),
            }
        }
    }
}

/// `decEntry` (`SchemaDecompile.lean:118`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_entry(ns: &Vec<Node>, x: &EntityEntry) -> Result<EtsEntry, DecompileErr> {
    match &x.eids {
        Eids::OneOf(es) => Ok(EtsEntry {
            ty: clone_name(&x.ety),
            entry: Entry::Enum(clone_path(es)),
        }),
        Eids::Any => match dec_record(ns, x.attrs) {
            Ok(attrs) => match entities_of(ns, &x.ancestors) {
                Ok(ancestors) => match dec_tags(ns, &x.tags) {
                    Ok(tags) => Ok(EtsEntry {
                        ty: clone_name(&x.ety),
                        entry: Entry::Standard(StdEntry {
                            ancestors,
                            attrs,
                            tags,
                        }),
                    }),
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
    }
}

/// `decAction` (`SchemaDecompile.lean:128`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_action(ns: &Vec<Node>, x: &ActionEntry) -> Result<ActsEntry, DecompileErr> {
    match entities_of(ns, &x.principals) {
        Ok(ps) => match entities_of(ns, &x.resources) {
            Ok(rs) => match dec_record(ns, x.context) {
                Ok(context) => Ok(ActsEntry {
                    uid: clone_uid(&x.uid),
                    entry: ActEntry {
                        applies_to_principal: ps,
                        applies_to_resource: rs,
                        ancestors: clone_uids(&x.ancestors),
                        context,
                    },
                }),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `cs.ets.mapM (decEntry cs.nodes)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_entries(cs: &CompiledSchema) -> Result<Vec<EtsEntry>, DecompileErr> {
    let mut ets = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= cs.ets.len(),
        decreases cs.ets.len() - k
    ))]
    while k < cs.ets.len() {
        match dec_entry(&cs.nodes, &cs.ets[k]) {
            Ok(e) => ets.push(e),
            Err(e) => return Err(e),
        }
        k += 1;
    }
    Ok(ets)
}

/// `cs.acts.mapM (decAction cs.nodes)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dec_actions(cs: &CompiledSchema) -> Result<Vec<ActsEntry>, DecompileErr> {
    let mut acts = Vec::new();
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant m <= cs.acts.len(),
        decreases cs.acts.len() - m
    ))]
    while m < cs.acts.len() {
        match dec_action(&cs.nodes, &cs.acts[m]) {
            Ok(a) => acts.push(a),
            Err(e) => return Err(e),
        }
        m += 1;
    }
    Ok(acts)
}

/// `decompileSchema` (`SchemaDecompile.lean:137`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn decompile_schema(cs: &CompiledSchema) -> Result<Schema, DecompileErr> {
    match dec_entries(cs) {
        Ok(ets) => match dec_actions(cs) {
            Ok(acts) => Ok(Schema { ets, acts }),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}
