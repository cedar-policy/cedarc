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

//! `Schema.validateWellFormed` (`Cedar/Validation/EnvironmentValidator.lean:45-216`): the
//! schema's maps and sets are sorted, every entity type it names is declared, attribute and
//! tag types are lifted, the action hierarchy is acyclic and transitive, and every request
//! type matches its action entry. The error is the `WfErr` of the first failing check, in
//! Lean's order.

use crate::canon::*;
use crate::clone::*;
use crate::eq::*;
use crate::err::*;
use crate::lookup::*;
use crate::types::*;
use crate::validate::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `a < b` on `List String` (`List.decidableLex`): the first element where `a[i] < b[i]`
/// decides, an equal element continues, a proper prefix is smaller.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn path_lt(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if i >= b.len() {
            return false;
        }
        if bytes_lt(&a[i], &b[i]) {
            return true;
        }
        if !bytes_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    i < b.len()
}

/// `Name.lt` (`Cedar/Spec/Value.lean:226`): `(a.id :: a.path) < (b.id :: b.path)`.
pub fn name_lt(a: &Name, b: &Name) -> bool {
    if bytes_lt(&a.id, &b.id) {
        true
    } else if bytes_eq(&a.id, &b.id) {
        path_lt(&a.path, &b.path)
    } else {
        false
    }
}

/// `EntityUID.lt` (`Cedar/Spec/Value.lean:235`).
pub fn uid_lt(a: &Uid, b: &Uid) -> bool {
    name_lt(&a.ty, &b.ty) || (name_eq(&a.ty, &b.ty) && bytes_lt(&a.eid, &b.eid))
}

/// `Map.wellFormed` on a record type (`Cedar/Data/Map.lean:124`): `isSortedBy Prod.fst`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fields_sorted(fs: &Vec<Field>) -> bool {
    if fs.len() == 0 {
        return true;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        if !bytes_lt(&fs[i - 1].attr, &fs[i].attr) {
            return false;
        }
        i += 1;
    }
    true
}

/// `Set.wellFormed` on a set of entity types (`Cedar/Data/Set.lean:120`): `isSorted`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn names_sorted(ns: &Vec<Name>) -> bool {
    if ns.len() == 0 {
        return true;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        if !name_lt(&ns[i - 1], &ns[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `Set.wellFormed` on a set of entity UIDs.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_sorted(us: &Vec<Uid>) -> bool {
    if us.len() == 0 {
        return true;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if !uid_lt(&us[i - 1], &us[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `Set.wellFormed` on a set of strings (the entity ids of an enum).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn eids_sorted(es: &Vec<Vec<u8>>) -> bool {
    if es.len() == 0 {
        return true;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= es.len(),
        decreases es.len() - i
    ))]
    while i < es.len() {
        if !bytes_lt(&es[i - 1], &es[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `Map.wellFormed` on an entity schema.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ets_sorted(ets: &Vec<EtsEntry>) -> bool {
    if ets.len() == 0 {
        return true;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= ets.len(),
        decreases ets.len() - i
    ))]
    while i < ets.len() {
        if !name_lt(&ets[i - 1].ty, &ets[i].ty) {
            return false;
        }
        i += 1;
    }
    true
}

/// `Map.wellFormed` on an action schema.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn acts_sorted(acts: &Vec<ActsEntry>) -> bool {
    if acts.len() == 0 {
        return true;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if !uid_lt(&acts[i - 1].uid, &acts[i].uid) {
            return false;
        }
        i += 1;
    }
    true
}

/// `Set.subset a b` (`Cedar/Data/Set.lean:69`) on entity UIDs.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_subset(a: &Vec<Uid>, b: &Vec<Uid>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !uids_contain(b, &a[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `EntityType.validateWellFormed` (`EnvironmentValidator.lean:45`).
pub fn entity_type_wf(env: &Env, ety: &Name) -> Result<(), WfErr> {
    if ets_contain(&env.ets, ety) {
        Ok(())
    } else if action_type(&env.acts, ety) {
        Ok(())
    } else {
        Err(WfErr::UndefinedEntityType(clone_name(ety)))
    }
}

/// `validateAttrsWellFormed` (59), with `QualifiedType.validateWellFormed` (52) on each
/// field's type.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases fs, 0int))]
pub fn attrs_wf(env: &Env, fs: &Vec<Field>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        proof! { assert(decreases_to!(fs => fs[i as int])); }
        match cedar_type_wf(env, &fs[i].ty) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

/// The `.record` case of `CedarType.validateWellFormed` (67).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases fs, 1int))]
pub fn record_wf(env: &Env, fs: &Vec<Field>) -> Result<(), WfErr> {
    if fields_sorted(fs) {
        attrs_wf(env, fs)
    } else {
        Err(WfErr::RecordNotWellFormed)
    }
}

/// `CedarType.validateWellFormed` (67).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases ty, 0int))]
pub fn cedar_type_wf(env: &Env, ty: &CedarType) -> Result<(), WfErr> {
    match ty {
        CedarType::Bool(_) => Ok(()),
        CedarType::Int => Ok(()),
        CedarType::Str => Ok(()),
        CedarType::Entity(ety) => entity_type_wf(env, ety),
        CedarType::Set(t) => cedar_type_wf(env, t),
        CedarType::Record(fs) => record_wf(env, fs),
        CedarType::Ext(_) => Ok(()),
    }
}

/// The `.record` case of `CedarType.validateLifted` (88): each field's type, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases fs))]
pub fn fields_lifted(fs: &Vec<Field>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        proof! { assert(decreases_to!(fs => fs[i as int])); }
        match cedar_type_lifted(&fs[i].ty) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

/// `CedarType.validateLifted` (88).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases ty))]
pub fn cedar_type_lifted(ty: &CedarType) -> Result<(), WfErr> {
    match ty {
        CedarType::Bool(BoolType::AnyBool) => Ok(()),
        CedarType::Bool(_) => Err(WfErr::BoolNotLifted),
        CedarType::Int => Ok(()),
        CedarType::Str => Ok(()),
        CedarType::Entity(_) => Ok(()),
        CedarType::Set(t) => cedar_type_lifted(t),
        CedarType::Record(fs) => fields_lifted(fs),
        CedarType::Ext(_) => Ok(()),
    }
}

/// `(CedarType.record fs).validateWellFormed env` then `.validateLifted`, as
/// `StandardSchemaEntry.validateWellFormed` and `ActionSchemaEntry.validateWellFormed` check
/// attributes and context.
pub fn record_wf_lifted(env: &Env, fs: &Vec<Field>) -> Result<(), WfErr> {
    match record_wf(env, fs) {
        Ok(()) => fields_lifted(fs),
        Err(e) => Err(e),
    }
}

/// The ancestors loop of `StandardSchemaEntry.validateWellFormed` (113): every ancestor is in
/// `env.ets`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ancestors_declared(env: &Env, ns: &Vec<Name>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        if !ets_contain(&env.ets, &ns[i]) {
            return Err(WfErr::UndefinedAncestor(clone_name(&ns[i])));
        }
        i += 1;
    }
    Ok(())
}

/// `StandardSchemaEntry.validateWellFormed` (113).
pub fn standard_entry_wf(env: &Env, e: &StdEntry) -> Result<(), WfErr> {
    if !names_sorted(&e.ancestors) {
        return Err(WfErr::AncestorsNotWellFormed);
    }
    match ancestors_declared(env, &e.ancestors) {
        Ok(()) => {}
        Err(x) => return Err(x),
    }
    match record_wf_lifted(env, &e.attrs) {
        Ok(()) => {}
        Err(x) => return Err(x),
    }
    match &e.tags {
        Some(t) => match cedar_type_wf(env, t) {
            Ok(()) => cedar_type_lifted(t),
            Err(x) => Err(x),
        },
        None => Ok(()),
    }
}

/// `EntitySchemaEntry.validateWellFormed` (132).
pub fn entry_wf(env: &Env, e: &Entry) -> Result<(), WfErr> {
    match e {
        Entry::Standard(se) => standard_entry_wf(env, se),
        Entry::Enum(es) => {
            if !eids_sorted(es) {
                Err(WfErr::EnumNotWellFormed)
            } else if es.len() == 0 {
                Err(WfErr::EnumEmpty)
            } else {
                Ok(())
            }
        }
    }
}

/// `EntitySchema.validateWellFormed` (141).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entity_schema_wf(env: &Env, ets: &Vec<EtsEntry>) -> Result<(), WfErr> {
    if !ets_sorted(ets) {
        return Err(WfErr::EntitySchemaNotWellFormed);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ets.len(),
        decreases ets.len() - i
    ))]
    while i < ets.len() {
        match entry_wf(env, &ets[i].entry) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

/// `ns.forM (EntityType.validateWellFormed env)`, the `appliesTo` loops of
/// `ActionSchemaEntry.validateWellFormed` (148).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn entity_types_wf(env: &Env, ns: &Vec<Name>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        match entity_type_wf(env, &ns[i]) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

/// The ancestors loop of `ActionSchemaEntry.validateWellFormed` (148): every ancestor is in
/// `env.acts`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ancestors_actions(env: &Env, us: &Vec<Uid>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if !acts_contain(&env.acts, &us[i]) {
            return Err(WfErr::NonActionAncestor(clone_uid(&us[i])));
        }
        i += 1;
    }
    Ok(())
}

/// `ActionSchemaEntry.validateWellFormed` (148).
pub fn action_entry_wf(env: &Env, e: &ActEntry) -> Result<(), WfErr> {
    if !names_sorted(&e.applies_to_principal) {
        return Err(WfErr::PrincipalsNotWellFormed);
    }
    if !names_sorted(&e.applies_to_resource) {
        return Err(WfErr::ResourcesNotWellFormed);
    }
    if !uids_sorted(&e.ancestors) {
        return Err(WfErr::AncestorsNotWellFormed);
    }
    match entity_types_wf(env, &e.applies_to_principal) {
        Ok(()) => {}
        Err(x) => return Err(x),
    }
    match entity_types_wf(env, &e.applies_to_resource) {
        Ok(()) => {}
        Err(x) => return Err(x),
    }
    match ancestors_actions(env, &e.ancestors) {
        Ok(()) => {}
        Err(x) => return Err(x),
    }
    record_wf_lifted(env, &e.context)
}

/// `ActionSchema.validateAcyclicActionHierarchy` (167).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn acyclic_action_hierarchy(acts: &Vec<ActsEntry>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if uids_contain(&acts[i].entry.ancestors, &acts[i].uid) {
            return Err(WfErr::Cyclic(clone_uid(&acts[i].uid)));
        }
        i += 1;
    }
    Ok(())
}

/// The inner loop of `ActionSchema.validateTransitiveActionHierarchy` (173), for the
/// entry `acts[i]`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i < acts.len()
))]
pub fn transitive_from(acts: &Vec<ActsEntry>, i: usize) -> Result<(), WfErr> {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i < acts.len(), j <= acts.len(),
        decreases acts.len() - j
    ))]
    while j < acts.len() {
        if uids_contain(&acts[i].entry.ancestors, &acts[j].uid) {
            if !uids_subset(&acts[j].entry.ancestors, &acts[i].entry.ancestors) {
                return Err(WfErr::NotTransitive(
                    clone_uid(&acts[i].uid),
                    clone_uid(&acts[j].uid),
                ));
            }
        }
        j += 1;
    }
    Ok(())
}

/// `ActionSchema.validateTransitiveActionHierarchy` (173).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn transitive_action_hierarchy(acts: &Vec<ActsEntry>) -> Result<(), WfErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        match transitive_from(acts, i) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}

/// `ActionSchema.validateWellFormed` (182).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn action_schema_wf(env: &Env, acts: &Vec<ActsEntry>) -> Result<(), WfErr> {
    if !acts_sorted(acts) {
        return Err(WfErr::ActionSchemaNotWellFormed);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if ets_contain(&env.ets, &acts[i].uid.ty) {
            return Err(WfErr::ActionTypeInEntitySchema(clone_name(&acts[i].uid.ty)));
        }
        match action_entry_wf(env, &acts[i].entry) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    match acyclic_action_hierarchy(acts) {
        Ok(()) => transitive_action_hierarchy(acts),
        Err(e) => Err(e),
    }
}

/// `RequestType.validateWellFormed` (195).
pub fn request_type_wf(env: &Env, r: &RequestType) -> Result<(), WfErr> {
    match find_acts(&env.acts, &r.action) {
        Some(i) => {
            let e = &env.acts[i].entry;
            if !names_contain(&e.applies_to_principal, &r.principal) {
                Err(WfErr::PrincipalNotApplied(
                    clone_uid(&r.action),
                    clone_name(&r.principal),
                ))
            } else if !names_contain(&e.applies_to_resource, &r.resource) {
                Err(WfErr::ResourceNotApplied(
                    clone_uid(&r.action),
                    clone_name(&r.resource),
                ))
            } else if !fields_eq(&r.context, &e.context) {
                Err(WfErr::ContextMismatch(clone_uid(&r.action)))
            } else {
                Ok(())
            }
        }
        None => Err(WfErr::UndefinedAction(clone_uid(&r.action))),
    }
}

/// `TypeEnv.validateWellFormed` (209).
pub fn type_env_wf(env: &Env) -> Result<(), WfErr> {
    match entity_schema_wf(env, &env.ets) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    match action_schema_wf(env, &env.acts) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    request_type_wf(env, &env.reqty)
}

/// `Schema.validateWellFormed` (216): `type_env_wf` on each environment of
/// `Schema.environments`, the first error in their order. Every environment holds the
/// schema's `ets` and `acts`, and their checks do not read `reqty`, so they are done once,
/// on the first environment, then `request_type_wf` on each.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn schema_wf(schema: &Schema) -> Result<(), WfErr> {
    let envs = environments(schema);
    if envs.len() == 0 {
        return Ok(());
    }
    match entity_schema_wf(&envs[0], &envs[0].ets) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    match action_schema_wf(&envs[0], &envs[0].acts) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        match request_type_wf(&envs[i], &envs[i].reqty) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(())
}
