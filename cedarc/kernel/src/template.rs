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

//! Slot typing and link validity of templates (`spec/CedarcSpec/Exec/Template.lean`): the
//! trueified template, the validity of slot uids, the slot tests, `failEnvs`, the link check,
//! `hasValidLink` and the link types table.

use crate::canon::*;
use crate::clone::*;
use crate::eq::*;
use crate::policy::*;
use crate::tinput::*;
use crate::types::*;
use crate::typing::*;
use crate::validate::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `trueifyScope` (`Template.lean:53`).
pub fn trueify_scope(s: &ScopeTemplate) -> Scope {
    match s {
        ScopeTemplate::Any => Scope::Any,
        ScopeTemplate::Eq(UidOrSlot::EntityUid(u)) => Scope::Eq(clone_uid(u)),
        ScopeTemplate::Eq(UidOrSlot::Slot(_)) => Scope::Any,
        ScopeTemplate::Mem(UidOrSlot::EntityUid(u)) => Scope::Mem(clone_uid(u)),
        ScopeTemplate::Mem(UidOrSlot::Slot(_)) => Scope::Any,
        ScopeTemplate::Is(ety) => Scope::Is(clone_name(ety)),
        ScopeTemplate::IsMem(ety, UidOrSlot::EntityUid(u)) => {
            Scope::IsMem(clone_name(ety), clone_uid(u))
        }
        ScopeTemplate::IsMem(ety, UidOrSlot::Slot(_)) => Scope::Is(clone_name(ety)),
    }
}

/// `trueified` (`Template.lean:66`).
pub fn trueified(id: &Vec<u8>, t: &Template) -> Policy {
    Policy {
        id: clone_bytes(id),
        effect: clone_effect(&t.effect),
        principal_scope: trueify_scope(&t.principal_scope),
        action_scope: clone_action_scope(&t.action_scope),
        resource_scope: trueify_scope(&t.resource_scope),
        condition: clone_conditions(&t.condition),
    }
}

/// `slotUIDValid` (`Template.lean:76`).
pub fn slot_uid_valid(u: &Uid, schema: &Schema) -> bool {
    match check_entities(schema, &Expr::Lit(Prim::Uid(clone_uid(u)))) {
        Ok(()) => true,
        Err(_) => false,
    }
}

/// `scopeSlot` (`Template.lean:80`).
pub fn scope_slot(st: &ScopeTemplate) -> Option<Vec<u8>> {
    match st {
        ScopeTemplate::Eq(UidOrSlot::Slot(s)) => Some(clone_bytes(s)),
        ScopeTemplate::Mem(UidOrSlot::Slot(s)) => Some(clone_bytes(s)),
        ScopeTemplate::IsMem(_, UidOrSlot::Slot(s)) => Some(clone_bytes(s)),
        _ => None,
    }
}

/// `scopeSlotValid` (`Template.lean:85`).
pub fn scope_slot_valid(env: &Vec<(Vec<u8>, Uid)>, schema: &Schema, st: &ScopeTemplate) -> bool {
    match scope_slot(st) {
        Some(s) => match slot_env_find(env, &s) {
            Some(u) => slot_uid_valid(&u, schema),
            None => false,
        },
        None => true,
    }
}

/// `slotsValid` (`Template.lean:93`).
pub fn slots_valid(t: &Template, env: &Vec<(Vec<u8>, Uid)>, schema: &Schema) -> bool {
    scope_slot_valid(env, schema, &t.principal_scope)
        && scope_slot_valid(env, schema, &t.resource_scope)
}

/// `slotTest` (`Template.lean:100`).
pub fn slot_test(v: &Var, env: &Vec<(Vec<u8>, Uid)>, st: &ScopeTemplate) -> Option<Expr> {
    match st {
        ScopeTemplate::Eq(UidOrSlot::Slot(s)) => match slot_env_find(env, s) {
            Some(u) => Some(var_eq_entity_uid(v, &u)),
            None => None,
        },
        ScopeTemplate::Mem(UidOrSlot::Slot(s)) => match slot_env_find(env, s) {
            Some(u) => Some(var_in_entity_uid(v, &u)),
            None => None,
        },
        ScopeTemplate::IsMem(_, UidOrSlot::Slot(s)) => match slot_env_find(env, s) {
            Some(u) => Some(var_in_entity_uid(v, &u)),
            None => None,
        },
        _ => None,
    }
}

/// `testFF` (`Template.lean:106`).
pub fn test_ff(env: &Env, x: &Option<Expr>) -> bool {
    match x {
        Some(x) => is_ff(&type_in(env, x)),
        None => false,
    }
}

/// `slotFF` (`Template.lean:116`).
pub fn slot_ff(env: &Env, t: &Template, senv: &Vec<(Vec<u8>, Uid)>) -> bool {
    test_ff(env, &slot_test(&Var::Principal, senv, &t.principal_scope))
        || (test_ff(env, &slot_test(&Var::Resource, senv, &t.resource_scope))
            && is_bool(&type_in(
                env,
                &Expr::And(
                    Rc::new(principal_scope_to_expr(&trueify_scope(&t.principal_scope))),
                    Rc::new(action_scope_to_expr(&t.action_scope)),
                ),
            )))
}

/// `failEnvsOf` (`Template.lean:124`): the environments of `envs` (zipped with `rs`) whose
/// root result fails `checkRoot`. The policy argument of the Lean function is read only by
/// the messages of `checkRoot`, so it is dropped.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fail_envs_of(envs: &Vec<Env>, rs: &Vec<Out>) -> Vec<Env> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() && i < rs.len() {
        match check_root(0, i, &rs[i]) {
            Ok(()) => {}
            Err(_) => out.push(clone_env(&envs[i])),
        }
        i += 1;
    }
    out
}

/// `failEnvs` (`Template.lean:129`).
pub fn fail_envs(t: &Template, schema: &Schema) -> Vec<Env> {
    let p = trueified(&Vec::new(), t);
    let envs = environments(schema);
    fail_envs_of(&envs, &root_types(&p, &envs))
}

/// `TemplateInfo` (`Template.lean:135`).
pub struct TemplateInfo {
    pub entities_ok: bool,
    pub fail_envs: Vec<Env>,
}

#[inline(always)]
pub fn is_ok_entities(r: Result<(), Name>) -> bool {
    match r {
        Ok(()) => true,
        Err(_) => false,
    }
}

/// `templateInfo` (`Template.lean:139`).
pub fn template_info(t: &Template, schema: &Schema) -> TemplateInfo {
    let p = trueified(&Vec::new(), t);
    TemplateInfo {
        entities_ok: is_ok_entities(check_entities(schema, &policy_to_expr(&p))),
        fail_envs: fail_envs(t, schema),
    }
}

/// `info.failEnvs.all (slotFF · t σ)` (`Template.lean:147`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn all_slot_ff(envs: &Vec<Env>, t: &Template, senv: &Vec<(Vec<u8>, Uid)>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if !slot_ff(&envs[i], t, senv) {
            return false;
        }
        i += 1;
    }
    true
}

/// `linkValidWith` (`Template.lean:146`).
pub fn link_valid_with(
    info: &TemplateInfo,
    t: &Template,
    senv: &Vec<(Vec<u8>, Uid)>,
    schema: &Schema,
) -> bool {
    info.entities_ok && slots_valid(t, senv, schema) && all_slot_ff(&info.fail_envs, t, senv)
}

/// `linkValid` (`Template.lean:150`).
pub fn link_valid(t: &Template, senv: &Vec<(Vec<u8>, Uid)>, schema: &Schema) -> bool {
    link_valid_with(&template_info(t, schema), t, senv, schema)
}

/// `String.length` of a UTF-8 string: the number of bytes that do not continue a code
/// point.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= s.len()))]
pub fn utf8_length(s: &Vec<u8>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(), n <= i,
        decreases s.len() - i
    ))]
    while i < s.len() {
        if s[i] & 0xC0 != 0x80 {
            n += 1;
        }
        i += 1;
    }
    n
}

#[inline(always)]
fn max_usize(a: usize, b: usize) -> usize {
    if a < b { b } else { a }
}

/// The fold of `freshEid` over the eids of the actions.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn max_len_acts(acts: &Vec<ActsEntry>, n: usize) -> usize {
    let mut m = n;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        m = max_usize(m, utf8_length(&acts[i].uid.eid));
        i += 1;
    }
    m
}

/// The fold of `freshEid` over the members of one enumeration.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn max_len_strs(xs: &Vec<Vec<u8>>, n: usize) -> usize {
    let mut m = n;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        m = max_usize(m, utf8_length(&xs[i]));
        i += 1;
    }
    m
}

/// The fold of `freshEid` over the members of the enumerations.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn max_len_ets(ets: &Vec<EtsEntry>, n: usize) -> usize {
    let mut m = n;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ets.len(),
        decreases ets.len() - i
    ))]
    while i < ets.len() {
        match &ets[i].entry {
            Entry::Enum(eids) => m = max_len_strs(eids, m),
            Entry::Standard(_) => {}
        }
        i += 1;
    }
    m
}

/// `freshEid` (`Template.lean:155`): `x` repeated one more time than the longest eid.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fresh_eid(schema: &Schema) -> Vec<u8> {
    let n = max_len_ets(&schema.ets, max_len_acts(&schema.acts, 0));
    let mut out = Vec::new();
    out.push(b'x');
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        out.push(b'x');
        i += 1;
    }
    out
}

/// `acc ++ eids.map fun eid => { ty, eid }`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn enum_uids_into(acc: Vec<Uid>, ty: &Name, eids: &Vec<Vec<u8>>) -> Vec<Uid> {
    let mut out = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= eids.len(),
        decreases eids.len() - i
    ))]
    while i < eids.len() {
        out.push(Uid {
            ty: clone_name(ty),
            eid: Rc::new(clone_bytes(&eids[i])),
        });
        i += 1;
    }
    out
}

/// `slotCandidates` (`Template.lean:165`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_candidates(schema: &Schema) -> Vec<Uid> {
    let fresh = Rc::new(fresh_eid(schema));
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= schema.ets.len(),
        decreases schema.ets.len() - i
    ))]
    while i < schema.ets.len() {
        match &schema.ets[i].entry {
            Entry::Standard(_) => out.push(Uid {
                ty: clone_name(&schema.ets[i].ty),
                eid: Rc::clone(&fresh),
            }),
            Entry::Enum(eids) => out = enum_uids_into(out, &schema.ets[i].ty, eids),
        }
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= schema.acts.len(),
        decreases schema.acts.len() - j
    ))]
    while j < schema.acts.len() {
        out.push(clone_uid(&schema.acts[j].uid));
        j += 1;
    }
    out
}

/// `Map.make [(s, u)]`.
pub fn slot_env1(s: &Vec<u8>, u: &Uid) -> Vec<(Vec<u8>, Uid)> {
    let mut out = Vec::new();
    out.push((clone_bytes(s), clone_uid(u)));
    out
}

/// `Map.make [(s, u), (s2, u2)]` (`Cedar/Data/List.lean:34,51`): sorted by slot, and of two
/// equal slots the first binding.
pub fn slot_env2(s: &Vec<u8>, u: &Uid, s2: &Vec<u8>, u2: &Uid) -> Vec<(Vec<u8>, Uid)> {
    let mut out = Vec::new();
    if bytes_lt(s, s2) {
        out.push((clone_bytes(s), clone_uid(u)));
        out.push((clone_bytes(s2), clone_uid(u2)));
    } else if bytes_lt(s2, s) {
        out.push((clone_bytes(s2), clone_uid(u2)));
        out.push((clone_bytes(s), clone_uid(u)));
    } else {
        out.push((clone_bytes(s), clone_uid(u)));
    }
    out
}

/// `cs.map fun u => Map.make [(s, u)]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_envs1(s: &Vec<u8>, cs: &Vec<Uid>) -> Vec<Vec<(Vec<u8>, Uid)>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out.push(slot_env1(s, &cs[i]));
        i += 1;
    }
    out
}

/// `acc ++ cs.map fun u' => Map.make [(s, u), (s2, u')]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_envs2_into(
    acc: Vec<Vec<(Vec<u8>, Uid)>>,
    s: &Vec<u8>,
    u: &Uid,
    s2: &Vec<u8>,
    cs: &Vec<Uid>,
) -> Vec<Vec<(Vec<u8>, Uid)>> {
    let mut out = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out.push(slot_env2(s, u, s2, &cs[i]));
        i += 1;
    }
    out
}

/// `cs.flatMap fun u => cs.map fun u' => Map.make [(s, u), (s2, u')]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_envs2(s: &Vec<u8>, s2: &Vec<u8>, cs: &Vec<Uid>) -> Vec<Vec<(Vec<u8>, Uid)>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out = slot_envs2_into(out, s, &cs[i], s2, cs);
        i += 1;
    }
    out
}

/// `candidateEnvs` (`Template.lean:175`).
pub fn candidate_envs(t: &Template, cs: &Vec<Uid>) -> Vec<Vec<(Vec<u8>, Uid)>> {
    match scope_slot(&t.principal_scope) {
        None => match scope_slot(&t.resource_scope) {
            None => {
                let mut out = Vec::new();
                out.push(Vec::new());
                out
            }
            Some(s) => slot_envs1(&s, cs),
        },
        Some(s) => match scope_slot(&t.resource_scope) {
            None => slot_envs1(&s, cs),
            Some(s2) => slot_envs2(&s, &s2, cs),
        },
    }
}

/// `(candidateEnvs …).any (linkValidWith info t · schema)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_link_valid(
    info: &TemplateInfo,
    t: &Template,
    envs: &Vec<Vec<(Vec<u8>, Uid)>>,
    schema: &Schema,
) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if link_valid_with(info, t, &envs[i], schema) {
            return true;
        }
        i += 1;
    }
    false
}

/// `hasValidLinkWith` (`Template.lean:184`).
pub fn has_valid_link_with(info: &TemplateInfo, t: &Template, schema: &Schema) -> bool {
    info.entities_ok
        && any_link_valid(
            info,
            t,
            &candidate_envs(t, &slot_candidates(schema)),
            schema,
        )
}

/// `hasValidLink` (`Template.lean:189`).
pub fn has_valid_link(t: &Template, schema: &Schema) -> bool {
    has_valid_link_with(&template_info(t, schema), t, schema)
}

/// `slotIds` (`Template.lean:195`).
pub fn slot_ids(t: &Template) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    match scope_slot(&t.principal_scope) {
        Some(s) => out.push(s),
        None => {}
    }
    match scope_slot(&t.resource_scope) {
        Some(s) => out.push(s),
        None => {}
    }
    out
}

/// `slotTypes` (`Template.lean:200`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_types(t: &Template, senv: &Vec<(Vec<u8>, Uid)>) -> Option<Vec<Name>> {
    let ids = slot_ids(t);
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ids.len(),
        decreases ids.len() - i
    ))]
    while i < ids.len() {
        match slot_env_find(senv, &ids[i]) {
            Some(u) => out.push(u.ty),
            None => return None,
        }
        i += 1;
    }
    Some(out)
}

/// `(slotCandidates schema).filter (slotUIDValid · schema)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn valid_uids(cs: &Vec<Uid>, schema: &Schema) -> Vec<Uid> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        if slot_uid_valid(&cs[i], schema) {
            out.push(clone_uid(&cs[i]));
        }
        i += 1;
    }
    out
}

/// `bs.any (fun b => a.ty == b.ty)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_same_ty(bs: &Vec<Uid>, a: &Uid) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bs.len(),
        decreases bs.len() - i
    ))]
    while i < bs.len() {
        if name_eq(&a.ty, &bs[i].ty) {
            return true;
        }
        i += 1;
    }
    false
}

/// `xs.eraseDupsBy fun a b => a.ty == b.ty`: the first uid of each entity type, in order.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn erase_dups_ty(xs: &Vec<Uid>) -> Vec<Uid> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !any_same_ty(&out, &xs[i]) {
            out.push(clone_uid(&xs[i]));
        }
        i += 1;
    }
    out
}

/// `typeCandidates` (`Template.lean:205`).
pub fn type_candidates(schema: &Schema) -> Vec<Uid> {
    erase_dups_ty(&valid_uids(&slot_candidates(schema), schema))
}

/// `linkTypesWith` (`Template.lean:210`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn link_types_with(info: &TemplateInfo, t: &Template, schema: &Schema) -> Vec<Vec<Name>> {
    let envs = candidate_envs(t, &type_candidates(schema));
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if link_valid_with(info, t, &envs[i], schema) {
            match slot_types(t, &envs[i]) {
                Some(ts) => out.push(ts),
                None => {}
            }
        }
        i += 1;
    }
    out
}

/// `linkTypes` (`Template.lean:218`).
pub fn link_types(t: &Template, schema: &Schema) -> Vec<Vec<Name>> {
    link_types_with(&template_info(t, schema), t, schema)
}

/// `tys.contains ts`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn names_list_contains(tys: &Vec<Vec<Name>>, ts: &Vec<Name>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= tys.len(),
        decreases tys.len() - i
    ))]
    while i < tys.len() {
        if names_eq(&tys[i], ts) {
            return true;
        }
        i += 1;
    }
    false
}

/// `linkTypeCheck` (`Template.lean:223`).
pub fn link_type_check(
    tys: &Vec<Vec<Name>>,
    t: &Template,
    senv: &Vec<(Vec<u8>, Uid)>,
    schema: &Schema,
) -> bool {
    slots_valid(t, senv, schema)
        && match slot_types(t, senv) {
            Some(ts) => names_list_contains(tys, &ts),
            None => false,
        }
}
