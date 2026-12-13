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

//! Templates, links and the input with templates: the types of `Cedar/Spec/Template.lean`,
//! its `link?` functions (83-120), and `linkWith`, `TInput.linked`, `TInput.ofLists`
//! (`spec/CedarcSpec/Exec/TInput.lean:52-79`). A `SlotEnv` is the list of its `Map`.

use crate::clone::*;
use crate::eq::*;
use crate::err::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `EntityUIDOrSlot` (`Template.lean:36`).
pub enum UidOrSlot {
    EntityUid(Uid),
    Slot(Vec<u8>),
}

/// `ScopeTemplate` (`Template.lean:41`).
pub enum ScopeTemplate {
    Any,
    Eq(UidOrSlot),
    Mem(UidOrSlot),
    Is(Name),
    IsMem(Name, UidOrSlot),
}

/// `Template` (`Template.lean:59`); the principal and resource scopes are the
/// `ScopeTemplate`s inside `PrincipalScopeTemplate` and `ResourceScopeTemplate`.
pub struct Template {
    pub effect: Effect,
    pub principal_scope: ScopeTemplate,
    pub action_scope: ActionScope,
    pub resource_scope: ScopeTemplate,
    pub condition: Vec<Condition>,
}

/// `TemplateLinkedPolicy` (`Template.lean:73`).
pub struct TemplateLinkedPolicy {
    pub id: Vec<u8>,
    pub template_id: Vec<u8>,
    pub slot_env: Vec<(Vec<u8>, Uid)>,
}

/// `TInput` (`TInput.lean:52`).
pub struct TInput {
    pub statics: Vec<Policy>,
    pub templates: Vec<(Vec<u8>, Template)>,
    pub links: Vec<TemplateLinkedPolicy>,
}

pub fn clone_uid_or_slot(e: &UidOrSlot) -> UidOrSlot {
    match e {
        UidOrSlot::EntityUid(u) => UidOrSlot::EntityUid(clone_uid(u)),
        UidOrSlot::Slot(s) => UidOrSlot::Slot(clone_bytes(s)),
    }
}

pub fn clone_scope_template(s: &ScopeTemplate) -> ScopeTemplate {
    match s {
        ScopeTemplate::Any => ScopeTemplate::Any,
        ScopeTemplate::Eq(e) => ScopeTemplate::Eq(clone_uid_or_slot(e)),
        ScopeTemplate::Mem(e) => ScopeTemplate::Mem(clone_uid_or_slot(e)),
        ScopeTemplate::Is(n) => ScopeTemplate::Is(clone_name(n)),
        ScopeTemplate::IsMem(n, e) => ScopeTemplate::IsMem(clone_name(n), clone_uid_or_slot(e)),
    }
}

pub fn clone_template(t: &Template) -> Template {
    Template {
        effect: clone_effect(&t.effect),
        principal_scope: clone_scope_template(&t.principal_scope),
        action_scope: clone_action_scope(&t.action_scope),
        resource_scope: clone_scope_template(&t.resource_scope),
        condition: clone_conditions(&t.condition),
    }
}

/// `Map.find?` (`Cedar/Data/Map.lean:62`) on a slot environment: the first binding of `s`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn slot_env_find(env: &Vec<(Vec<u8>, Uid)>, s: &Vec<u8>) -> Option<Uid> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= env.len(),
        decreases env.len() - i
    ))]
    while i < env.len() {
        if bytes_eq(&env[i].0, s) {
            return Some(clone_uid(&env[i].1));
        }
        i += 1;
    }
    None
}

/// `EntityUIDOrSlot.link?` (`Template.lean:83`).
pub fn uid_or_slot_link(env: &Vec<(Vec<u8>, Uid)>, e: &UidOrSlot) -> Result<Uid, LinkErr> {
    match e {
        UidOrSlot::EntityUid(u) => Ok(clone_uid(u)),
        UidOrSlot::Slot(s) => match slot_env_find(env, s) {
            Some(u) => Ok(u),
            None => Err(LinkErr::MissingSlot(clone_bytes(s))),
        },
    }
}

/// `ScopeTemplate.link?` (`Template.lean:87`).
pub fn scope_template_link(env: &Vec<(Vec<u8>, Uid)>, s: &ScopeTemplate) -> Result<Scope, LinkErr> {
    match s {
        ScopeTemplate::Any => Ok(Scope::Any),
        ScopeTemplate::Eq(e) => match uid_or_slot_link(env, e) {
            Ok(u) => Ok(Scope::Eq(u)),
            Err(err) => Err(err),
        },
        ScopeTemplate::Mem(e) => match uid_or_slot_link(env, e) {
            Ok(u) => Ok(Scope::Mem(u)),
            Err(err) => Err(err),
        },
        ScopeTemplate::Is(n) => Ok(Scope::Is(clone_name(n))),
        ScopeTemplate::IsMem(n, e) => match uid_or_slot_link(env, e) {
            Ok(u) => Ok(Scope::IsMem(clone_name(n), u)),
            Err(err) => Err(err),
        },
    }
}

/// `Template.link?` (`Template.lean:110`).
pub fn template_link(
    t: &Template,
    id: &Vec<u8>,
    env: &Vec<(Vec<u8>, Uid)>,
) -> Result<Policy, LinkErr> {
    match scope_template_link(env, &t.principal_scope) {
        Ok(ps) => match scope_template_link(env, &t.resource_scope) {
            Ok(rs) => Ok(Policy {
                id: clone_bytes(id),
                effect: clone_effect(&t.effect),
                principal_scope: ps,
                action_scope: clone_action_scope(&t.action_scope),
                resource_scope: rs,
                condition: clone_conditions(&t.condition),
            }),
            Err(err) => Err(err),
        },
        Err(err) => Err(err),
    }
}

/// `linkWith` (`TInput.lean:59`): link `l` to the first template of `ts` of its template id.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn link_with(
    ts: &Vec<(Vec<u8>, Template)>,
    l: &TemplateLinkedPolicy,
) -> Result<Policy, LinkErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        if bytes_eq(&ts[i].0, &l.template_id) {
            return template_link(&ts[i].1, &l.id, &l.slot_env);
        }
        i += 1;
    }
    Err(LinkErr::TemplateNotFound(clone_bytes(&l.template_id)))
}

/// `ls.mapM (linkWith ts)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn link_all(
    ts: &Vec<(Vec<u8>, Template)>,
    ls: &Vec<TemplateLinkedPolicy>,
) -> Result<Vec<Policy>, LinkErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ls.len(),
        decreases ls.len() - i
    ))]
    while i < ls.len() {
        match link_with(ts, &ls[i]) {
            Ok(p) => out.push(p),
            Err(err) => return Err(err),
        }
        i += 1;
    }
    Ok(out)
}

/// `TInput.linked` (`TInput.lean:66`).
pub fn tinput_linked(inp: &TInput) -> Result<Vec<Policy>, LinkErr> {
    link_all(&inp.templates, &inp.links)
}

pub fn clone_link(l: &TemplateLinkedPolicy) -> TemplateLinkedPolicy {
    TemplateLinkedPolicy {
        id: clone_bytes(&l.id),
        template_id: clone_bytes(&l.template_id),
        slot_env: clone_slot_env(&l.slot_env),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_slot_env(env: &Vec<(Vec<u8>, Uid)>) -> Vec<(Vec<u8>, Uid)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= env.len(),
        decreases env.len() - i
    ))]
    while i < env.len() {
        out.push((clone_bytes(&env[i].0), clone_uid(&env[i].1)));
        i += 1;
    }
    out
}

/// The links of `ls` whose id is (`self_link`) or is not their template id, in order
/// (the two `filter`s of `TInput.ofLists`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn filter_links(ls: &Vec<TemplateLinkedPolicy>, self_link: bool) -> Vec<TemplateLinkedPolicy> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ls.len(),
        decreases ls.len() - i
    ))]
    while i < ls.len() {
        if bytes_eq(&ls[i].id, &ls[i].template_id) == self_link {
            out.push(clone_link(&ls[i]));
        }
        i += 1;
    }
    out
}

/// `selfLinks.any (·.templateId == id)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_template_id(ls: &Vec<TemplateLinkedPolicy>, id: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ls.len(),
        decreases ls.len() - i
    ))]
    while i < ls.len() {
        if bytes_eq(&ls[i].template_id, id) {
            return true;
        }
        i += 1;
    }
    false
}

/// `ts.filter fun t => !selfLinks.any (·.templateId == t.1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn unused_templates(
    ts: &Vec<(Vec<u8>, Template)>,
    self_links: &Vec<TemplateLinkedPolicy>,
) -> Vec<(Vec<u8>, Template)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        if !any_template_id(self_links, &ts[i].0) {
            out.push((clone_bytes(&ts[i].0), clone_template(&ts[i].1)));
        }
        i += 1;
    }
    out
}

/// `TInput.ofLists` (`TInput.lean:71`).
pub fn tinput_of_lists(
    ts: &Vec<(Vec<u8>, Template)>,
    ls: &Vec<TemplateLinkedPolicy>,
) -> Result<TInput, LinkErr> {
    let self_links = filter_links(ls, true);
    match link_all(ts, &self_links) {
        Ok(statics) => Ok(TInput {
            statics,
            templates: unused_templates(ts, &self_links),
            links: filter_links(ls, false),
        }),
        Err(err) => Err(err),
    }
}
