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

//! Compiling a policy set (`CedarcSpec/Exec/Authorizer.lean`): without templates, the
//! typing pass, the fixed sequences of optimization passes (`steps.rs`), the full or the decision
//! program, the assembler and the
//! encoder; with templates, one block per template, one row per link and the forbids program,
//! and the link types section. `compilePolicySetEncodedH` is split around the hash `H`:
//! `compile_policy_set_encoded_h_1` returns the input of `H`, the glue hashes it, and
//! `compile_policy_set_encoded_h_2` encodes with the digest.

use crate::arena::enc_name;
use crate::bytecode::*;
use crate::clone::*;
use crate::decision_path;
use crate::eq::bytes_eq;
use crate::err::*;
use crate::full_path;
use crate::full_path::Mode;
use crate::ir::Code;
use crate::limits::{ENVIRONMENTS_MAX, INPUT_SIZE_MAX, env_count, input_size};
use crate::normalize::norm_merged;
use crate::policy::policy_to_expr;
use crate::prog::compile_prog;
use crate::restrict::{clone_mexpr, clone_mexprs};
use crate::steps;
use crate::template::*;
use crate::tinput::*;
use crate::types::*;
use crate::typing::{check_root, merged_in, root_types, type_policies};
use crate::validate::{check_entities, environments};
use crate::wire::{SECTION_LINK_TYPES, encode_link_types, encode_policy_set, links_digest_input};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `decisionProg` (`Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn decision_prog(
    ps: &Vec<Policy>,
    ms: Vec<MTypedExpr>,
    schema: &Schema,
) -> Result<PProg, CompileErr> {
    match steps::decision_code(&environments(schema), ps, ms) {
        Ok(c) => compile_prog(&schema.ets, 1, &c),
        Err(r) => Err(r),
    }
}

/// `fullProg` (`Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn full_prog(
    ps: &Vec<Policy>,
    ms: Vec<MTypedExpr>,
    schema: &Schema,
    mode: &Mode,
) -> Result<PProg, CompileErr> {
    match steps::full_code(&environments(schema), Some(&schema.acts), mode, ps, ms) {
        Ok(c) => compile_prog(&schema.ets, ps.len(), &c),
        Err(r) => Err(r),
    }
}

/// `ps.map fun p => (p.id, p.effect)` (`compileTyped`, `Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn policy_heads(ps: &Vec<Policy>) -> Vec<(Vec<u8>, Effect)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        out.push((clone_bytes(&ps[i].id), clone_effect(&ps[i].effect)));
        i += 1;
    }
    out
}

/// The program of `kind` in `compileTyped` (`Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn kind_prog(
    ps: &Vec<Policy>,
    ms: Vec<MTypedExpr>,
    schema: &Schema,
    kind: &Kind,
    mode: &Mode,
) -> Result<PProg, CompileErr> {
    match kind {
        Kind::Full => full_prog(ps, ms, schema, mode),
        Kind::Decision => decision_prog(ps, ms, schema),
    }
}

/// `compileTyped` (`Authorizer.lean`), on a set without templates.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_typed(
    ps: &Vec<Policy>,
    ms: Vec<MTypedExpr>,
    schema: &Schema,
    kind: Kind,
    mode: &Mode,
) -> Result<PCompiledPolicySet, CompileErr> {
    match kind_prog(ps, ms, schema, &kind, mode) {
        Ok(prog) => Ok(PCompiledPolicySet {
            kind,
            prog,
            policies: policy_heads(ps),
            templates: Vec::new(),
            links: Vec::new(),
            forbids: None,
            links_digest: Vec::new(),
        }),
        Err(r) => Err(r),
    }
}

/// `compilePolicySet` (`Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_policy_set(
    ps: &Vec<Policy>,
    schema: &Schema,
    kind: Kind,
    mode: &Mode,
) -> Result<PCompiledPolicySet, PolicySetErr> {
    match type_policies(ps, schema) {
        Ok(ms) => match compile_typed(ps, ms, schema, kind, mode) {
            Ok(cps) => Ok(cps),
            Err(r) => Err(PolicySetErr::Compile(r)),
        },
        Err(e) => Err(PolicySetErr::Typing(e)),
    }
}

/// `compilePolicySetEncoded` (`Authorizer.lean`), with the default mode `.dispatch`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn compile_policy_set_encoded(
    ps: &Vec<Policy>,
    schema: &Schema,
    kind: Kind,
    md: &Metadata,
) -> Result<Vec<u8>, PolicySetErr> {
    match compile_policy_set(ps, schema, kind, &Mode::Dispatch) {
        Ok(cps) => match encode_policy_set(md, &cps) {
            Ok(b) => Ok(b),
            Err(r) => Err(PolicySetErr::Wire(r)),
        },
        Err(e) => Err(e),
    }
}

/// `slotTestOf` (`Authorizer.lean`).
pub fn slot_test_of(st: &ScopeTemplate) -> SlotTest {
    match st {
        ScopeTemplate::Eq(UidOrSlot::Slot(_)) => SlotTest::Eq,
        ScopeTemplate::Mem(UidOrSlot::Slot(_)) => SlotTest::Mem,
        ScopeTemplate::IsMem(_, UidOrSlot::Slot(_)) => SlotTest::Mem,
        _ => SlotTest::None,
    }
}

#[inline(always)]
fn is_none_test(t: &SlotTest) -> bool {
    match t {
        SlotTest::None => true,
        _ => false,
    }
}

/// `hasSlot` (`Authorizer.lean`).
pub fn has_slot(t: &Template) -> bool {
    !is_none_test(&slot_test_of(&t.principal_scope))
        || !is_none_test(&slot_test_of(&t.resource_scope))
}

/// `liveEnvsOf` (`Authorizer.lean`). The policy argument of the Lean function is read
/// only by the messages of `checkRoot`, so it is dropped, as in `fail_envs_of`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn live_envs_of(envs: &Vec<Env>, rs: &Vec<Out>) -> Vec<Env> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() && i < rs.len() {
        match check_root(0, i, &rs[i]) {
            Ok(()) => out.push(clone_env(&envs[i])),
            Err(_) => {}
        }
        i += 1;
    }
    out
}

/// `envsLive` (`Authorizer.lean`). Lean builds the trueified template twice, to the
/// same policy.
pub fn envs_live(t: &Template, schema: &Schema) -> Vec<Env> {
    let p = trueified(&Vec::new(), t);
    let envs = environments(schema);
    live_envs_of(&envs, &root_types(&p, &envs))
}

/// `templateInfo t schema` and `envsLive t schema` from one typing of the trueified template:
/// `failEnvs` (`Template.lean`) and `envsLive` filter the same `rootTypes`.
pub fn template_info_live(t: &Template, schema: &Schema) -> (TemplateInfo, Vec<Env>) {
    let p = trueified(&Vec::new(), t);
    let envs = environments(schema);
    let rs = root_types(&p, &envs);
    let info = TemplateInfo {
        entities_ok: is_ok_entities(check_entities(schema, &policy_to_expr(&p))),
        fail_envs: fail_envs_of(&envs, &rs),
    };
    (info, live_envs_of(&envs, &rs))
}

/// `[(p, m)]`.
#[inline(always)]
fn one_pm(p: Policy, m: MTypedExpr) -> Vec<(Policy, MTypedExpr)> {
    let mut pm = Vec::new();
    pm.push((p, m));
    pm
}

/// `compileProg schema.ets 1` on a code construction, as in `templateBlock` (`Authorizer.lean`).
#[inline(always)]
fn block_prog(ets: &Vec<EtsEntry>, c: Result<Code, CompileErr>) -> Result<PProg, CompileErr> {
    match c {
        Ok(c) => compile_prog(ets, 1, &c),
        Err(r) => Err(r),
    }
}

/// `templateBlock` with `envs` = `envsLive t schema`: the trueified template through
/// `norm_merged`, as the static policies go through `normStep` (`steps.rs`).
pub fn template_block_with(
    i: usize,
    id: &Vec<u8>,
    t: &Template,
    envs: &Vec<Env>,
    schema: &Schema,
    mode: &Mode,
) -> Result<PProg, SetTErr> {
    let p = trueified(id, t);
    match merged_in(i, &p, envs) {
        Ok(m) => match norm_merged(&p, m) {
            Ok((q, m1)) => {
                match block_prog(&schema.ets, full_path::code_of(envs, mode, one_pm(q, m1))) {
                    Ok(prog) => Ok(prog),
                    Err(r) => Err(SetTErr::Compile(r)),
                }
            }
            Err(r) => Err(SetTErr::Compile(r)),
        },
        Err(e) => Err(SetTErr::TemplateTyping(e)),
    }
}

/// `templateDecisionBlock` with `envs` = `envsLive t schema`: the trueified template with effect
/// `permit` through `norm_merged`, as the static policies go through `normStep` (`steps.rs`).
pub fn template_decision_block_with(
    i: usize,
    id: &Vec<u8>,
    t: &Template,
    envs: &Vec<Env>,
    schema: &Schema,
) -> Result<PProg, SetTErr> {
    let mut p = trueified(id, t);
    p.effect = Effect::Permit;
    match merged_in(i, &p, envs) {
        Ok(m) => match norm_merged(&p, m) {
            Ok((q, m1)) => {
                match block_prog(&schema.ets, decision_path::code_of(envs, one_pm(q, m1))) {
                    Ok(prog) => Ok(prog),
                    Err(r) => Err(SetTErr::Compile(r)),
                }
            }
            Err(r) => Err(SetTErr::Compile(r)),
        },
        Err(e) => Err(SetTErr::TemplateTyping(e)),
    }
}

/// `((ps.zip ms).filter (·.1.effect == .forbid)).map fun (p, m) => ({ p with effect :=
/// .permit }, m)` (`forbidsProg`, `Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn forbids_as_permits(ps: &Vec<Policy>, ms: &Vec<MTypedExpr>) -> Vec<(Policy, MTypedExpr)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() && i < ms.len() {
        match &ps[i].effect {
            Effect::Forbid => {
                let mut p = clone_policy(&ps[i]);
                p.effect = Effect::Permit;
                out.push((p, clone_mexpr(&ms[i])));
            }
            Effect::Permit => {}
        }
        i += 1;
    }
    out
}

/// `forbidsProg` (`Authorizer.lean`).
pub fn forbids_prog(
    ps: &Vec<Policy>,
    ms: &Vec<MTypedExpr>,
    schema: &Schema,
) -> Result<PProg, CompileErr> {
    block_prog(
        &schema.ets,
        decision_path::code_of(&environments(schema), forbids_as_permits(ps, ms)),
    )
}

/// `compileTemplate` with `envs` = `envsLive t schema`.
pub fn compile_template_with(
    i: usize,
    id: &Vec<u8>,
    t: &Template,
    envs: &Vec<Env>,
    schema: &Schema,
    kind: &Kind,
    mode: &Mode,
) -> Result<PTemplate, SetTErr> {
    let r = match kind {
        Kind::Full => template_block_with(i, id, t, envs, schema, mode),
        Kind::Decision => template_decision_block_with(i, id, t, envs, schema),
    };
    match r {
        Ok(prog) => Ok(PTemplate {
            id: clone_bytes(id),
            effect: clone_effect(&t.effect),
            ptest: slot_test_of(&t.principal_scope),
            rtest: slot_test_of(&t.resource_scope),
            prog,
        }),
        Err(e) => Err(e),
    }
}

/// `ts.findIdx? (·.1 == id)`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(i) ==> i < ts.len()))]
pub fn find_template_idx(ts: &Vec<(Vec<u8>, Template)>, id: &Vec<u8>) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        if bytes_eq(&ts[i].0, id) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `linkRow` (`Authorizer.lean`) of link `li` of the set.
pub fn link_row(
    ts: &Vec<(Vec<u8>, Template)>,
    li: usize,
    l: &TemplateLinkedPolicy,
) -> Result<PLink, SetTErr> {
    let i = match find_template_idx(ts, &l.template_id) {
        Some(i) => i,
        None => return Err(SetTErr::TemplateNotFound(clone_bytes(&l.template_id))),
    };
    if i >= ts.len() {
        return Err(SetTErr::TemplateNotFound(clone_bytes(&l.template_id)));
    }
    let t = &ts[i].1;
    let mut uids = Vec::new();
    match scope_slot(&t.principal_scope) {
        Some(s) => match slot_env_find(&l.slot_env, &s) {
            Some(u) => uids.push(u),
            None => return Err(SetTErr::MissingSlot(li, s)),
        },
        None => {}
    }
    match scope_slot(&t.resource_scope) {
        Some(s) => match slot_env_find(&l.slot_env, &s) {
            Some(u) => uids.push(u),
            None => return Err(SetTErr::MissingSlot(li, s)),
        },
        None => {}
    }
    Ok(PLink {
        id: clone_bytes(&l.id),
        tpl: i,
        uids,
    })
}

/// `inp.links.mapM (linkRow inp.templates)` (`compileSetT`, `Authorizer.lean`).
pub fn link_rows(
    ts: &Vec<(Vec<u8>, Template)>,
    ls: &Vec<TemplateLinkedPolicy>,
) -> Result<Vec<PLink>, SetTErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ls.len(),
        decreases ls.len() - i
    ))]
    while i < ls.len() {
        match link_row(ts, i, &ls[i]) {
            Ok(r) => out.push(r),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `compileTemplates` with `lives[i]` = `envsLive ts[i].1 schema`.
pub fn compile_templates_with(
    ts: &Vec<(Vec<u8>, Template)>,
    lives: &Vec<Vec<Env>>,
    schema: &Schema,
    kind: &Kind,
    mode: &Mode,
) -> Result<Vec<PTemplate>, SetTErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() && i < lives.len() {
        match compile_template_with(i, &ts[i].0, &ts[i].1, &lives[i], schema, kind, mode) {
            Ok(r) => out.push(r),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `templateInfo` of each template, and the `envsLive` of each template (`template_info_live`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn template_infos_live(
    ts: &Vec<(Vec<u8>, Template)>,
    schema: &Schema,
) -> (Vec<TemplateInfo>, Vec<Vec<Env>>) {
    let mut infos = Vec::new();
    let mut lives = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() {
        let (info, live) = template_info_live(&ts[i].1, schema);
        infos.push(info);
        lives.push(live);
        i += 1;
    }
    (infos, lives)
}

/// The `infos.forM` of `compileSetT` (`Authorizer.lean`).
pub fn check_templates(
    ts: &Vec<(Vec<u8>, Template)>,
    infos: &Vec<TemplateInfo>,
    schema: &Schema,
) -> Result<(), SetTErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() && i < infos.len() {
        if !has_slot(&ts[i].1) {
            return Err(SetTErr::NoSlot(i));
        }
        if let Some(n) = too_many_candidates(&ts[i].1, schema) {
            return Err(SetTErr::TooManyCandidates(i, n));
        }
        if !has_valid_link_with(&infos[i], &ts[i].1, schema) {
            return Err(SetTErr::NoValidLink(i));
        }
        i += 1;
    }
    Ok(())
}

/// The `inp.links.forM` of `compileSetT` (`Authorizer.lean`). `infos.find?` on the
/// template id finds the first template with that id, as `find_template_idx`.
pub fn check_links(
    ts: &Vec<(Vec<u8>, Template)>,
    infos: &Vec<TemplateInfo>,
    ls: &Vec<TemplateLinkedPolicy>,
    schema: &Schema,
) -> Result<(), SetTErr> {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ls.len(),
        decreases ls.len() - j
    ))]
    while j < ls.len() {
        match find_template_idx(ts, &ls[j].template_id) {
            Some(k) => {
                if k < infos.len() {
                    if !link_valid_with(&infos[k], &ts[k].1, &ls[j].slot_env, schema) {
                        return Err(SetTErr::LinkNotValid(j));
                    }
                } else {
                    return Err(SetTErr::TemplateNotFound(clone_bytes(&ls[j].template_id)));
                }
            }
            None => return Err(SetTErr::TemplateNotFound(clone_bytes(&ls[j].template_id))),
        }
        j += 1;
    }
    Ok(())
}

/// `policies ++ links.map fun l => (l.id, (templates[l.tpl]?.map (·.effect)).getD .permit)`
/// (`compileSetT`, `Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn link_heads(
    policies: Vec<(Vec<u8>, Effect)>,
    links: &Vec<PLink>,
    templates: &Vec<PTemplate>,
) -> Vec<(Vec<u8>, Effect)> {
    let mut out = policies;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= links.len(),
        decreases links.len() - i
    ))]
    while i < links.len() {
        let k = links[i].tpl;
        if k < templates.len() {
            out.push((
                clone_bytes(&links[i].id),
                clone_effect(&templates[k].effect),
            ));
        } else {
            out.push((clone_bytes(&links[i].id), Effect::Permit));
        }
        i += 1;
    }
    out
}

#[inline(always)]
fn clone_kind(k: &Kind) -> Kind {
    match k {
        Kind::Full => Kind::Full,
        Kind::Decision => Kind::Decision,
    }
}

/// The forbids program of `compileSetT` (`Authorizer.lean`): none on `.full`.
pub fn forbids_of(
    kind: &Kind,
    ps: &Vec<Policy>,
    ms: &Vec<MTypedExpr>,
    schema: &Schema,
) -> Result<Option<PProg>, CompileErr> {
    match kind {
        Kind::Full => Ok(None),
        Kind::Decision => match forbids_prog(ps, ms, schema) {
            Ok(p) => Ok(Some(p)),
            Err(r) => Err(r),
        },
    }
}

/// `compileSetT`, and the `templateInfo` of each template, for `link_types_section_with`.
pub fn compile_set_t_i(
    inp: &TInput,
    schema: &Schema,
    kind: Kind,
    mode: &Mode,
) -> Result<(PCompiledPolicySet, Vec<TemplateInfo>), SetTErr> {
    let ms = match type_policies(&inp.statics, schema) {
        Ok(ms) => ms,
        Err(e) => return Err(SetTErr::Typing(e)),
    };
    // Only the template path needs the typings again, for the forbids program.
    let (ms, ms_kept) = if inp.templates.len() == 0 {
        (ms, Vec::new())
    } else {
        (clone_mexprs(&ms), ms)
    };
    let cps = match compile_typed(&inp.statics, ms, schema, clone_kind(&kind), mode) {
        Ok(cps) => cps,
        Err(r) => return Err(SetTErr::Compile(r)),
    };
    let (infos, lives) = template_infos_live(&inp.templates, schema);
    match check_templates(&inp.templates, &infos, schema) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    match tinput_linked(inp) {
        Ok(_) => {}
        Err(e) => return Err(SetTErr::Link(e)),
    }
    match check_links(&inp.templates, &infos, &inp.links, schema) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if inp.templates.len() == 0 {
        return Ok((cps, infos));
    }
    let templates = match compile_templates_with(&inp.templates, &lives, schema, &kind, mode) {
        Ok(ts) => ts,
        Err(e) => return Err(e),
    };
    let links = match link_rows(&inp.templates, &inp.links) {
        Ok(ls) => ls,
        Err(e) => return Err(e),
    };
    let forbids = match forbids_of(&kind, &inp.statics, &ms_kept, schema) {
        Ok(f) => f,
        Err(r) => return Err(SetTErr::Compile(r)),
    };
    let policies = link_heads(cps.policies, &links, &templates);
    Ok((
        PCompiledPolicySet {
            kind: cps.kind,
            prog: cps.prog,
            policies,
            templates,
            links,
            forbids,
            links_digest: cps.links_digest,
        },
        infos,
    ))
}

/// `ns.map encName`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn enc_names(ns: &Vec<Name>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        out.push(enc_name(&ns[i]));
        i += 1;
    }
    out
}

/// `sigs.map (·.map encName)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn enc_sigs(sigs: &Vec<Vec<Name>>) -> Vec<Vec<Vec<u8>>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sigs.len(),
        decreases sigs.len() - i
    ))]
    while i < sigs.len() {
        out.push(enc_names(&sigs[i]));
        i += 1;
    }
    out
}

/// The link types entries of `ts`, with `infos[i]` = `templateInfo ts[i].1 schema`
/// (`linkTypes t schema = linkTypesWith (templateInfo t schema) t schema`, `Template.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn link_types_entries_with(
    ts: &Vec<(Vec<u8>, Template)>,
    infos: &Vec<TemplateInfo>,
    schema: &Schema,
) -> Vec<(Vec<Vec<u8>>, Vec<Vec<Vec<u8>>>)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ts.len(),
        decreases ts.len() - i
    ))]
    while i < ts.len() && i < infos.len() {
        out.push((
            slot_ids(&ts[i].1),
            enc_sigs(&link_types_with(&infos[i], &ts[i].1, schema)),
        ));
        i += 1;
    }
    out
}

/// `linkTypesSection` with `infos[i]` = `templateInfo inp.templates[i].1 schema`.
pub fn link_types_section_with(
    inp: &TInput,
    infos: &Vec<TemplateInfo>,
    schema: &Schema,
) -> Result<Vec<(u32, Vec<u8>)>, WireErr> {
    if inp.templates.len() == 0 {
        Ok(Vec::new())
    } else {
        match encode_link_types(&link_types_entries_with(&inp.templates, infos, schema)) {
            Ok(bytes) => {
                let mut out = Vec::new();
                out.push((SECTION_LINK_TYPES, bytes));
                Ok(out)
            }
            Err(r) => Err(r),
        }
    }
}

/// Checks that the ids of the sections `ss` are strictly increasing and that the first is above
/// 0.
///
/// In the Lean spec, this is `sectionsIncreasing` (`CedarcSpec/Exec/Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn sections_increasing(ss: &Vec<(u32, Vec<u8>)>) -> bool {
    let mut last: u32 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        if ss[i].0 <= last {
            return false;
        }
        last = ss[i].0;
        i += 1;
    }
    true
}

/// Checks whether a section of `ss` has the id `SECTION_LINK_TYPES` of the link types section.
///
/// In the Lean spec, this is `md.sections.any (·.1 == Wire.sectionLinkTypes)` in
/// `compilePolicySetEncodedH` (`CedarcSpec/Exec/Authorizer.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn has_link_types_section(ss: &Vec<(u32, Vec<u8>)>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        if ss[i].0 == SECTION_LINK_TYPES {
            return true;
        }
        i += 1;
    }
    false
}

/// Inserts the sections `xs` into the sections `ss` after the longest prefix of `ss` whose ids
/// are below `SECTION_LINK_TYPES`, and returns the result.
///
/// On sections `ss` whose ids are strictly increasing from 1 and differ from
/// `SECTION_LINK_TYPES`, and on `xs` empty or the link types section alone, the ids of the result
/// are strictly increasing from 1, which the decoder of cedarx requires.
///
/// In the Lean spec, this is `withLinkTypes` (`CedarcSpec/Exec/Authorizer.lean`);
/// `insert_sections_ok` (`cedarc/verif/CedarcProofs/ArtifactH.lean`) relates the two, and
/// `incr_withLinkTypes` (`verif/Verif/CompilerRuntimeComposition.lean`) proves the order of the
/// ids.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn insert_sections(ss: Vec<(u32, Vec<u8>)>, xs: &Vec<(u32, Vec<u8>)>) -> Vec<(u32, Vec<u8>)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() && ss[i].0 < SECTION_LINK_TYPES {
        out.push((ss[i].0, clone_bytes(&ss[i].1)));
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= xs.len(),
        decreases xs.len() - j
    ))]
    while j < xs.len() {
        out.push((xs[j].0, clone_bytes(&xs[j].1)));
        j += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        out.push((ss[i].0, clone_bytes(&ss[i].1)));
        i += 1;
    }
    out
}

/// Runs the first stage of `cedarc --policies`: checks the limits on the input and the order of
/// the sections of `md`, compiles the set, inserts the link types section into the sections of
/// `md`, and with templates computes the input of the hash of the links digest (empty without
/// templates, where the hash is not applied). It returns
/// `SetTErr::InputTooLarge` if the size of the static policies, the templates and the schema is
/// above `INPUT_SIZE_MAX` (`input_size`), `SetTErr::TooManyEnvironments` if the schema has more
/// than `ENVIRONMENTS_MAX` request environments (`env_count`), `SetTErr::SectionOrder` if the ids
/// of the sections of `md` are not strictly increasing from 1, `SetTErr::SectionLinkTypes` if a
/// section of `md` has the id of the link types section, and otherwise the error of the
/// compile.
///
/// The four checks run in this order before the compile, and each depends on the input only.
///
/// In the Lean spec, this is the part of `compilePolicySetEncodedH`
/// (`CedarcSpec/Exec/Authorizer.lean`) before the hash, with `compileSetT` in the default mode
/// `.dispatch`; it checks the same four conditions in the same order, with the messages of
/// `cedarc/src/error.rs`. `input_size_gt_iff` and `env_count_gt_iff`
/// (`cedarc/verif/CedarcProofs/Limits.lean`) state that the Rust and the Lean checks of the limits
/// agree on related inputs.
pub fn compile_policy_set_encoded_h_1(
    inp: &TInput,
    schema: &Schema,
    kind: Kind,
    md: Metadata,
) -> Result<(PCompiledPolicySet, Metadata, Vec<u8>), SetTErr> {
    if input_size(inp, schema) > INPUT_SIZE_MAX {
        return Err(SetTErr::InputTooLarge);
    }
    if env_count(schema) > ENVIRONMENTS_MAX {
        return Err(SetTErr::TooManyEnvironments);
    }
    if !sections_increasing(&md.sections) {
        return Err(SetTErr::SectionOrder);
    }
    if has_link_types_section(&md.sections) {
        return Err(SetTErr::SectionLinkTypes);
    }
    let (cps, infos) = match compile_set_t_i(inp, schema, kind, &Mode::Dispatch) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let lt = match link_types_section_with(inp, &infos, schema) {
        Ok(lt) => lt,
        Err(r) => return Err(SetTErr::Wire(r)),
    };
    let md = Metadata {
        hash: md.hash,
        schema_id: md.schema_id,
        payload: md.payload,
        sections: insert_sections(md.sections, &lt),
    };
    if cps.templates.len() == 0 {
        Ok((cps, md, Vec::new()))
    } else {
        match links_digest_input(&cps) {
            Ok(di) => Ok((cps, md, di)),
            Err(r) => Err(SetTErr::Wire(r)),
        }
    }
}

/// The second stage of `compilePolicySetEncodedH` (`Authorizer.lean`): with templates, the
/// digest `d` (the glue's `H` of the input stage 1 returned) as the links digest, then
/// `Wire.encodePolicySet md cps`.
pub fn compile_policy_set_encoded_h_2(
    cps: PCompiledPolicySet,
    md: &Metadata,
    d: &Vec<u8>,
) -> Result<Vec<u8>, SetTErr> {
    let mut cps = cps;
    if cps.templates.len() != 0 {
        cps.links_digest = clone_bytes(d);
    }
    match encode_policy_set(md, &cps) {
        Ok(b) => Ok(b),
        Err(r) => Err(SetTErr::Wire(r)),
    }
}
