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

//! The request environments of a schema and the check that a policy names only declared
//! entity types and actions (`Cedar/Validation/Validator.lean`).

use crate::clone::*;
use crate::lookup::*;
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `ActionSchemaEntry.requestTypes` (`Cedar/Validation/Validator.lean:36`): one request type
/// per principal and resource type, principals in the outer loop (`List.product`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn request_types(action: &Uid, entry: &ActEntry) -> Vec<Rc<RequestType>> {
    let ps = &entry.applies_to_principal;
    let rs = &entry.applies_to_resource;
    let ctx = Rc::new(clone_fields(&entry.context));
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i < ps.len(), j <= rs.len(),
            decreases rs.len() - j
        ))]
        while j < rs.len() {
            out.push(Rc::new(RequestType {
                principal: clone_name(&ps[i]),
                action: clone_uid(action),
                resource: clone_name(&rs[j]),
                context: Rc::clone(&ctx),
            }));
            j += 1;
        }
        i += 1;
    }
    out
}

/// `Schema.environments` (`Cedar/Validation/Validator.lean:46`): the request types of every
/// action, in the order of `acts`, each with the schema's `ets` and `acts`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn environments(schema: &Schema) -> Vec<Env> {
    let acts = &schema.acts;
    let ets_s = Rc::new(clone_ets(&schema.ets));
    let acts_s = Rc::new(clone_acts(&schema.acts));
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        let rts = request_types(&acts[i].uid, &acts[i].entry);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= rts.len(),
            decreases rts.len() - j
        ))]
        while j < rts.len() {
            out.push(Env {
                ets: Rc::clone(&ets_s),
                acts: Rc::clone(&acts_s),
                reqty: Rc::clone(&rts[j]),
            });
            j += 1;
        }
        i += 1;
    }
    out
}

/// `EntitySchema.contains ets ety` (`Cedar/Validation/Types.lean:162`).
pub fn ets_contain(ets: &Vec<EtsEntry>, ety: &Name) -> bool {
    match find_ets(ets, ety) {
        Some(_) => true,
        None => false,
    }
}

/// `checkEntities` (`Cedar/Validation/Validator.lean:118`); the error is the entity type of
/// `.unknownEntity`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*x), 0int))]
pub fn check_entities(schema: &Schema, x: &Expr) -> Result<(), Name> {
    match x {
        Expr::Lit(Prim::Uid(u)) => {
            if valid_uid(&schema.ets, u) || acts_contain(&schema.acts, u) {
                Ok(())
            } else {
                Err(clone_name(&u.ty))
            }
        }
        Expr::UnaryApp(UnaryOp::Is(ety), x1) => {
            if ets_contain(&schema.ets, ety) || action_type(&schema.acts, ety) {
                check_entities(schema, x1)
            } else {
                Err(clone_name(ety))
            }
        }
        Expr::Lit(_) => Ok(()),
        Expr::Var(_) => Ok(()),
        Expr::Ite(x1, x2, x3) => match check_entities(schema, x1) {
            Ok(()) => match check_entities(schema, x2) {
                Ok(()) => check_entities(schema, x3),
                Err(n) => Err(n),
            },
            Err(n) => Err(n),
        },
        Expr::BinaryApp(_, x1, x2) => check_entities2(schema, x1, x2),
        Expr::And(x1, x2) => check_entities2(schema, x1, x2),
        Expr::Or(x1, x2) => check_entities2(schema, x1, x2),
        Expr::GetAttr(x1, _) => check_entities(schema, x1),
        Expr::HasAttr(x1, _) => check_entities(schema, x1),
        Expr::ExtHasAttr(x1, _, _) => check_entities(schema, x1),
        Expr::UnaryApp(_, x1) => check_entities(schema, x1),
        Expr::Call(_, xs) => check_entities_list(schema, xs),
        Expr::Set(xs) => check_entities_list(schema, xs),
        Expr::Record(axs) => check_entities_rec(schema, axs),
    }
}

/// `checkEntities` on two operands, left first.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*x1) + expr_size(*x2), 1int))]
pub fn check_entities2(schema: &Schema, x1: &Expr, x2: &Expr) -> Result<(), Name> {
    match check_entities(schema, x1) {
        Ok(()) => check_entities(schema, x2),
        Err(n) => Err(n),
    }
}

/// `xs.attach.forM (checkEntities schema ·.val)`: the first error, in list order.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases exprs_size(xs@), 1int))]
pub fn check_entities_list(schema: &Schema, xs: &Vec<Expr>) -> Result<(), Name> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { lemma_exprs_size_index(xs@, i as int); }
        match check_entities(schema, &xs[i]) {
            Ok(()) => {}
            Err(n) => return Err(n),
        }
        i += 1;
    }
    Ok(())
}

/// `axs.attach₂.forM (checkEntities schema ·.val.snd)`: the first error, in list order.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases rec_size(axs@), 1int))]
pub fn check_entities_rec(schema: &Schema, axs: &Vec<(Vec<u8>, Expr)>) -> Result<(), Name> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { lemma_rec_size_index(axs@, i as int); }
        match check_entities(schema, &axs[i].1) {
            Ok(()) => {}
            Err(n) => return Err(n),
        }
        i += 1;
    }
    Ok(())
}
