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

//! `lub?` and the type tests the combinators use (`Cedar/Validation/Subtyping.lean`).

use crate::clone::*;
use crate::eq::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub fn lub_bool(a: &BoolType, b: &BoolType) -> BoolType {
    if bt_eq(a, b) {
        clone_bt(a)
    } else {
        BoolType::AnyBool
    }
}

fn lub_eq(a: &CedarType, b: &CedarType) -> Option<CedarType> {
    if cty_eq(a, b) {
        Some(clone_cty(a))
    } else {
        None
    }
}

/// `lub? a b`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn lub(a: &CedarType, b: &CedarType) -> Option<CedarType> {
    match a {
        CedarType::Bool(x) => match b {
            CedarType::Bool(y) => Some(CedarType::Bool(lub_bool(x, y))),
            _ => lub_eq(a, b),
        },
        CedarType::Set(x) => match b {
            CedarType::Set(y) => match lub(x, y) {
                Some(t) => Some(CedarType::Set(Box::new(t))),
                None => None,
            },
            _ => lub_eq(a, b),
        },
        CedarType::Record(x) => match b {
            CedarType::Record(y) => match lub_fields(x, y) {
                Some(fs) => Some(CedarType::Record(Rc::new(fs))),
                None => None,
            },
            _ => lub_eq(a, b),
        },
        _ => lub_eq(a, b),
    }
}

/// `lubRecordType a b`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn lub_fields(a: &Vec<Field>, b: &Vec<Field>) -> Option<Vec<Field>> {
    if a.len() != b.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        let fa = &a[i];
        let fb = &b[i];
        if !bytes_eq(&fa.attr, &fb.attr) || fa.required != fb.required {
            return None;
        }
        proof! { assert(decreases_to!(a => a[i as int])); }
        match lub(&fa.ty, &fb.ty) {
            Some(t) => out.push(Field {
                attr: clone_bytes(&fa.attr),
                required: fa.required,
                ty: t,
            }),
            None => return None,
        }
        i += 1;
    }
    Some(out)
}

pub fn is_record_ty(t: &CedarType) -> bool {
    match t {
        CedarType::Record(_) => true,
        _ => false,
    }
}

/// The boolean type of `t`, if it is one.
pub fn as_bool(t: &CedarType) -> Option<BoolType> {
    match t {
        CedarType::Bool(b) => Some(clone_bt(b)),
        _ => None,
    }
}

/// `subty a b` (`Cedar/Validation/Subtyping.lean:62`).
pub fn subty(a: &CedarType, b: &CedarType) -> bool {
    match lub(a, b) {
        Some(t) => cty_eq(&t, b),
        None => false,
    }
}

pub fn is_entity_ty(t: &CedarType) -> bool {
    match t {
        CedarType::Entity(_) => true,
        _ => false,
    }
}
