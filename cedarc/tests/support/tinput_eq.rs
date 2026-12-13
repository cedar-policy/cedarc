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

//! Equality of the kernel's `TInput`, for the tests that compare the two entry points.

use cedarc_kernel::eq::*;
use cedarc_kernel::policy::policy_to_expr;
use cedarc_kernel::template::trueified;
use cedarc_kernel::tinput::*;
use cedarc_kernel::types::*;

fn policy_eq(x: &Policy, y: &Policy) -> bool {
    bytes_eq(&x.id, &y.id)
        && matches!(
            (&x.effect, &y.effect),
            (Effect::Permit, Effect::Permit) | (Effect::Forbid, Effect::Forbid)
        )
        && expr_eq(&policy_to_expr(x), &policy_to_expr(y))
}

/// Equal ids, effects and `Policy.toExpr`.
pub fn policies_eq(a: &[Policy], b: &[Policy]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| policy_eq(x, y))
}

fn uid_or_slot_eq(a: &UidOrSlot, b: &UidOrSlot) -> bool {
    match (a, b) {
        (UidOrSlot::EntityUid(x), UidOrSlot::EntityUid(y)) => uid_eq(x, y),
        (UidOrSlot::Slot(x), UidOrSlot::Slot(y)) => bytes_eq(x, y),
        _ => false,
    }
}

fn scope_template_eq(a: &ScopeTemplate, b: &ScopeTemplate) -> bool {
    match (a, b) {
        (ScopeTemplate::Any, ScopeTemplate::Any) => true,
        (ScopeTemplate::Eq(x), ScopeTemplate::Eq(y)) => uid_or_slot_eq(x, y),
        (ScopeTemplate::Mem(x), ScopeTemplate::Mem(y)) => uid_or_slot_eq(x, y),
        (ScopeTemplate::Is(m), ScopeTemplate::Is(n)) => name_eq(m, n),
        (ScopeTemplate::IsMem(m, x), ScopeTemplate::IsMem(n, y)) => {
            name_eq(m, n) && uid_or_slot_eq(x, y)
        }
        _ => false,
    }
}

/// Equal ids and principal and resource scopes; the effect, action scope and condition are
/// compared on `trueified`, which keeps them.
fn templates_eq(a: &[(Vec<u8>, Template)], b: &[(Vec<u8>, Template)]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|((i, x), (j, y))| {
            bytes_eq(i, j)
                && scope_template_eq(&x.principal_scope, &y.principal_scope)
                && scope_template_eq(&x.resource_scope, &y.resource_scope)
                && policy_eq(&trueified(i, x), &trueified(j, y))
        })
}

fn links_eq(a: &[TemplateLinkedPolicy], b: &[TemplateLinkedPolicy]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(x, y)| {
            bytes_eq(&x.id, &y.id)
                && bytes_eq(&x.template_id, &y.template_id)
                && x.slot_env.len() == y.slot_env.len()
                && x.slot_env
                    .iter()
                    .zip(&y.slot_env)
                    .all(|((s, u), (t, v))| bytes_eq(s, t) && uid_eq(u, v))
        })
}

pub fn tinput_eq(a: &TInput, b: &TInput) -> bool {
    policies_eq(&a.statics, &b.statics)
        && templates_eq(&a.templates, &b.templates)
        && links_eq(&a.links, &b.links)
}
