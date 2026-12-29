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

//! The limits on the input of `cedarc --policies` (`CedarcSpec/Exec/Limits.lean`): the size of
//! the static policies, the templates and the schema, at most `INPUT_SIZE_MAX`, and the number of
//! request environments of the schema, at most `ENVIRONMENTS_MAX`.
//!
//! Every size is computed with additions capped at `INPUT_SIZE_MAX + 1` (`add_cap`), so no
//! addition overflows: a function of this module returns the size when it is at most
//! `INPUT_SIZE_MAX` and `INPUT_SIZE_MAX + 1` otherwise. The number of environments is capped in
//! the same way at `ENVIRONMENTS_MAX + 1`. The links of the input are not counted: every link
//! is written to the compiled policy set, whose size is limited to `2^30` bytes.
//!
//! In the Lean spec, the definitions are those of `Cedarc.Limits` (`CedarcSpec/Exec/Limits.lean`).
//! `input_size_spec` and `env_count_spec` (`cedarc/verif/CedarcProofs/Limits.lean`) state that
//! `input_size` and `env_count` return `min (inputSize inp s) (inputSizeMax + 1)` and
//! `min (environmentCount s) (environmentsMax + 1)` on related inputs, with no hypothesis on the
//! size of the input.

use crate::policy::policy_to_expr;
use crate::schema_check::MAX_DEPTH;
use crate::template::trueified;
use crate::tinput::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The largest size of the static policies, the templates and the schema of an input of
/// `cedarc --policies`, `2^30`.
///
/// In the Lean spec, this is `Cedarc.Limits.inputSizeMax` (`Limits.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const INPUT_SIZE_MAX: usize = 1073741824;

/// The largest number of request environments of the schema of an input of
/// `cedarc --policies`, `2^20`.
///
/// In the Lean spec, this is `Cedarc.Limits.environmentsMax` (`Limits.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const ENVIRONMENTS_MAX: usize = 1048576;

/// Adds `a` and `b`, capped at `cap + 1`: returns `a + b` if it is at most `cap` and `cap + 1`
/// otherwise, without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires cap < usize::MAX
))]
pub fn add_cap(a: usize, b: usize, cap: usize) -> usize {
    if a > cap || b > cap - a {
        cap + 1
    } else {
        a + b
    }
}

/// Returns the number of bytes of `s` after escaping, where every byte `:` counts 2 and every
/// other byte 1, capped at `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn esc_size(s: &Vec<u8>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(),
        decreases s.len() - i
    ))]
    while i < s.len() {
        let w = if s[i] == 58 { 2 } else { 1 };
        n = add_cap(n, w, INPUT_SIZE_MAX);
        i += 1;
    }
    n
}

/// Returns the number of bytes of the encoded entity type `n` (`enc_name`), capped at
/// `INPUT_SIZE_MAX + 1`: the escaped bytes of each component of the path with 2 for the
/// separator, and the escaped bytes of the id.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn name_size(n: &Name) -> usize {
    let mut k = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n.path.len(),
        decreases n.path.len() - i
    ))]
    while i < n.path.len() {
        k = add_cap(
            k,
            add_cap(esc_size(&n.path[i]), 2, INPUT_SIZE_MAX),
            INPUT_SIZE_MAX,
        );
        i += 1;
    }
    add_cap(k, esc_size(&n.id), INPUT_SIZE_MAX)
}

/// Returns the size of the entity uid `u`, capped at `INPUT_SIZE_MAX + 1`: the bytes of its
/// encoded type, the bytes of its eid, and 8.
pub fn uid_size(u: &Uid) -> usize {
    add_cap(
        add_cap(name_size(&u.ty), u.eid.len(), INPUT_SIZE_MAX),
        8,
        INPUT_SIZE_MAX,
    )
}

/// Returns the sum over the byte strings `ss` of `w` and the length of the string, capped at
/// `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn strs_size(ss: &Vec<Vec<u8>>, w: usize) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ss.len(),
        decreases ss.len() - i
    ))]
    while i < ss.len() {
        n = add_cap(n, add_cap(w, ss[i].len(), INPUT_SIZE_MAX), INPUT_SIZE_MAX);
        i += 1;
    }
    n
}

/// Returns the size of the `like` pattern `p`, capped at `INPUT_SIZE_MAX + 1`: 4, and 2 for each
/// `*` and 6 for each character.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pat_size(p: &Vec<LikePatElem>) -> usize {
    let mut n = 4;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= p.len(),
        decreases p.len() - i
    ))]
    while i < p.len() {
        let w = match &p[i] {
            LikePatElem::Star => 2,
            LikePatElem::JustChar(_) => 6,
        };
        n = add_cap(n, w, INPUT_SIZE_MAX);
        i += 1;
    }
    n
}

/// Returns the size of the literal `p`, capped at `INPUT_SIZE_MAX + 1`: the bytes of a string,
/// the size of an entity uid (`uid_size`), and 0 for a boolean or an integer.
pub fn prim_size(p: &Prim) -> usize {
    match p {
        Prim::Bool(_) => 0,
        Prim::Int(_) => 0,
        Prim::Str(s) => add_cap(0, s.len(), INPUT_SIZE_MAX),
        Prim::Uid(u) => uid_size(u),
    }
}

/// Returns the size of the operator `o`, capped at `INPUT_SIZE_MAX + 1`: the size of the pattern
/// of a `like` (`pat_size`), the bytes of the encoded type of an `is` (`name_size`), and 0 for
/// the other operators.
pub fn unary_op_size(o: &UnaryOp) -> usize {
    match o {
        UnaryOp::Like(p) => pat_size(p),
        UnaryOp::Is(n) => name_size(n),
        _ => 0,
    }
}

/// Returns the size of the extension function `f`: 40 for `ip` and 0 for the others.
pub fn ext_fun_size(f: &ExtFun) -> usize {
    match f {
        ExtFun::Ip => 40,
        _ => 0,
    }
}

/// Returns the size of the expression `x`, capped at `INPUT_SIZE_MAX + 1`: 1 for each node, the
/// size of each literal (`prim_size`) and operator (`unary_op_size`, `ext_fun_size`), the bytes
/// of each attribute name, and 1 for each element of a list.
///
/// In the Lean spec, this is `Cedarc.Limits.exprSize` (`Limits.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x))]
pub fn expr_size(x: &Expr) -> usize {
    match x {
        Expr::Lit(p) => add_cap(1, prim_size(p), INPUT_SIZE_MAX),
        Expr::Var(_) => 1,
        Expr::Ite(a, b, c) => add_cap(
            add_cap(
                add_cap(1, expr_size(a), INPUT_SIZE_MAX),
                expr_size(b),
                INPUT_SIZE_MAX,
            ),
            expr_size(c),
            INPUT_SIZE_MAX,
        ),
        Expr::And(a, b) => add_cap(
            add_cap(1, expr_size(a), INPUT_SIZE_MAX),
            expr_size(b),
            INPUT_SIZE_MAX,
        ),
        Expr::Or(a, b) => add_cap(
            add_cap(1, expr_size(a), INPUT_SIZE_MAX),
            expr_size(b),
            INPUT_SIZE_MAX,
        ),
        Expr::UnaryApp(o, a) => add_cap(
            add_cap(1, unary_op_size(o), INPUT_SIZE_MAX),
            expr_size(a),
            INPUT_SIZE_MAX,
        ),
        Expr::BinaryApp(_, a, b) => add_cap(
            add_cap(1, expr_size(a), INPUT_SIZE_MAX),
            expr_size(b),
            INPUT_SIZE_MAX,
        ),
        Expr::GetAttr(a, s) => add_cap(
            add_cap(1, expr_size(a), INPUT_SIZE_MAX),
            s.len(),
            INPUT_SIZE_MAX,
        ),
        Expr::HasAttr(a, s) => add_cap(
            add_cap(1, expr_size(a), INPUT_SIZE_MAX),
            s.len(),
            INPUT_SIZE_MAX,
        ),
        Expr::ExtHasAttr(a, s, l) => add_cap(
            add_cap(
                add_cap(1, expr_size(a), INPUT_SIZE_MAX),
                s.len(),
                INPUT_SIZE_MAX,
            ),
            strs_size(l, 1),
            INPUT_SIZE_MAX,
        ),
        Expr::Set(xs) => add_cap(1, exprs_size(xs), INPUT_SIZE_MAX),
        Expr::Record(axs) => add_cap(1, attrs_size(axs), INPUT_SIZE_MAX),
        Expr::Call(f, xs) => add_cap(
            add_cap(1, ext_fun_size(f), INPUT_SIZE_MAX),
            exprs_size(xs),
            INPUT_SIZE_MAX,
        ),
    }
}

/// Returns the sum over the expressions `xs` of 1 and the size of the expression (`expr_size`),
/// capped at `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn exprs_size(xs: &Vec<Expr>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        n = add_cap(
            n,
            add_cap(1, expr_size(&xs[i]), INPUT_SIZE_MAX),
            INPUT_SIZE_MAX,
        );
        i += 1;
    }
    n
}

/// Returns the sum over the attributes `axs` of 1, the bytes of the attribute name and the size
/// of the expression (`expr_size`), capped at `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn attrs_size(axs: &Vec<(Vec<u8>, Expr)>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        let p = &axs[i];
        n = add_cap(
            n,
            add_cap(
                add_cap(1, p.0.len(), INPUT_SIZE_MAX),
                expr_size(&p.1),
                INPUT_SIZE_MAX,
            ),
            INPUT_SIZE_MAX,
        );
        i += 1;
    }
    n
}

/// Returns the size of the static policy `p`, capped at `INPUT_SIZE_MAX + 1`: the bytes of its id
/// and the size of its expression (`policy_to_expr`, `expr_size`).
pub fn policy_size(p: &Policy) -> usize {
    add_cap(p.id.len(), expr_size(&policy_to_expr(p)), INPUT_SIZE_MAX)
}

/// Returns the size of the template `t` with the id `id`, capped at `INPUT_SIZE_MAX + 1`: the
/// bytes of its id, 3, and the size of the expression of the policy with its slot tests replaced
/// by `true` (`trueified`, `expr_size`).
pub fn template_size(id: &Vec<u8>, t: &Template) -> usize {
    add_cap(
        add_cap(id.len(), 3, INPUT_SIZE_MAX),
        expr_size(&policy_to_expr(&trueified(id, t))),
        INPUT_SIZE_MAX,
    )
}

/// Returns the size of the type `t` counted up to the depth `d`, capped at `INPUT_SIZE_MAX + 1`:
/// 0 at the depth 0, 10 and the bytes of the encoded name for an entity type, 5 and the size of
/// the element for a set, 5 and the size of the fields (`fields_size`) for a record, and 1 for
/// the other types.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 0nat
))]
pub fn ty_size(d: usize, t: &CedarType) -> usize {
    if d == 0 {
        return 0;
    }
    match t {
        CedarType::Entity(n) => add_cap(10, name_size(n), INPUT_SIZE_MAX),
        CedarType::Set(t1) => add_cap(5, ty_size(d - 1, t1), INPUT_SIZE_MAX),
        CedarType::Record(fs) => add_cap(5, fields_size(d - 1, fs), INPUT_SIZE_MAX),
        _ => 1,
    }
}

/// Returns the sum over the fields `fs` of 9, the bytes of the attribute name and the size of
/// the type counted up to the depth `d` (`ty_size`), capped at `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases d, 1nat
))]
pub fn fields_size(d: usize, fs: &Vec<Field>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        n = add_cap(
            n,
            add_cap(
                add_cap(9, fs[i].attr.len(), INPUT_SIZE_MAX),
                ty_size(d, &fs[i].ty),
                INPUT_SIZE_MAX,
            ),
            INPUT_SIZE_MAX,
        );
        i += 1;
    }
    n
}

/// Returns the sum over the entity types `ns` of 14 and the bytes of the encoded name
/// (`name_size`), capped at `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn names_size(ns: &Vec<Name>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        n = add_cap(
            n,
            add_cap(14, name_size(&ns[i]), INPUT_SIZE_MAX),
            INPUT_SIZE_MAX,
        );
        i += 1;
    }
    n
}

/// Returns the sum of the sizes of the entity uids `us` (`uid_size`), capped at
/// `INPUT_SIZE_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_size(us: &Vec<Uid>) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        n = add_cap(n, uid_size(&us[i]), INPUT_SIZE_MAX);
        i += 1;
    }
    n
}

/// Returns the size of the tag type `t` of an entity type, capped at `INPUT_SIZE_MAX + 1`: the
/// size of the type (`ty_size` at the depth `MAX_DEPTH`), and 0 without a tag type.
pub fn tags_size(t: &Option<CedarType>) -> usize {
    match t {
        Some(t) => ty_size(MAX_DEPTH, t),
        None => 0,
    }
}

/// Returns the size of the entity type `e` of a schema, capped at `INPUT_SIZE_MAX + 1`: 17 and
/// the bytes of its encoded name; for a standard entity type, 1, the size of its ancestors
/// (`names_size`), the size of its attribute record type (`ty_size` at the depth `MAX_DEPTH`) and
/// of its tag type (`tags_size`); for an enumerated entity type, 5, the sum over its eids of 4
/// and the bytes of the eid, and 5.
pub fn entry_size(e: &EtsEntry) -> usize {
    let base = add_cap(17, name_size(&e.ty), INPUT_SIZE_MAX);
    match &e.entry {
        Entry::Standard(se) => {
            let tags = tags_size(&se.tags);
            add_cap(
                add_cap(
                    add_cap(
                        add_cap(base, 1, INPUT_SIZE_MAX),
                        names_size(&se.ancestors),
                        INPUT_SIZE_MAX,
                    ),
                    add_cap(5, fields_size(MAX_DEPTH - 1, &se.attrs), INPUT_SIZE_MAX),
                    INPUT_SIZE_MAX,
                ),
                tags,
                INPUT_SIZE_MAX,
            )
        }
        Entry::Enum(es) => add_cap(
            add_cap(
                base,
                add_cap(5, strs_size(es, 4), INPUT_SIZE_MAX),
                INPUT_SIZE_MAX,
            ),
            5,
            INPUT_SIZE_MAX,
        ),
    }
}

/// Returns the size of the action `a` of a schema, capped at `INPUT_SIZE_MAX + 1`: the size of
/// its uid and of its ancestors (`uid_size`), 20, the size of its principal and resource types
/// (`names_size`), and the size of its context record type (`ty_size` at the depth
/// `MAX_DEPTH`).
pub fn act_size(a: &ActsEntry) -> usize {
    add_cap(
        add_cap(
            add_cap(
                add_cap(
                    add_cap(
                        uid_size(&a.uid),
                        uids_size(&a.entry.ancestors),
                        INPUT_SIZE_MAX,
                    ),
                    20,
                    INPUT_SIZE_MAX,
                ),
                names_size(&a.entry.applies_to_principal),
                INPUT_SIZE_MAX,
            ),
            names_size(&a.entry.applies_to_resource),
            INPUT_SIZE_MAX,
        ),
        add_cap(
            5,
            fields_size(MAX_DEPTH - 1, &a.entry.context),
            INPUT_SIZE_MAX,
        ),
        INPUT_SIZE_MAX,
    )
}

/// Returns the size of the schema `s`, capped at `INPUT_SIZE_MAX + 1`: the sum of the sizes of
/// its entity types (`entry_size`) and of its actions (`act_size`).
///
/// In the Lean spec, this is `Cedarc.Limits.schemaSize` (`Limits.lean`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn schema_size(s: &Schema) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.ets.len(),
        decreases s.ets.len() - i
    ))]
    while i < s.ets.len() {
        n = add_cap(n, entry_size(&s.ets[i]), INPUT_SIZE_MAX);
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= s.acts.len(),
        decreases s.acts.len() - j
    ))]
    while j < s.acts.len() {
        n = add_cap(n, act_size(&s.acts[j]), INPUT_SIZE_MAX);
        j += 1;
    }
    n
}

/// Returns the size of the static policies, the templates and the schema `s` of the input
/// `inp`, capped at `INPUT_SIZE_MAX + 1`: the sum of the sizes of the static policies
/// (`policy_size`), of the templates (`template_size`) and of the schema (`schema_size`). The
/// links are not counted.
///
/// In the Lean spec, this is `Cedarc.Limits.inputSize` (`Limits.lean`): the result is
/// `min (inputSize inp s) (inputSizeMax + 1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn input_size(inp: &TInput, s: &Schema) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= inp.statics.len(),
        decreases inp.statics.len() - i
    ))]
    while i < inp.statics.len() {
        n = add_cap(n, policy_size(&inp.statics[i]), INPUT_SIZE_MAX);
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= inp.templates.len(),
        decreases inp.templates.len() - j
    ))]
    while j < inp.templates.len() {
        n = add_cap(
            n,
            template_size(&inp.templates[j].0, &inp.templates[j].1),
            INPUT_SIZE_MAX,
        );
        j += 1;
    }
    add_cap(n, schema_size(s), INPUT_SIZE_MAX)
}

/// Returns the number of request environments of the action entry `e`, the number of its
/// principal types times the number of its resource types, capped at `ENVIRONMENTS_MAX + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn act_env_count(e: &ActEntry) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= e.applies_to_principal.len(),
        decreases e.applies_to_principal.len() - i
    ))]
    while i < e.applies_to_principal.len() {
        n = add_cap(n, e.applies_to_resource.len(), ENVIRONMENTS_MAX);
        i += 1;
    }
    n
}

/// Returns the number of request environments of the schema `s`, the sum over its actions of
/// `act_env_count`, capped at `ENVIRONMENTS_MAX + 1`.
///
/// In the Lean spec, this is `Cedarc.Limits.environmentCount` (`Limits.lean`): the result is
/// `min (environmentCount s) (environmentsMax + 1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn env_count(s: &Schema) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.acts.len(),
        decreases s.acts.len() - i
    ))]
    while i < s.acts.len() {
        n = add_cap(n, act_env_count(&s.acts[i].entry), ENVIRONMENTS_MAX);
        i += 1;
    }
    n
}
