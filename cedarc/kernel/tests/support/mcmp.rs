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

//! Equality of `MTypedExpr` with annotations (type, safety, reads, guards) and of `Out`.

use cedarc_kernel::compiler::mexpr_eq;
use cedarc_kernel::eq::*;
use cedarc_kernel::types::*;

fn reads_eq(a: &[Read], b: &[Read]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| read_eq(x, y))
}

fn opt_reads_eq(a: &Option<Vec<Read>>, b: &Option<Vec<Read>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => reads_eq(x, y),
        _ => false,
    }
}

pub fn slim_eq(a: &Slim, b: &Slim) -> bool {
    cty_eq(&a.ty, &b.ty)
        && a.safe == b.safe
        && opt_reads_eq(&a.reads, &b.reads)
        && reads_eq(&a.guards, &b.guards)
}

fn ann_eq(a: &Ann, b: &Ann) -> bool {
    match (a, b) {
        (Ann::Dead, Ann::Dead) | (Ann::Error, Ann::Error) => true,
        (Ann::Typed(x), Ann::Typed(y)) => slim_eq(x, y),
        _ => false,
    }
}

fn parts(m: &MTypedExpr) -> (&Vec<Ann>, Vec<&MTypedExpr>) {
    match m {
        MTypedExpr::Lit(_, a) | MTypedExpr::Var(_, a) => (a, vec![]),
        MTypedExpr::Ite(x, y, z, a) => (a, vec![&**x, &**y, &**z]),
        MTypedExpr::And(x, y, a) | MTypedExpr::Or(x, y, a) | MTypedExpr::BinaryApp(_, x, y, a) => {
            (a, vec![&**x, &**y])
        }
        MTypedExpr::UnaryApp(_, x, a)
        | MTypedExpr::GetAttr(x, _, a)
        | MTypedExpr::HasAttr(x, _, a)
        | MTypedExpr::ExtHasAttr(x, _, _, a) => (a, vec![&**x]),
        MTypedExpr::Set(xs, a) | MTypedExpr::Call(_, xs, a) => (a, xs.iter().collect()),
        MTypedExpr::Record(axs, a) => (a, axs.iter().map(|p| &p.1).collect()),
    }
}

fn anns_walk(a: &MTypedExpr, b: &MTypedExpr) -> bool {
    let (aa, ak) = parts(a);
    let (ba, bk) = parts(b);
    aa.len() == ba.len()
        && aa.iter().zip(ba.iter()).all(|(x, y)| ann_eq(x, y))
        && ak.len() == bk.len()
        && ak.iter().zip(bk.iter()).all(|(x, y)| anns_walk(x, y))
}

/// The same expression with the same annotations at every node.
pub fn m_eq(a: &MTypedExpr, b: &MTypedExpr) -> bool {
    mexpr_eq(a, b) && anns_walk(a, b)
}

pub fn out_eq(a: &Out, b: &Out) -> bool {
    match (a, b) {
        (Out::Dead, Out::Dead) | (Out::Error, Out::Error) => true,
        (Out::Typed(s, e, c), Out::Typed(t, f, d)) => {
            slim_eq(s, t)
                && expr_eq(e, f)
                && c.len() == d.len()
                && c.iter().zip(d.iter()).all(|(x, y)| cap_eq(x, y))
        }
        _ => false,
    }
}
