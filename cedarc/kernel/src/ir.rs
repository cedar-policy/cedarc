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

//! The structured code of the IR (`CedarcSpec/Exec/IR.lean`).

use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `IR.Code` (`IR.lean:46`). The expression of a leaf is `MTypedExpr::untyped` of its `MTypedExpr`.
pub enum Code {
    Expr(Rc<MTypedExpr>),
    ActionEq(Uid),
    UidIn(RequestVar, Vec<Uid>, Box<Code>, Box<Code>),
    TypeIs(RequestVar, Name, Box<Code>, Box<Code>),
    Lit(bool),
    Pick(usize),
    SetRes(usize),
    SetErr(usize),
    Seq(Box<Code>, Box<Code>),
    Cond(Box<Code>, Box<Code>),
    Handle(Box<Code>, Box<Code>),
    Guard(Rc<MTypedExpr>, Box<Code>),
    Halt,
    Skip,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn code_size(c: Code) -> nat
    decreases c
{
    match c {
        Code::UidIn(_, _, t, e) => 1 + code_size(*t) + code_size(*e),
        Code::TypeIs(_, _, t, e) => 1 + code_size(*t) + code_size(*e),
        Code::Seq(a, b) => 1 + code_size(*a) + code_size(*b),
        Code::Cond(a, b) => 1 + code_size(*a) + code_size(*b),
        Code::Handle(a, b) => 1 + code_size(*a) + code_size(*b),
        Code::Guard(_, t) => 1 + code_size(*t),
        _ => 1,
    }
}

} // verus!
