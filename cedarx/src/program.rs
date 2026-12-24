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

//! Decoded programs and their load-time verification.
//!
//! The kernel decoder (`cedarx_kernel::decode_program`) turns the bytes of
//! one program (`spec/CedarxSpec/Exec/Wire.lean`) into `Op`s and checks, once, what the VM
//! loop then relies on; this module maps its errors to [`LoadError`]s.
//!
//! - the literal arena holds only well-formed `str`/`uid`/`ip` values, and every
//!   `pshref` names the start of a literal with the stated tag;
//! - every jump goes forward to an instruction of the program, so a run executes
//!   each instruction at most once and needs no fuel;
//! - the stack height before each reachable instruction is the same on every
//!   path to it, is at least what the instruction pops, and no reachable
//!   instruction falls off the end of the program. `max_stack` bounds the
//!   height.
//!
//! The VM still checks cell tags at run time: a tag mismatch is
//! [`crate::VmFailure::Fault`]. With these checks, every `Addr` the VM reads is
//! the address of a value of the expected tag.

#![cfg_attr(not(feature = "internals"), allow(dead_code, unused_imports))]

pub use cedarx_kernel::prog::{CedarError, Op, PatElem, Var};

use cedarx_kernel::{DecodeError, LitError, VerifyError};

use crate::wire::LoadError;

pub use cedarx_kernel::Program;

fn lit_message(e: LitError) -> String {
    let what = match e {
        LitError::TruncatedStr => "truncated string".to_string(),
        LitError::Str => "string is truncated or not UTF-8".to_string(),
        LitError::TruncatedUid => "truncated uid".to_string(),
        LitError::UidType => "uid type is truncated or not UTF-8".to_string(),
        LitError::UidEid => "uid eid is truncated or not UTF-8".to_string(),
        LitError::TruncatedIp => "truncated ip".to_string(),
        LitError::IpRange => "ip version or prefix out of range".to_string(),
        LitError::Tag(t) => format!("unexpected tag {t}"),
    };
    format!("literal arena: {what}")
}

fn verify_message(e: VerifyError) -> String {
    use VerifyError as V;
    match e {
        V::Size => "empty or too long program".to_string(),
        V::NoRange(pc) => format!("instruction {pc}: isInRange with no operand"),
        V::Underflow(pc) => format!("instruction {pc}: pops more cells than the stack has"),
        V::TooHigh(pc) => format!("instruction {pc}: stack too high"),
        V::Successor(pc) => format!("instruction {pc}: a successor is not a later instruction"),
        V::Height(pc) => format!("instruction {pc}: two different stack heights"),
        V::Record(pc) => {
            format!("instruction {pc}: mkrec indices do not match its keys or operands")
        }
        V::EmptyChain(pc) => format!("instruction {pc}: hasAttrs with no attribute"),
        V::Pick(pc) => format!("instruction {pc}: pickst below the stack"),
        V::Dup(pc) => format!("instruction {pc}: dupcel below the stack"),
        V::Handler(pc) => format!("instruction {pc}: trybeg above stack height 0"),
    }
}

/// The compiled policy set offset and message of a kernel decoding error.
pub(crate) fn load_error(e: DecodeError) -> LoadError {
    use DecodeError as D;
    let (offset, msg) = match e {
        D::End(o) => (o, "unexpected end of the compiled policy set".to_string()),
        D::Bool(o, v) => (o, format!("pshbol {v}, not 0 or 1")),
        D::Count(o, n) => (o, format!("count {n} exceeds the remaining bytes")),
        D::NotUtf8(o) => (o, "string is not UTF-8".to_string()),
        D::LitsTooLarge(o) => (o, "literal arena too large".to_string()),
        D::Lits(o, e) => (o, lit_message(e)),
        D::PushRef(o, t, off) => (
            o,
            format!("pshref {t} {off} does not name a literal of that tag"),
        ),
        D::Var(o, c) => (o, format!("bad variable {c}")),
        D::ErrorCode(o, c) => (o, format!("bad error code {c}")),
        D::Char(o, c) => (o, format!("bad char {c}")),
        D::PatElem(o, e) => (o, format!("bad pattern element {e}")),
        D::EmptyChain(o) => (o, "hasatc with no attribute".to_string()),
        D::KeyFlag(o, e) => (o, format!("bad record key flag {e}")),
        D::Opcode(o, op) => (
            o,
            format!(
                "unknown opcode {op} (a compiled policy set of a later version, or not of cedarc)"
            ),
        ),
        D::NumTag(o, t) => (o, format!("pshnum of tag {t}, not a number tag")),
        D::Table(o) => (o, "jmpact UIDs not strictly increasing".to_string()),
        D::Verify(o, e) => (o, verify_message(e)),
    };
    LoadError::decode(offset, msg)
}
