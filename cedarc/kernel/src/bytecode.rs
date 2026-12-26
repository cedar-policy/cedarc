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

//! The bytecode and packed types of `CedarxSpec/Exec`: the instructions and literals the
//! expression compiler emits (`Bytecode.lean`), the packed instructions, arena and
//! programs the loader builds (`Arena.lean`, `VM.lean`, `Authorizer.lean`), and the
//! compiled policy set metadata (`Wire.lean`). A Lean `Nat` is a `usize`, a `String` its UTF-8
//! bytes, a `ByteArray` a `Vec<u8>`, a `List` a `Vec` in the order of the list.

use crate::ext::ipaddr::IpNet;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `ExtOp` (`Bytecode.lean:40`).
pub enum ExtOp {
    Offset,
    DurationSince,
    DecimalLt,
    DecimalLe,
    DecimalGt,
    DecimalGe,
    ToMilliseconds,
    ToSeconds,
    ToMinutes,
    ToHours,
    ToDays,
    ToTime,
    ToDate,
    IsIpv4,
    IsIpv6,
    IsLoopback,
    IsMulticast,
    IsInRange(usize),
}

/// `AttrHint` (`Bytecode.lean:88`).
pub enum AttrHint {
    None,
    Pos(usize),
    Ety(Name),
}

/// `NumKind` (`Arena.lean:309`).
pub enum NumKind {
    Decimal,
    Datetime,
    Duration,
}

/// Cedar's `Error` (`Cedar/Spec/Value.lean:30`).
pub enum Error {
    EntityDoesNotExist,
    AttrDoesNotExist,
    TagDoesNotExist,
    TypeError,
    ArithBoundsError,
    ExtensionError,
}

/// `Instr` (`Bytecode.lean:112`). The `jmpAct` table is a list of (literal, target).
pub enum Instr {
    PushBool(bool),
    PushInt(i64),
    PushNum(NumKind, i64),
    PushStr(usize),
    PushUid(usize),
    PushIp(usize),
    LoadVar(RequestVar),
    Jmp(usize),
    JmpIfFalse(usize),
    JmpIfTrue(usize),
    JmpAct(RequestVar, Vec<(usize, usize)>, usize),
    Not,
    Neg,
    IsEmpty,
    IsType(Name),
    Like(Vec<LikePatElem>),
    Eq,
    Less,
    LessEq,
    Add,
    Sub,
    Mul,
    Mem,
    Contains,
    ContainsAll,
    ContainsAny,
    HasTag,
    GetTag,
    GetAttr(Vec<u8>, AttrHint),
    HasAttr(Vec<u8>),
    HasAttrs(Vec<u8>, Vec<Vec<u8>>),
    MkSet(usize),
    MkRecord(Vec<Vec<u8>>),
    Ext(ExtOp),
    Raise(Error),
    Dup(usize),
    Nip,
    Ret,
    SetRes(usize),
    SetErr(usize),
    TryBeg(usize),
    TryEnd,
    Pick(usize),
    Halt,
}

/// `Lit` (`Bytecode.lean:195`); an IP literal is the parser's `IpNet`.
pub enum Lit {
    Str(Vec<u8>),
    Uid(Uid),
    Ip(IpNet),
}

/// `Compiled` (`Bytecode.lean:203`).
pub struct Compiled {
    pub instrs: Vec<Instr>,
    pub lits: Vec<Lit>,
}

/// `CompiledProg` (`Bytecode.lean:210`).
pub struct CompiledProg {
    pub instrs: Vec<Instr>,
    pub lits: Vec<Lit>,
    pub nres: usize,
}

/// `Packed.Arena` (`Arena.lean:77`).
pub struct Arena {
    pub data: Vec<u8>,
}

/// `PInstr` (`VM.lean:59`). A `Ref` is a `u32`, a tag a `u8`; the `jmpact` table is a
/// list of (ref, target), and a `mkrec_` key of `None` drops its cell.
pub enum PInstr {
    Pshbol(bool),
    Pshint(i64),
    Pshnum(u8, i64),
    Pshref(u8, u32),
    Ldvar(RequestVar),
    Jmpalw(usize),
    Jmpfal(usize),
    Jmptru(usize),
    Jmpact(RequestVar, Vec<(u32, usize)>, usize),
    Retval,
    Notbol,
    Negint,
    Isempt,
    Istype(Vec<u8>),
    Strlik(Vec<LikePatElem>),
    Eqcell,
    Lssint,
    Leqint,
    Addint,
    Subint,
    Mulint,
    Inuids,
    Setcon,
    Setall,
    Setany,
    Hastag,
    Gettag,
    Getatr(Vec<u8>, usize),
    Hasatr(Vec<u8>),
    Hasatc(Vec<u8>, Vec<Vec<u8>>),
    Mkset(usize),
    Mkrec(Vec<Option<Vec<u8>>>),
    Dtoffs,
    Dtsinc,
    Declss,
    Decleq,
    Decgtr,
    Decgeq,
    Dumsec,
    Dusecs,
    Dumins,
    Duhour,
    Dudays,
    Dttime,
    Dtdate,
    Ipisv4,
    Ipisv6,
    Iploop,
    Ipmcst,
    Iprnge(usize),
    Errhlt(Error),
    Dupcel(usize),
    Nipcel,
    Setres(usize),
    Seterr(usize),
    Trybeg(usize),
    Tryend,
    Pickst(usize),
    Haltpg,
}

/// `PProg` (`CedarxSpec/Exec/Authorizer.lean:73`).
pub struct PProg {
    pub prog: Vec<PInstr>,
    pub arena: Arena,
    pub nres: usize,
}

/// `Kind` (`CedarxSpec/Exec/Authorizer.lean:82`).
pub enum Kind {
    Full,
    Decision,
}

/// `SlotTest` (`CedarxSpec/Exec/Authorizer.lean:90`).
pub enum SlotTest {
    None,
    Eq,
    Mem,
}

/// `PTemplate` (`CedarxSpec/Exec/Authorizer.lean:99`).
pub struct PTemplate {
    pub id: Vec<u8>,
    pub effect: Effect,
    pub ptest: SlotTest,
    pub rtest: SlotTest,
    pub prog: PProg,
}

/// `PLink` (`CedarxSpec/Exec/Authorizer.lean:109`).
pub struct PLink {
    pub id: Vec<u8>,
    pub tpl: usize,
    pub uids: Vec<Uid>,
}

/// `PCompiledPolicySet` (`CedarxSpec/Exec/Authorizer.lean:123`).
pub struct PCompiledPolicySet {
    pub kind: Kind,
    pub prog: PProg,
    pub policies: Vec<(Vec<u8>, Effect)>,
    pub templates: Vec<PTemplate>,
    pub links: Vec<PLink>,
    pub forbids: Option<PProg>,
    pub links_digest: Vec<u8>,
}

/// `Wire.Metadata` (`Wire.lean:131`).
pub struct Metadata {
    pub hash: Vec<u8>,
    pub schema_id: Vec<u8>,
    pub payload: Vec<u8>,
    pub sections: Vec<(u32, Vec<u8>)>,
}
