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

//! The text of the disassembly of a cedarx program: a mnemonic and a comment per instruction. The
//! mnemonics are those of `PInstr` (`spec/CedarxSpec/Exec/VM.lean`). Used by the demos
//! (`demo/`, `cedarx-wasm`).

use crate::{Op, PatElem, PolicyInfo};

fn u32_at(b: &[u8], o: usize) -> usize {
    b.get(o..o + 4)
        .map_or(0, |s| u32::from_le_bytes(s.try_into().unwrap()) as usize)
}

fn str_at(b: &[u8], o: usize) -> (String, usize) {
    let n = u32_at(b, o);
    let s = b
        .get(o + 4..o + 4 + n)
        .map_or_else(String::new, |s| String::from_utf8_lossy(s).into_owned());
    (s, o + 4 + n)
}

/// The literal at address `a` of a program's literal segment.
fn literal(lits: &[u8], a: u32) -> String {
    let o = (a & 0x3FFF_FFFF) as usize;
    match lits.get(o) {
        Some(2) => format!("{:?}", str_at(lits, o + 1).0),
        Some(3) => {
            let (ty, o2) = str_at(lits, o + 1);
            format!("{ty}::{:?}", str_at(lits, o2).0)
        }
        Some(6) => {
            let (v6, pre) = (lits[o + 1] != 0, lits[o + 2]);
            let rd = |k: usize| u64::from_le_bytes(lits[k..k + 8].try_into().unwrap());
            let (hi, lo) = (rd(o + 3), rd(o + 11));
            if v6 {
                let x = ((hi as u128) << 64) | lo as u128;
                format!("ip(\"{}/{pre}\")", std::net::Ipv6Addr::from(x))
            } else {
                format!("ip(\"{}/{pre}\")", std::net::Ipv4Addr::from(lo as u32))
            }
        }
        t => format!("<tag {t:?} at {o}>"),
    }
}

fn bytes(b: &[u8]) -> String {
    format!("{:?}", String::from_utf8_lossy(b))
}

pub fn mnemonic(op: &Op, lits: &[u8]) -> String {
    match op {
        Op::PushBool(b) => format!("pshbol {b}"),
        Op::PushInt(i) => format!("pshint {i}"),
        Op::PushNum(tag, i) => format!("pshnum {tag} {i}"),
        Op::PushRef(_, a) => format!("pshref {}", literal(lits, *a)),
        Op::LoadVar(v) => format!("ldvar_ {}", format!("{v:?}").to_lowercase()),
        Op::Jmp(t) => format!("jmpalw @{t}"),
        Op::JmpFalse(t) => format!("jmpfal @{t}"),
        Op::JmpTrue(t) => format!("jmptru @{t}"),
        Op::JmpAct(tbl, d) => {
            let es: Vec<String> = tbl
                .iter()
                .map(|(a, t, _)| format!("{} @{t}", literal(lits, *a)))
                .collect();
            format!("jmpact [{}] @{d}", es.join(", "))
        }
        Op::JmpUid(v, tbl, d) => {
            let es: Vec<String> = tbl
                .iter()
                .map(|(a, t, _)| format!("{} @{t}", literal(lits, *a)))
                .collect();
            format!(
                "jmpuid {} [{}] @{d}",
                format!("{v:?}").to_lowercase(),
                es.join(", ")
            )
        }
        Op::Ret => "retval".into(),
        Op::Dup(k) => format!("dupcel {k}"),
        Op::Nip => "nipcel".into(),
        Op::Not => "notbol".into(),
        Op::Neg => "negint".into(),
        Op::IsEmpty => "isempt".into(),
        Op::IsType(t) => format!("istype {}", bytes(t)),
        Op::Like(p) => format!(
            "strlik {:?}",
            p.iter()
                .map(|e| match e {
                    PatElem::Star => '*',
                    PatElem::Char(c) => char::from_u32(*c).unwrap_or('?'),
                })
                .collect::<String>()
        ),
        Op::Eq => "eqcell".into(),
        Op::Lt => "lssint".into(),
        Op::Le => "leqint".into(),
        Op::Add => "addint".into(),
        Op::Sub => "subint".into(),
        Op::Mul => "mulint".into(),
        Op::In => "inuids".into(),
        Op::Contains => "setcon".into(),
        Op::ContainsAll => "setall".into(),
        Op::ContainsAny => "setany".into(),
        Op::HasTag => "hastag".into(),
        Op::GetTag => "gettag".into(),
        Op::GetAttr(a, g) if *g == u32::MAX => format!("getatr {}", bytes(a)),
        Op::GetAttr(a, g) => format!("getatr {} @{}", bytes(a), g),
        Op::HasAttr(a) => format!("hasatr {}", bytes(a)),
        Op::HasAttrs(az) => format!(
            "hasatc {}",
            az.iter().map(|a| bytes(a)).collect::<Vec<_>>().join(".")
        ),
        Op::MkSet(n) => format!("mkset_ {n}"),
        Op::MkRec(r) => format!(
            "mkrec_ {} [{}]",
            r.n,
            r.keys
                .iter()
                .map(|k| literal(lits, *k))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Op::DtOffset => "dtoffs".into(),
        Op::DtSince => "dtsinc".into(),
        Op::DecLt => "declss".into(),
        Op::DecLe => "decleq".into(),
        Op::DecGt => "decgtr".into(),
        Op::DecGe => "decgeq".into(),
        Op::DurSecs => "dusecs".into(),
        Op::DurMins => "dumins".into(),
        Op::DurHours => "duhour".into(),
        Op::DurMs => "dumsec".into(),
        Op::DurDays => "dudays".into(),
        Op::DtTime => "dttime".into(),
        Op::DtDate => "dtdate".into(),
        Op::IpV4 => "ipisv4".into(),
        Op::IpV6 => "ipisv6".into(),
        Op::IpLoopback => "iploop".into(),
        Op::IpMulticast => "ipmcst".into(),
        Op::IpRange(n) => format!("iprnge {n}"),
        Op::Raise(e) => format!("errhlt {e:?}"),
        Op::SetRes(k) => format!("setres {k}"),
        Op::SetErr(k) => format!("seterr {k}"),
        Op::TryBeg(t) => format!("trybeg {t}"),
        Op::TryEnd => "tryend".into(),
        Op::Pick(d) => format!("pickst {d}"),
        Op::Halt => "haltpg".into(),
        // Load-time superinstructions (`from_bytes_with`); `dump` loads with `from_bytes`.
        Op::VarAttr(v, a, g, t) => format!(
            "ldvar_ {}; getatr {} @{g} (fused, next @{t})",
            format!("{v:?}").to_lowercase(),
            bytes(a)
        ),
        Op::EqLit(_, a, t) => format!("pshref {}; eqcell (fused, next @{t})", literal(lits, *a)),
        Op::LtInt(k, t) => format!("pshint {k}; lssint (fused, next @{t})"),
        Op::LeInt(k, t) => format!("pshint {k}; leqint (fused, next @{t})"),
        Op::SetResLit(k, b, t) => format!("pshbol {b}; setres {k} (fused, next @{t})"),
        Op::VarEqLit(v, _, a, t) => format!(
            "ldvar_ {}; pshref {}; eqcell (fused, next @{t})",
            format!("{v:?}").to_lowercase(),
            literal(lits, *a)
        ),
    }
}

/// What an instruction does, for the disassembly. The stack is a stack of cells; "pop a, b"
/// pops `b` (the top) then `a`. `policies` names the result slots of a full program.
pub fn comment(op: &Op, policies: Option<&[PolicyInfo]>) -> String {
    let slot = |k: &u32| match policies.and_then(|ps| ps.get(*k as usize)) {
        Some(pi) => format!("slot {k} (policy [{k}] {:?} {})", pi.effect, pi.id),
        None => format!("slot {k}"),
    };
    match op {
        Op::PushBool(_) | Op::PushInt(_) | Op::PushNum(..) => "push the literal".into(),
        Op::PushRef(..) => "push the literal (a reference into the literal segment)".into(),
        Op::LoadVar(_) => "push the request variable".into(),
        Op::Jmp(_) => "jump".into(),
        Op::JmpFalse(_) => "pop a boolean; jump if false".into(),
        Op::JmpTrue(_) => "pop a boolean; jump if true".into(),
        Op::JmpAct(..) => "jump on the request's action: to its entry, else to the default".into(),
        Op::JmpUid(..) => {
            "jump on the UID of the variable: to its entry (binary search), else to the default"
                .into()
        }
        Op::Ret => "return the top cell from the subexpression".into(),
        Op::Dup(k) => format!("push a copy of the cell {k} below the top (a shared subexpression)"),
        Op::Nip => "drop the cell below the top".into(),
        Op::Not => "pop a boolean; push its negation".into(),
        Op::Neg => "pop an integer; push its negation (overflow error)".into(),
        Op::IsEmpty => "pop a set; push whether it is empty".into(),
        Op::IsType(_) => "pop an entity; push whether its type is this one (`is`)".into(),
        Op::Like(_) => "pop a string; push whether it matches the pattern (`like`)".into(),
        Op::Eq => "pop a, b; push a == b".into(),
        Op::Lt => "pop a, b; push a < b".into(),
        Op::Le => "pop a, b; push a <= b".into(),
        Op::Add => "pop a, b; push a + b (overflow error)".into(),
        Op::Sub => "pop a, b; push a - b (overflow error)".into(),
        Op::Mul => "pop a, b; push a * b (overflow error)".into(),
        Op::In => "pop a, b; push a `in` b (b an entity or a set of entities)".into(),
        Op::Contains => "pop a, b; push a.contains(b)".into(),
        Op::ContainsAll => "pop a, b; push a.containsAll(b)".into(),
        Op::ContainsAny => "pop a, b; push a.containsAny(b)".into(),
        Op::HasTag => "pop an entity, a key; push whether the entity has the tag".into(),
        Op::GetTag => "pop an entity, a key; push the tag's value (error if absent)".into(),
        Op::GetAttr(_, g) if *g == u32::MAX => {
            "pop a record or entity; push its attribute (error if absent)".into()
        }
        Op::GetAttr(_, g) => format!(
            "pop a record or entity; push its attribute (error if absent), tried at field {g} first"
        ),
        Op::HasAttr(_) => "pop a record or entity; push whether it has the attribute".into(),
        Op::HasAttrs(_) => {
            "pop a record or entity; push whether it has the chain of attributes".into()
        }
        Op::MkSet(n) => format!("pop {n} cells; push the set of them"),
        Op::MkRec(r) => format!("pop {} cells; push the record with these keys", r.n),
        Op::DtOffset => "pop a datetime, a duration; push datetime.offset(duration)".into(),
        Op::DtSince => "pop two datetimes; push a.durationSince(b)".into(),
        Op::DecLt | Op::DecLe | Op::DecGt | Op::DecGe => {
            "pop two decimals; push the comparison".into()
        }
        Op::DurSecs | Op::DurMins | Op::DurHours | Op::DurMs | Op::DurDays => {
            "pop a duration; push it in that unit".into()
        }
        Op::DtTime => "pop a datetime; push its time of day (a duration)".into(),
        Op::DtDate => "pop a datetime; push it at midnight".into(),
        Op::IpV4 | Op::IpV6 | Op::IpLoopback | Op::IpMulticast => "pop an ip; push the test".into(),
        Op::IpRange(n) => {
            format!("pop {n} ips; push whether the first is in the range of the others")
        }
        Op::Raise(_) => "raise this error (the typing shows the evaluation fails here)".into(),
        Op::SetRes(k) => format!("pop a boolean; {} := 1 if true, 0 if false", slot(k)),
        Op::SetErr(k) => format!("{} := the status of the error just caught", slot(k)),
        Op::TryBeg(t) => format!("install an error handler at @{t} for the current stack height"),
        Op::TryEnd => "remove the error handler".into(),
        Op::Pick(d) => format!("push a copy of the cell at depth {d} from the bottom"),
        Op::Halt => "end of the program".into(),
        Op::VarAttr(..)
        | Op::EqLit(..)
        | Op::LtInt(..)
        | Op::LeInt(..)
        | Op::SetResLit(..)
        | Op::VarEqLit(..) => "superinstruction: the two or three instructions shown".into(),
    }
}
