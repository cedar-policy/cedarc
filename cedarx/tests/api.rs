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

//! Unit tests that do not need `cedarc`: compiled policy sets built by hand, load-time
//! verification, the store, and the API entry points.

use std::collections::BTreeMap;

use cedarx::*;

/// A tiny compiled policy set writer (the format of `spec/CedarxSpec/Exec/Wire.lean`).
struct W(Vec<u8>);

impl W {
    /// The magic and the metadata: a hash of zeros and an empty payload.
    fn new() -> Self {
        let z = [0; cedarx_kernel::cepa::HASH_LEN];
        Self::with_metadata(&z, &z, "", &[])
    }
    /// The magic and the metadata: `hash`, the schema id `sid`, `payload` and the
    /// sections `ss`.
    fn with_metadata(hash: &[u8], sid: &[u8], payload: &str, ss: &[(u32, &[u8])]) -> Self {
        let mut w = W(b"CEPA".to_vec());
        w.u32(cedarx_kernel::cepa::CEPA_VERSION);
        w.0.extend_from_slice(hash);
        w.0.extend_from_slice(sid);
        w.str(payload);
        w.u32(ss.len() as u32);
        for (id, s) in ss {
            w.u32(*id).bytes(s);
        }
        w
    }
    fn u8(&mut self, b: u8) -> &mut Self {
        self.0.push(b);
        self
    }
    fn u32(&mut self, n: u32) -> &mut Self {
        self.0.extend_from_slice(&n.to_le_bytes());
        self
    }
    fn str(&mut self, s: &str) -> &mut Self {
        self.u32(s.len() as u32);
        self.0.extend_from_slice(s.as_bytes());
        self
    }
    fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
        self
    }
}

/// A hand-built policy: effect, literal arena, the code of its condition.
type Pol = (u8, Vec<u8>, Code);

/// Append `code` to `out`, its jump targets relocated by `base`.
fn emit(out: &mut Vec<u8>, base: u32, code: &Code) {
    let mut bytes = code.0.clone();
    for &at in &code.2 {
        let t = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) + base;
        bytes[at..at + 4].copy_from_slice(&t.to_le_bytes());
    }
    out.extend_from_slice(&bytes);
}

/// The policy table of `policies`, then the kind byte, and the literal arena
/// they share; every policy that has one must give the same.
fn table(policies: &[Pol], kind: u8) -> (W, Vec<u8>) {
    let mut w = W::new();
    w.u32(policies.len() as u32);
    for (i, (eff, _, _)) in policies.iter().enumerate() {
        w.str(&format!("p{i}")).u8(*eff);
    }
    w.u8(kind);
    let lits: Vec<u8> = policies
        .iter()
        .map(|p| p.1.clone())
        .find(|l| !l.is_empty())
        .unwrap_or_default();
    assert!(policies.iter().all(|p| p.1.is_empty() || p.1 == lits));
    (w, lits)
}

/// The compiled policy set of kind full of the policy set `policies`, as `compilePolicySet` lays
/// it out in `plain` mode (`spec/CedarcSpec/Exec/FullPath.lean`,
/// `spec/CedarcSpec/Exec/Assemble.lean`). The program is, per policy `i` with
/// condition code `c` (`L` instructions) at `b`: `trybeg H; c; setres i;
/// tryend; jmpalw E; H: seterr i; E:`, then `haltpg`.
fn artifact(policies: &[Pol]) -> Vec<u8> {
    let (mut w, lits) = table(policies, cedarx_kernel::KIND_FULL);
    let mut code = Vec::new();
    let mut b = 0u32;
    for (i, (_, _, c)) in policies.iter().enumerate() {
        let l = c.1;
        code.push(TRYBEG);
        code.extend_from_slice(&(b + l + 4).to_le_bytes());
        emit(&mut code, b + 1, c);
        code.push(SETRES);
        code.extend_from_slice(&(i as u32).to_le_bytes());
        code.push(TRYEND);
        code.push(JMPALW);
        code.extend_from_slice(&(b + l + 5).to_le_bytes());
        code.push(SETERR);
        code.extend_from_slice(&(i as u32).to_le_bytes());
        b += l + 5;
    }
    code.push(HALTPG);
    w.u32(policies.len() as u32).bytes(&lits).u32(b + 1);
    w.0.extend_from_slice(&code);
    w.0
}

/// The compiled policy set of kind decision of the policy set `policies`: the program runs the
/// forbids, then the permits; a satisfied forbid halts, a satisfied permit
/// sets slot 0 and halts.
fn decision_artifact(policies: &[Pol]) -> Vec<u8> {
    let (mut w, lits) = table(policies, cedarx_kernel::KIND_DECISION);
    let mut code = Vec::new();
    let mut b = 0u32;
    for permit in [false, true] {
        for (eff, _, c) in policies {
            if (*eff == 0) != permit {
                continue;
            }
            let l = c.1;
            let n = if permit { l + 8 } else { l + 6 };
            code.push(TRYBEG);
            code.extend_from_slice(&(b + n).to_le_bytes());
            emit(&mut code, b + 1, c);
            code.push(JMPFAL);
            code.extend_from_slice(&(b + n - 2).to_le_bytes());
            if permit {
                code.extend_from_slice(&[PSHBOL, 1, SETRES, 0, 0, 0, 0]);
            }
            code.push(HALTPG);
            code.push(JMPALW);
            code.extend_from_slice(&(b + n - 2).to_le_bytes());
            code.push(TRYEND);
            code.push(JMPALW);
            code.extend_from_slice(&(b + n).to_le_bytes());
            b += n;
        }
    }
    code.push(HALTPG);
    w.u32(1).bytes(&lits).u32(b + 1);
    w.0.extend_from_slice(&code);
    w.0
}

/// Instruction bytes, the instruction count, and the positions of jump
/// targets (relative to the policy's first instruction).
#[derive(Default)]
struct Code(Vec<u8>, u32, Vec<usize>);

impl Code {
    fn op(mut self, b: u8) -> Self {
        self.0.push(b);
        self.1 += 1;
        self
    }
    fn arg_u8(mut self, b: u8) -> Self {
        self.0.push(b);
        self
    }
    fn arg_u32(mut self, n: u32) -> Self {
        self.0.extend_from_slice(&n.to_le_bytes());
        self
    }
    /// A jump target, relative to the policy's first instruction.
    fn arg_target(mut self, n: u32) -> Self {
        self.2.push(self.0.len());
        self.arg_u32(n)
    }
    fn arg_i64(mut self, n: i64) -> Self {
        self.0.extend_from_slice(&n.to_le_bytes());
        self
    }
    fn arg_str(mut self, s: &str) -> Self {
        self = self.arg_u32(s.len() as u32);
        self.0.extend_from_slice(s.as_bytes());
        self
    }
    fn policy(self, effect: u8, lits: Vec<u8>) -> Pol {
        (effect, lits, self)
    }
}

const PSHBOL: u8 = 0;
const PSHINT: u8 = 1;
const PSHREF: u8 = 2;
const LDVAR: u8 = 3;
const JMPALW: u8 = 4;
const JMPFAL: u8 = 5;
const RETVAL: u8 = 7;
const NOTBOL: u8 = 8;
const EQCELL: u8 = 13;
const ADDINT: u8 = 16;
const INUIDS: u8 = 19;
const GETATR: u8 = 25;
const MKSET: u8 = 28;
const MKREC: u8 = 29;
const ERRHLT: u8 = 47;
const SETRES: u8 = 48;
const SETERR: u8 = 49;
const TRYBEG: u8 = 50;
const TRYEND: u8 = 51;
const PICKST: u8 = 52;
const HALTPG: u8 = 53;
const LSSINT: u8 = 14;
const DECLSS: u8 = 32;
const DTOFFS: u8 = 30;
const DTSINC: u8 = 31;
const DUMSEC: u8 = 58;
const PSHNUM: u8 = 57;
const TAG_DEC: u8 = 7;
const TAG_DT: u8 = 8;
const TAG_DUR: u8 = 9;

fn uid(ty: &str, id: &str) -> EntityUid {
    EntityUid::parse_type(ty, id)
}

fn request(p: &str) -> Request {
    Request {
        principal: uid("User", p),
        action: uid("Action", "read"),
        resource: uid("Doc", "d"),
        context: BTreeMap::new(),
    }
}

fn store() -> UncheckedStore {
    UncheckedStore::new([
        Entity::new(uid("User", "alice"))
            .parent(uid("Group", "g"))
            .attr("age", Value::Long(30)),
        Entity::new(uid("Group", "g")).parent(uid("Group", "top")),
        Entity::new(uid("Group", "top")),
        Entity::new(uid("Doc", "d")),
    ])
    .unwrap()
}

/// A literal arena with one UID `Group::"top"` at offset 0.
fn lit_top() -> Vec<u8> {
    let mut a = vec![3u8];
    a.extend_from_slice(&5u32.to_le_bytes());
    a.extend_from_slice(b"Group");
    a.extend_from_slice(&3u32.to_le_bytes());
    a.extend_from_slice(b"top");
    a
}

#[test]
fn authorize_hand_built() {
    // p0: permit when principal in Group::"top" (transitive).
    let p0 = Code::default()
        .op(LDVAR)
        .arg_u8(0)
        .op(PSHREF)
        .arg_u8(3)
        .arg_u32(0)
        .op(INUIDS);
    // p1: forbid when principal.age + 1 == 31 && !false
    let p1 = Code::default()
        .op(LDVAR)
        .arg_u8(0)
        .op(GETATR)
        .arg_str("age")
        .arg_u32(u32::MAX)
        .op(PSHINT)
        .arg_i64(1)
        .op(ADDINT)
        .op(PSHINT)
        .arg_i64(31)
        .op(EQCELL)
        .op(JMPFAL)
        .arg_target(10)
        .op(PSHBOL)
        .arg_u8(0)
        .op(NOTBOL)
        .op(JMPALW)
        .arg_target(11)
        .op(PSHBOL) // 10
        .arg_u8(0); // 11: the end of the condition
    // p2: permit when [1, 1, 2] == [2, 1] (mkset dedups) — a record literal
    // {b: 1, a: 2} == {a: 2, b: 1} would be similar.
    let p2 = Code::default()
        .op(PSHINT)
        .arg_i64(1)
        .op(PSHINT)
        .arg_i64(1)
        .op(PSHINT)
        .arg_i64(2)
        .op(MKSET)
        .arg_u32(3)
        .op(PSHINT)
        .arg_i64(2)
        .op(PSHINT)
        .arg_i64(1)
        .op(MKSET)
        .arg_u32(2)
        .op(EQCELL);
    // p3: record literal {b: 1, a: 2, b: 9} == {a: 2, b: 1}: the repeated key
    // keeps its first value.
    let p3 = Code::default()
        .op(PSHINT)
        .arg_i64(1)
        .op(PSHINT)
        .arg_i64(2)
        .op(PSHINT)
        .arg_i64(9)
        .op(MKREC)
        .arg_u32(3)
        .arg_u8(1)
        .arg_str("b")
        .arg_u8(1)
        .arg_str("a")
        .arg_u8(1)
        .arg_str("b")
        .op(PSHINT)
        .arg_i64(2)
        .op(PSHINT)
        .arg_i64(1)
        .op(MKREC)
        .arg_u32(2)
        .arg_u8(1)
        .arg_str("a")
        .arg_u8(1)
        .arg_str("b")
        .op(EQCELL);
    // p4: permit, raises an error.
    let p4 = Code::default().op(ERRHLT).arg_u8(4);
    let pols = [
        p0.policy(0, lit_top()),
        p1.policy(1, vec![]),
        p2.policy(0, vec![]),
        p3.policy(0, vec![]),
        p4.policy(0, vec![]),
    ];
    let bytes = artifact(&pols);
    let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&bytes).unwrap();
    let dbytes = decision_artifact(&pols);
    let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dbytes).unwrap();
    let store = store();
    let mut vm = Vm::new();

    let alice = LoadedRequest::new(&request("alice")).unwrap();
    let r = set.is_authorized(&mut vm, &store, &alice).unwrap();
    assert_eq!(r.decision, Decision::Deny);
    assert_eq!(r.determining, vec![1]);
    assert_eq!(r.erroring, vec![(4, CedarError::ArithBoundsError)]);
    assert_eq!(
        dset.decide(&mut vm, &store, &alice).unwrap(),
        Decision::Deny
    );

    // bob is not an entity: p0 false, p1 errors (entity does not exist).
    let bob = LoadedRequest::new(&request("bob")).unwrap();
    let r = set.is_authorized(&mut vm, &store, &bob).unwrap();
    assert_eq!(r.decision, Decision::Allow);
    assert_eq!(r.determining, vec![2, 3]);
    assert_eq!(
        r.erroring,
        vec![
            (1, CedarError::EntityDoesNotExist),
            (4, CedarError::ArithBoundsError)
        ]
    );
    assert_eq!(
        set.evaluate(&mut vm, &store, &bob, 0).unwrap(),
        PolicyResult::Bool(false)
    );

    // `is_authorized_into` reusing one response gives the answers of `is_authorized`,
    // whatever the previous request left in it.
    let mut out = cedarx::Response::default();
    for _ in 0..3 {
        for req in [&alice, &bob] {
            set.is_authorized_into(&mut vm, &store, req, &mut out)
                .unwrap();
            assert_eq!(out, set.is_authorized(&mut vm, &store, req).unwrap());
        }
    }

    // A UncheckedSession gives the same answers, reusing its buffers.
    let mut ds = UncheckedSession::new(&dset, &store);
    let mut s = UncheckedSession::new(&set, &store);
    for _ in 0..3 {
        assert_eq!(ds.decide(&request("alice")).unwrap(), Decision::Deny);
        assert_eq!(ds.decide(&request("bob")).unwrap(), Decision::Allow);
        assert_eq!(
            s.is_authorized(&request("bob")).unwrap().decision,
            Decision::Allow
        );
    }

    // The load-time rewrites give the same answers, and the kind check is the same.
    let oset: UncheckedPolicySet =
        UncheckedPolicySet::from_bytes_with(&bytes, &cedarx::LoadOptions { optimize: true })
            .unwrap();
    let odset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
        &dbytes,
        &cedarx::LoadOptions { optimize: true },
    )
    .unwrap();
    for req in [&alice, &bob] {
        assert_eq!(
            oset.is_authorized(&mut vm, &store, req).unwrap(),
            set.is_authorized(&mut vm, &store, req).unwrap()
        );
        assert_eq!(
            odset.decide(&mut vm, &store, req).unwrap(),
            dset.decide(&mut vm, &store, req).unwrap()
        );
        for p in 0..set.policies().len() as u32 {
            assert_eq!(
                oset.evaluate(&mut vm, &store, req, p).unwrap(),
                set.evaluate(&mut vm, &store, req, p).unwrap()
            );
        }
    }
    assert!(
        UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
            &bytes,
            &cedarx::LoadOptions { optimize: true }
        )
        .is_err()
    );

    // A compiled policy set of the other kind is rejected at load.
    let e = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&bytes).unwrap_err();
    assert!(
        e.message()
            .contains("a full program, expected a decision program"),
        "{e}"
    );
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&dbytes).unwrap_err();
    assert!(
        e.message()
            .contains("a decision program, expected a full program"),
        "{e}"
    );
    // the kind byte: after the magic, the metadata (8 + 32 + 32 + 4 bytes, and
    // 4 for no section), the number of policies and five entries `p0`..`p4`
    assert_eq!(e.offset().unwrap(), 80 + 4 + 5 * 7);
    assert_eq!(dbytes[e.offset().unwrap()], cedarx_kernel::KIND_DECISION);

    // The program is not told the request's environment: another action is
    // run as well (p0, p2, p3 do not read the action).
    let mut other = request("alice");
    other.action = uid("Action", "write");
    assert_eq!(s.is_authorized(&other).unwrap().decision, Decision::Deny);
}

/// A compiled policy set of kind full of one permit policy whose program is `full`, of `n`
/// instructions.
fn one_prog(full: &[u8], n: u32) -> Vec<u8> {
    let mut w = W::new();
    w.u32(1).str("p0").u8(0).u8(cedarx_kernel::KIND_FULL);
    w.u32(1).bytes(&[]).u32(n);
    w.0.extend_from_slice(full);
    w.0
}

#[test]
fn metadata() {
    let hash: Vec<u8> = (0..32).collect();
    let sid = [7u8; 32];
    let art_with = |sid: &[u8], ss: &[(u32, &[u8])]| {
        let mut w = W::with_metadata(&hash, sid, "tenant=α", ss);
        // `pshbol true; setres 0; haltpg`
        w.u32(1).str("p0").u8(0).u8(cedarx_kernel::KIND_FULL);
        w.u32(1).bytes(&[]).u32(3);
        w.0.extend_from_slice(&[0, 1, 48, 0, 0, 0, 0, 53]);
        w.0
    };
    let art = |ss: &[(u32, &[u8])]| art_with(&sid, ss);
    let b = art(&[(1, b""), (5, b"later")]);
    let set = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&b).unwrap();
    assert_eq!(
        set.metadata(),
        &Metadata {
            version: 1,
            input_hash: hash.clone().try_into().unwrap(),
            payload: "tenant=α".to_string(),
            schema_id: Some(sid),
            sections: vec![(1, vec![]), (5, b"later".to_vec())],
        }
    );
    // the kind check reports the offset of the kind byte after the sections
    let e = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&b).unwrap_err();
    assert_eq!(e.offset().unwrap(), b.len() - 21, "{e}");
    // no section, and a schema id of zeros
    let set =
        UncheckedPolicySet::<kind::FullProgram>::from_bytes(&art_with(&[0; 32], &[])).unwrap();
    assert_eq!(set.metadata().schema_id, None);
    assert!(set.metadata().sections.is_empty());
    // a critical section this version does not know (`0x8000_0001` is the
    // links section)
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&art(&[(0x8000_0002, b"")]))
        .unwrap_err();
    assert!(e.message().contains("critical"), "{e}");
    // a version other than 1
    for v in [0, 2] {
        let mut b = art(&[]);
        b[4] = v;
        let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&b).unwrap_err();
        let want = format!("compiled policy set version {v}, expected 1 to 1");
        assert!(e.message().contains(&want), "{e}");
    }
}

#[test]
fn program_structure() {
    let store = store();
    let mut vm = Vm::new();
    let req = LoadedRequest::new(&request("alice")).unwrap();
    let run = |b: &[u8], n: u32, vm: &mut Vm| {
        let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&one_prog(b, n)).unwrap();
        set.is_authorized(vm, &store, &req)
    };
    // A program that returns a value instead of halting.
    assert_eq!(
        run(&[PSHBOL, 1, RETVAL], 2, &mut vm),
        Err(AuthzError::Vm(VmFailure::Fault))
    );
    // A Cedar error with no handler ends the run.
    assert_eq!(
        run(&[ERRHLT, 4, HALTPG], 2, &mut vm),
        Err(AuthzError::Vm(VmFailure::Fault))
    );
    // A result slot that the program does not have.
    assert_eq!(
        run(&[PSHBOL, 1, SETRES, 1, 0, 0, 0, HALTPG], 3, &mut vm),
        Err(AuthzError::Vm(VmFailure::Fault))
    );
    // A second handler while one is installed.
    assert_eq!(
        run(
            &[TRYBEG, 3, 0, 0, 0, TRYBEG, 3, 0, 0, 0, HALTPG, HALTPG],
            4,
            &mut vm
        ),
        Err(AuthzError::Vm(VmFailure::Fault))
    );
    // pickst copies a cell from the bottom of the stack: `pshbol 1; pshbol 0;
    // pickst 0; setres 0; ...`, the two cells left below are fine for haltpg.
    let r = run(
        &[
            PSHBOL, 1, PSHBOL, 0, PICKST, 0, 0, 0, 0, SETRES, 0, 0, 0, 0, HALTPG,
        ],
        5,
        &mut vm,
    )
    .unwrap();
    assert_eq!(r.decision, Decision::Allow);
    // Two handlers in turn: `0: trybeg 2; 1: errhlt; 2: trybeg 4; 3: errhlt;
    // 4: seterr 0; haltpg`. The slot holds the status of the second error.
    let r = run(
        &[
            TRYBEG, 2, 0, 0, 0, ERRHLT, 4, TRYBEG, 4, 0, 0, 0, ERRHLT, 1, SETERR, 0, 0, 0, 0,
            HALTPG,
        ],
        6,
        &mut vm,
    )
    .unwrap();
    assert_eq!(r.erroring, vec![(0, CedarError::AttrDoesNotExist)]);
    // A handler before the instruction that raises: the catch jumps back.
    // `0: trybeg 2; 1: jmpalw 3; 2: seterr 0; 3: errhlt`: the error at 3 is
    // caught at 2, and the second run of 3 would be the fifth step of a
    // program of four instructions, past its fuel. Compiled programs never
    // jump back.
    assert_eq!(
        run(
            &[
                TRYBEG, 2, 0, 0, 0, JMPALW, 3, 0, 0, 0, SETERR, 0, 0, 0, 0, ERRHLT, 4
            ],
            4,
            &mut vm
        ),
        Err(AuthzError::Vm(VmFailure::OutOfFuel))
    );
}

#[test]
fn faults_on_ill_typed_operands() {
    // `!1` faults: notbol on an int.
    let p = Code::default().op(PSHINT).arg_i64(1).op(NOTBOL);
    let set =
        UncheckedPolicySet::<kind::FullProgram>::from_bytes(&artifact(&[p.policy(0, vec![])]))
            .unwrap();
    let store = store();
    let mut vm = Vm::new();
    let req = LoadedRequest::new(&request("alice")).unwrap();
    assert_eq!(
        set.is_authorized(&mut vm, &store, &req),
        Err(AuthzError::Vm(VmFailure::Fault))
    );
    // A non-boolean result faults too (in `setres`).
    let p = Code::default().op(PSHINT).arg_i64(1);
    let set =
        UncheckedPolicySet::<kind::FullProgram>::from_bytes(&artifact(&[p.policy(0, vec![])]))
            .unwrap();
    assert_eq!(
        set.evaluate(&mut vm, &store, &req, 0),
        Err(AuthzError::Vm(VmFailure::Fault))
    );
}

/// Decimals, datetimes and durations have their own tags: an operator of one
/// kind faults on a number of another, and the results have the tags of
/// their kind.
#[test]
fn number_kinds() {
    let store = store();
    let mut vm = Vm::new();
    let req = LoadedRequest::new(&request("alice")).unwrap();
    let run = |code: Code, vm: &mut Vm| {
        let set = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&artifact(&[
            code.policy(0, vec![])
        ]))
        .unwrap();
        set.is_authorized(vm, &store, &req).map(|r| r.decision)
    };
    let fault = Err(AuthzError::Vm(VmFailure::Fault));
    // `decimal < 5` and `5 < decimal`: `lssint` on a decimal.
    let dec = |c: Code| c.op(PSHNUM).arg_u8(TAG_DEC).arg_i64(3);
    let int = |c: Code| c.op(PSHINT).arg_i64(5);
    assert_eq!(run(int(dec(Code::default())).op(LSSINT), &mut vm), fault);
    assert_eq!(run(dec(int(Code::default())).op(LSSINT), &mut vm), fault);
    // `decimal.lessThan(5)`: `declss` on an integer.
    assert_eq!(run(int(dec(Code::default())).op(DECLSS), &mut vm), fault);
    // `decimal == 3` is false: the tags differ.
    let p = Code::default()
        .op(PSHNUM)
        .arg_u8(TAG_DEC)
        .arg_i64(3)
        .op(PSHINT)
        .arg_i64(3)
        .op(EQCELL);
    assert_eq!(run(p, &mut vm), Ok(Decision::Deny));
    // `decimal.lessThan(decimal)` is a boolean.
    let p = dec(dec(Code::default())).op(DECLSS);
    assert_eq!(run(p, &mut vm), Ok(Decision::Deny));
    // `datetime.offset(duration) < datetime`: `dtoffs` returns a datetime.
    let p = Code::default()
        .op(PSHNUM)
        .arg_u8(TAG_DT)
        .arg_i64(0)
        .op(PSHNUM)
        .arg_u8(TAG_DUR)
        .arg_i64(1)
        .op(DTOFFS)
        .op(PSHNUM)
        .arg_u8(TAG_DT)
        .arg_i64(2)
        .op(LSSINT);
    assert_eq!(run(p, &mut vm), Ok(Decision::Allow));
    // `durationSince` returns a duration, which `<` does not compare with a
    // datetime.
    let p = Code::default()
        .op(PSHNUM)
        .arg_u8(TAG_DT)
        .arg_i64(5)
        .op(PSHNUM)
        .arg_u8(TAG_DT)
        .arg_i64(2)
        .op(DTSINC)
        .op(PSHNUM)
        .arg_u8(TAG_DT)
        .arg_i64(9)
        .op(LSSINT);
    assert_eq!(run(p, &mut vm), fault);
    // `duration.toMilliseconds() < 2` is a comparison of integers.
    let p = Code::default()
        .op(PSHNUM)
        .arg_u8(TAG_DUR)
        .arg_i64(1)
        .op(DUMSEC)
        .op(PSHINT)
        .arg_i64(2)
        .op(LSSINT);
    assert_eq!(run(p, &mut vm), Ok(Decision::Allow));
    // `pshnum` of a tag that is not a number tag is rejected.
    let e = load_err(
        Code::default()
            .op(PSHNUM)
            .arg_u8(5)
            .arg_i64(0)
            .policy(0, vec![]),
    );
    assert!(e.contains("pshnum of tag 5"), "{e}");
}

fn load_err(p: Pol) -> String {
    UncheckedPolicySet::<kind::FullProgram>::from_bytes(&artifact(&[p]))
        .unwrap_err()
        .message()
        .to_string()
}

#[test]
fn rejects_bad_programs() {
    // Backward jump.
    let e = load_err(
        Code::default()
            .op(PSHBOL)
            .arg_u8(1)
            .op(JMPALW)
            .arg_target(0)
            .policy(0, vec![]),
    );
    assert!(e.contains("not a later instruction"), "{e}");
    // A condition that leaves two cells: the end of the block is reached
    // with height 1 (after `setres`) and 0 (after the handler).
    let e = load_err(
        Code::default()
            .op(PSHBOL)
            .arg_u8(1)
            .op(PSHBOL)
            .arg_u8(1)
            .policy(0, vec![]),
    );
    assert!(e.contains("stack heights"), "{e}");
    // Stack underflow.
    let e = load_err(
        Code::default()
            .op(PSHBOL)
            .arg_u8(1)
            .op(EQCELL)
            .policy(0, vec![]),
    );
    assert!(e.contains("pops more cells"), "{e}");
    // Different heights at a join.
    let e = load_err(
        Code::default()
            .op(PSHBOL)
            .arg_u8(1)
            .op(JMPFAL)
            .arg_target(3)
            .op(PSHBOL)
            .arg_u8(1)
            .policy(0, vec![]),
    );
    assert!(e.contains("stack heights"), "{e}");
    // pshref to something that is not a literal start, or with the wrong tag.
    let e = load_err(
        Code::default()
            .op(PSHREF)
            .arg_u8(3)
            .arg_u32(1)
            .policy(0, lit_top()),
    );
    assert!(e.contains("does not name a literal"), "{e}");
    let e = load_err(
        Code::default()
            .op(PSHREF)
            .arg_u8(2)
            .arg_u32(0)
            .policy(0, lit_top()),
    );
    assert!(e.contains("does not name a literal"), "{e}");
    // A literal arena with a set in it.
    let e = load_err(
        Code::default()
            .op(PSHBOL)
            .arg_u8(1)
            .policy(0, vec![4, 0, 0, 0, 0]),
    );
    assert!(e.contains("unexpected tag"), "{e}");
    // A handler installed above stack height 0.
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&one_prog(
        &[PSHBOL, 1, TRYBEG, 3, 0, 0, 0, SETRES, 0, 0, 0, 0, HALTPG],
        4,
    ))
    .unwrap_err()
    .message()
    .to_string();
    assert!(e.contains("trybeg above stack height 0"), "{e}");
    // Unknown opcode.
    let e = load_err(Code::default().op(200).policy(0, vec![]));
    assert!(e.contains("unknown opcode 200"), "{e}");
    // A boolean other than 0 and 1.
    let e = load_err(Code::default().op(PSHBOL).arg_u8(2).policy(0, vec![]));
    assert!(e.contains("pshbol 2, not 0 or 1"), "{e}");
    // Truncated compiled policy set and bad magic.
    let mut b = artifact(&[Code::default().op(PSHBOL).arg_u8(1).policy(0, vec![])]);
    b.pop();
    assert!(UncheckedPolicySet::<kind::FullProgram>::from_bytes(&b).is_err());
    assert!(UncheckedPolicySet::<kind::FullProgram>::from_bytes(b"XXXX").is_err());
}

#[test]
fn store_closure_and_types() {
    let s = store();
    assert_eq!(s.len(), 4);
    assert_eq!(EntityTypeName::parse("A::B::C").encoded(), "A:/B:/C");
    assert_eq!(EntityTypeName::parse("User").encoded(), "User");
    assert_eq!(
        EntityTypeName::from_components(["a:b"], "c").encoded(),
        "a::b:/c"
    );
    assert!(UncheckedStore::new([Entity::new(uid("A", "x")), Entity::new(uid("A", "x"))]).is_err());
}

#[test]
fn shareable() {
    fn send_sync<T: Send + Sync>() {}
    fn send<T: Send>() {}
    send_sync::<UncheckedPolicySet>();
    send_sync::<UncheckedStore>();
    send_sync::<LoadedRequest>();
    send::<Vm>();
}

/// A literal arena with the UIDs `Action::"read"` (offset 0) and
/// `Action::"write"` (offset 19).
fn lit_actions() -> Vec<u8> {
    let mut a = Vec::new();
    for id in ["read", "write"] {
        a.push(3u8);
        a.extend_from_slice(&6u32.to_le_bytes());
        a.extend_from_slice(b"Action");
        a.extend_from_slice(&(id.len() as u32).to_le_bytes());
        a.extend_from_slice(id.as_bytes());
    }
    a
}

/// A compiled policy set of one permit policy whose full program is `jmpact` on
/// `entries` (literal offset, target), default 7, then `1: pshbol 1; setres 0;
/// haltpg`, `4: pshbol 0; setres 0; haltpg`, `7: haltpg`.
fn jmpact_prog(entries: &[(u32, u32)]) -> Vec<u8> {
    let mut code = vec![56u8];
    code.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (o, t) in entries {
        code.extend_from_slice(&o.to_le_bytes());
        code.extend_from_slice(&t.to_le_bytes());
    }
    code.extend_from_slice(&7u32.to_le_bytes());
    code.extend_from_slice(&[PSHBOL, 1, SETRES, 0, 0, 0, 0, HALTPG]);
    code.extend_from_slice(&[PSHBOL, 0, SETRES, 0, 0, 0, 0, HALTPG, HALTPG]);
    let mut w = W::new();
    w.u32(1).str("p0").u8(0).u8(cedarx_kernel::KIND_FULL);
    w.u32(1).bytes(&lit_actions()).u32(8);
    w.0.extend_from_slice(&code);
    w.0
}

#[test]
fn jmpact_dispatch() {
    // In the key order of the index (the fingerprint, the last 8 bytes of the
    // key, first), `read` comes before `write`.
    let set = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpact_prog(&[(0, 1), (19, 4)]))
        .unwrap();
    let store = store();
    let mut vm = Vm::new();
    let decide = |a: &str, vm: &mut Vm| {
        let mut r = request("alice");
        r.action = uid("Action", a);
        let req = LoadedRequest::new(&r).unwrap();
        set.is_authorized(vm, &store, &req).unwrap().decision
    };
    assert_eq!(decide("read", &mut vm), Decision::Allow);
    assert_eq!(decide("write", &mut vm), Decision::Deny);
    assert_eq!(decide("list", &mut vm), Decision::Deny);
    // The same UIDs in the other order, or twice, are rejected.
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpact_prog(&[(19, 4), (0, 1)]))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("not strictly increasing"), "{e}");
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpact_prog(&[(0, 1), (0, 4)]))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("not strictly increasing"), "{e}");
    // An entry that is not a UID literal.
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpact_prog(&[(1, 1)]))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("does not name a literal"), "{e}");
    // A target before the instruction.
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpact_prog(&[(0, 0)]))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("not a later instruction"), "{e}");
}

/// A literal arena with the UIDs `User::"alice"` (offset 0) and `User::"bob"` (offset 18).
fn lit_users() -> Vec<u8> {
    let mut a = Vec::new();
    for id in ["alice", "bob"] {
        a.push(3u8);
        a.extend_from_slice(&4u32.to_le_bytes());
        a.extend_from_slice(b"User");
        a.extend_from_slice(&(id.len() as u32).to_le_bytes());
        a.extend_from_slice(id.as_bytes());
    }
    a
}

/// A compiled policy set of one permit policy whose full program is `jmpuid v` on `entries`
/// (literal offset, target), default 7, then `1: pshbol 1; setres 0; haltpg`,
/// `4: pshbol 0; setres 0; haltpg`, `7: haltpg`; `v` is the variable byte.
fn jmpuid_prog(v: u8, entries: &[(u32, u32)]) -> Vec<u8> {
    let mut code = vec![61u8, v];
    code.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (o, t) in entries {
        code.extend_from_slice(&o.to_le_bytes());
        code.extend_from_slice(&t.to_le_bytes());
    }
    code.extend_from_slice(&7u32.to_le_bytes());
    code.extend_from_slice(&[PSHBOL, 1, SETRES, 0, 0, 0, 0, HALTPG]);
    code.extend_from_slice(&[PSHBOL, 0, SETRES, 0, 0, 0, 0, HALTPG, HALTPG]);
    let mut w = W::new();
    w.u32(1).str("p0").u8(0).u8(cedarx_kernel::KIND_FULL);
    w.u32(1).bytes(&lit_users()).u32(8);
    w.0.extend_from_slice(&code);
    w.0
}

#[test]
fn jmpuid_dispatch() {
    // `alice` is the target at 1 and `bob` at 4, in whichever order the key order of the index
    // puts them: exactly one of the two orders of the table loads.
    let entries = |a: u32, b: u32| [(0u32, a), (18u32, b)];
    let pair = [entries(1, 4), [(18, 4), (0, 1)]];
    let loaded: Vec<_> = pair
        .iter()
        .filter_map(|e| {
            UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(0, e)).ok()
        })
        .collect();
    assert_eq!(loaded.len(), 1);
    let set = &loaded[0];
    let store = store();
    let mut vm = Vm::new();
    let decide = |p: &str, vm: &mut Vm| {
        let req = LoadedRequest::new(&request(p)).unwrap();
        set.is_authorized(vm, &store, &req).unwrap().decision
    };
    assert_eq!(decide("alice", &mut vm), Decision::Allow);
    assert_eq!(decide("bob", &mut vm), Decision::Deny);
    assert_eq!(decide("carol", &mut vm), Decision::Deny);
    // On the resource, which is `Doc::"d"` in these requests: no entry matches.
    let order = pair
        .iter()
        .find(|e| UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(0, *e)).is_ok())
        .unwrap();
    let on_res =
        UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(2, order)).unwrap();
    let req = LoadedRequest::new(&request("alice")).unwrap();
    assert_eq!(
        on_res
            .is_authorized(&mut vm, &store, &req)
            .unwrap()
            .decision,
        Decision::Deny
    );
    // The action and the context are not variables of `jmpuid` (`jmpact` is the action's).
    for v in [1u8, 3] {
        let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(v, order))
            .unwrap_err()
            .message()
            .to_string();
        assert!(e.contains("bad variable"), "{e}");
    }
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(9, order))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("bad variable"), "{e}");
    // The rules of `jmpact` hold: the same UID twice, or a target before the instruction.
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(0, &[(0, 1), (0, 4)]))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("not strictly increasing"), "{e}");
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&jmpuid_prog(0, &[(0, 0)]))
        .unwrap_err()
        .message()
        .to_string();
    assert!(e.contains("not a later instruction"), "{e}");
}

/// `pshbol b; setres 0; haltpg`, with one result slot.
fn one_slot(w: &mut W, b: bool) {
    w.u32(1).bytes(&[]).u32(3);
    w.0.extend_from_slice(&[PSHBOL, b as u8, SETRES, 0, 0, 0, 0, HALTPG]);
}

/// `haltpg`, with one result slot: a decision program that denies.
fn deny(w: &mut W) {
    w.u32(1).bytes(&[]).u32(1).u8(HALTPG);
}

/// A compiled policy set with the links section (`Wire.encodeLinks`): the static permit
/// `s0` (`false`); the templates `T` (permit, `principal in ?principal`) and
/// `F` (forbid, `principal == ?principal`), whose blocks are `true`; the links
/// `L0` (`T`, `Group::"top"`), `L1` (`T`, `Group::"other"`) and `L2` (`F`,
/// `User::"bob"`).
fn links_artifact(kind: u8) -> Vec<u8> {
    let mut s = W(vec![9u8; cedarx_kernel::cepa::HASH_LEN]);
    s.u32(2);
    // each block: its length, then its program
    let mut blk = W(Vec::new());
    one_slot(&mut blk, true);
    s.str("T")
        .u8(0)
        .u8(cedarx_kernel::TEST_IN)
        .u8(cedarx_kernel::TEST_NONE);
    s.bytes(&blk.0);
    s.str("F")
        .u8(1)
        .u8(cedarx_kernel::TEST_EQ)
        .u8(cedarx_kernel::TEST_NONE);
    s.bytes(&blk.0);
    s.u32(3);
    s.str("L0").u32(0).str("Group").str("top");
    s.str("L1").u32(0).str("Group").str("other");
    s.str("L2").u32(1).str("User").str("bob");
    if kind == cedarx_kernel::KIND_DECISION {
        // the forbids program: no static forbid
        deny(&mut s);
    }
    let z = [0; cedarx_kernel::cepa::HASH_LEN];
    let mut w = W::with_metadata(&z, &z, "", &[(cedarx_kernel::SECTION_LINKS, &s.0)]);
    w.u32(4)
        .str("s0")
        .u8(0)
        .str("L0")
        .u8(0)
        .str("L1")
        .u8(0)
        .str("L2")
        .u8(1);
    w.u8(kind);
    if kind == cedarx_kernel::KIND_FULL {
        one_slot(&mut w, false);
    } else {
        deny(&mut w);
    }
    w.0
}

#[test]
fn links_hand_built() {
    let store = store();
    let mut vm = Vm::new();
    let full = links_artifact(cedarx_kernel::KIND_FULL);
    let dec = links_artifact(cedarx_kernel::KIND_DECISION);
    for optims in [false, true] {
        let (set, dset) = if optims {
            (
                UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
                    &full,
                    &cedarx::LoadOptions { optimize: true },
                )
                .unwrap(),
                UncheckedPolicySet::<kind::DecisionProgram>::from_bytes_with(
                    &dec,
                    &cedarx::LoadOptions { optimize: true },
                )
                .unwrap(),
            )
        } else {
            (
                UncheckedPolicySet::<kind::FullProgram>::from_bytes(&full).unwrap(),
                UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dec).unwrap(),
            )
        };
        // the links section is not in the metadata's sections
        assert!(set.metadata().sections.is_empty());
        let ids: Vec<&str> = set.policies().iter().map(|p| p.id.as_str()).collect();
        assert_eq!(ids, ["s0", "L0", "L1", "L2"]);
        let ts: Vec<(&str, Effect)> = set
            .templates()
            .iter()
            .map(|t| (t.id.as_str(), t.effect))
            .collect();
        assert_eq!(ts, [("T", Effect::Permit), ("F", Effect::Forbid)]);
        let ls = set.links();
        assert_eq!(ls.len(), 3);
        assert_eq!((ls[0].policy, ls[0].template), (1, 0));
        assert_eq!(ls[0].principal, Some(uid("Group", "top")));
        assert_eq!(ls[0].resource, None);
        assert_eq!((ls[2].policy, ls[2].template), (3, 1));
        assert_eq!(ls[2].principal, Some(uid("User", "bob")));
        // alice is in `Group::"top"` through `Group::"g"`: `L0` holds
        let alice = LoadedRequest::new(&request("alice")).unwrap();
        let r = set.is_authorized(&mut vm, &store, &alice).unwrap();
        assert_eq!(
            (r.decision, r.determining.clone()),
            (Decision::Allow, vec![1])
        );
        assert!(r.erroring.is_empty());
        assert_eq!(
            dset.decide(&mut vm, &store, &alice).unwrap(),
            Decision::Allow
        );
        // bob is not an entity: only `L2` holds
        let bob = LoadedRequest::new(&request("bob")).unwrap();
        let r = set.is_authorized(&mut vm, &store, &bob).unwrap();
        assert_eq!(
            (r.decision, r.determining.clone()),
            (Decision::Deny, vec![3])
        );
        assert_eq!(dset.decide(&mut vm, &store, &bob).unwrap(), Decision::Deny);
        // carol: no link holds
        let carol = LoadedRequest::new(&request("carol")).unwrap();
        let r = set.is_authorized(&mut vm, &store, &carol).unwrap();
        assert_eq!(
            (r.decision, r.determining.clone()),
            (Decision::Deny, vec![])
        );
        assert_eq!(
            dset.decide(&mut vm, &store, &carol).unwrap(),
            Decision::Deny
        );
        let ev = |vm: &mut Vm, q: &LoadedRequest| -> Vec<PolicyResult> {
            (0..4)
                .map(|p| set.evaluate(vm, &store, q, p).unwrap())
                .collect()
        };
        let (t, f) = (PolicyResult::Bool(true), PolicyResult::Bool(false));
        assert_eq!(ev(&mut vm, &alice), [f, t, f, f]);
        assert_eq!(ev(&mut vm, &bob), [f, f, f, t]);
    }
    // the main program of a compiled policy set of kind full with links has one slot per static
    // policy: a program of four slots is rejected
    let mut b = full.clone();
    let at = b.len() - 20;
    assert_eq!(b[at..at + 4], 1u32.to_le_bytes());
    b[at] = 4;
    assert!(UncheckedPolicySet::<kind::FullProgram>::from_bytes(&b).is_err());
    // a link whose entry in the policy table has another effect
    let mut b = full.clone();
    let at = b.len() - 22;
    assert_eq!(b[at], 1);
    b[at] = 0;
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(&b).unwrap_err();
    assert!(e.message().contains("links section"), "{e}");
}

#[test]
fn display_of_answers_and_load_errors() {
    use cedarx::{Decision, Effect, LoadError};
    assert_eq!(Decision::Allow.to_string(), "Allow");
    assert_eq!(Decision::Deny.to_string(), "Deny");
    assert_eq!(Effect::Permit.to_string(), "permit");
    assert_eq!(Effect::Forbid.to_string(), "forbid");
    let e = UncheckedPolicySet::<kind::FullProgram>::from_bytes(b"CEPX").unwrap_err();
    assert!(matches!(e, LoadError::Decode { .. }));
    assert!(e.offset().is_some());
    assert_eq!(
        e.to_string(),
        format!(
            "byte {} of the compiled policy set: {}",
            e.offset().unwrap(),
            e.message()
        )
    );
    let m = LoadError::Mismatch("different schemas".to_string());
    assert_eq!(m.offset(), None);
    assert_eq!(m.to_string(), "different schemas");
}
