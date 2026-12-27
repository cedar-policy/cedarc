/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

/-
  Cli.Decode — read back the compiled policy set that `cedarc` writes
  (`CedarxSpec/Exec/Wire.lean`).

  The inverse of `Wire.encodePolicySet`: the result is the metadata and the
  compiled policy set (`PCompiledPolicySet`) `cedarc` encoded: one program,
  full or decision, for the static policies, and, from the links section, the
  templates, the links and the forbids program. The links section is not
  returned in the metadata's sections.
  It rejects a program with no instruction, and the programs and links beyond
  the limits of every runtime (`CedarxSpec/Exec/Limits.lean`), as the Rust
  loader does.
  Otherwise it decodes bytes and does no verification: a program that does not typecheck or jumps
  backwards decodes fine, and the Lean VM then runs it under its fuel bound. The
  Rust loader (`cedarx/kernel/src/decode.rs`) also verifies programs; that
  check is not repeated here.

  Nothing here is proved; it exists so that the Lean VM can run the same `.cepa`
  file as the Rust runtime.
-/
import CedarxSpec.Exec

namespace Cli.Decode

open Cedar.Spec
open Cedarx.Packed

/-- A reader over `ByteArray`: the state is the byte offset. -/
abbrev D := StateT Nat (Except String)

def u8 (b : ByteArray) : D UInt8 := do
  let p ← get
  if h : p < b.size then
    set (p + 1)
    pure b[p]
  else throw s!"truncated at byte {p}"

def u32 (b : ByteArray) : D Nat := do
  let mut v := 0
  for k in [0:4] do
    v := v + (← u8 b).toNat * 256 ^ k
  pure v

def i64 (b : ByteArray) : D Int64 := do
  let mut v : UInt64 := 0
  for k in [0:8] do
    v := v ||| ((← u8 b).toUInt64 <<< (8 * k).toUInt64)
  pure v.toInt64

def bytes (b : ByteArray) (n : Nat) : D ByteArray := do
  let p ← get
  if p + n ≤ b.size then
    set (p + n)
    pure (b.extract p (p + n))
  else throw s!"truncated at byte {p}: {n} bytes expected"

def str (b : ByteArray) : D String := do
  let n ← u32 b
  let p ← get
  match String.fromUTF8? (← bytes b n) with
  | some s => pure s
  | none => throw s!"string at byte {p} is not UTF-8"

def strs (b : ByteArray) : D (List String) := do
  let n ← u32 b
  let mut out := #[]
  for _ in [0:n] do out := out.push (← str b)
  pure out.toList

def optStrs (b : ByteArray) : D (List (Option String)) := do
  let n ← u32 b
  let mut out := #[]
  for _ in [0:n] do
    match ← u8 b with
    | 0 => out := out.push none
    | 1 => out := out.push (some (← str b))
    | t => throw s!"mkrec_ key flag {t}"
  pure out.toList

def var (b : ByteArray) : D Var := do
  match ← u8 b with
  | 0 => pure .principal
  | 1 => pure .action
  | 2 => pure .resource
  | 3 => pure .context
  | v => throw s!"variable code {v}"

def error (b : ByteArray) : D Error := do
  match ← u8 b with
  | 0 => pure .entityDoesNotExist
  | 1 => pure .attrDoesNotExist
  | 2 => pure .tagDoesNotExist
  | 3 => pure .typeError
  | 4 => pure .arithBoundsError
  | 5 => pure .extensionError
  | e => throw s!"error code {e}"

def pattern (b : ByteArray) : D Pattern := do
  let n ← u32 b
  let mut out := #[]
  for _ in [0:n] do
    match ← u8 b with
    | 0 => out := out.push PatElem.star
    | 1 =>
      let c ← u32 b
      if c.isValidChar then out := out.push (PatElem.justChar (Char.ofNat c))
      else throw s!"pattern character {c} is not a Unicode scalar value"
    | t => throw s!"pattern element {t}"
  pure out.toList

/-- One instruction: the opcode table of `Wire.encodeInstr`. -/
def instr (b : ByteArray) : D PInstr := do
  let p ← get
  match ← u8 b with
  | 0  => do
    match ← u8 b with
    | 0 => pure (.pshbol false)
    | 1 => pure (.pshbol true)
    | v => throw s!"pshbol {v} at byte {p}"
  | 1  => pure (.pshint (← i64 b))
  | 2  => do let t ← u8 b; pure (.pshref t (← u32 b).toUInt32)
  | 3  => pure (.ldvar_ (← var b))
  | 4  => pure (.jmpalw (← u32 b))
  | 5  => pure (.jmpfal (← u32 b))
  | 6  => pure (.jmptru (← u32 b))
  | 7  => pure .retval
  | 8  => pure .notbol
  | 9  => pure .negint
  | 10 => pure .isempt
  | 11 => pure (.istype (← str b))
  | 12 => pure (.strlik (← pattern b))
  | 13 => pure .eqcell
  | 14 => pure .lssint
  | 15 => pure .leqint
  | 16 => pure .addint
  | 17 => pure .subint
  | 18 => pure .mulint
  | 19 => pure .inuids
  | 20 => pure .setcon
  | 21 => pure .setall
  | 22 => pure .setany
  | 23 => pure .hastag
  | 24 => pure .gettag
  | 25 => do let a ← str b; pure (.getatr a (← u32 b))
  | 26 => pure (.hasatr (← str b))
  | 27 => do
    match ← strs b with
    | a :: as => pure (.hasatc a as)
    | [] => throw s!"hasatc at byte {p} with no attribute"
  | 28 => pure (.mkset_ (← u32 b))
  | 29 => pure (.mkrec_ (← optStrs b))
  | 30 => pure .dtoffs
  | 31 => pure .dtsinc
  | 32 => pure .declss
  | 33 => pure .decleq
  | 34 => pure .decgtr
  | 35 => pure .decgeq
  | 36 => pure .dusecs
  | 37 => pure .dumins
  | 38 => pure .duhour
  | 39 => pure .dudays
  | 40 => pure .dttime
  | 41 => pure .dtdate
  | 42 => pure .ipisv4
  | 43 => pure .ipisv6
  | 44 => pure .iploop
  | 45 => pure .ipmcst
  | 46 => pure (.iprnge (← u32 b))
  | 47 => pure (.errhlt (← error b))
  | 48 => pure (.setres (← u32 b))
  | 49 => pure (.seterr (← u32 b))
  | 50 => pure (.trybeg (← u32 b))
  | 51 => pure .tryend
  | 52 => pure (.pickst (← u32 b))
  | 53 => pure .haltpg
  | 54 => pure (.dupcel (← u32 b))
  | 55 => pure .nipcel
  | 56 => do
    let n ← u32 b
    let mut tbl : Array (Ref × Nat) := #[]
    for _ in [0:n] do
      let r ← u32 b
      tbl := tbl.push (r.toUInt32, ← u32 b)
    pure (.jmpact .action tbl.toList (← u32 b))
  | 61 => do
    let v ← var b
    if v == .action || v == .context then throw s!"jmpuid on variable {repr v} at byte {p}"
    let n ← u32 b
    let mut tbl : Array (Ref × Nat) := #[]
    for _ in [0:n] do
      let r ← u32 b
      tbl := tbl.push (r.toUInt32, ← u32 b)
    pure (.jmpact v tbl.toList (← u32 b))
  | 57 => do
    let t ← u8 b
    if t != TAG_DEC && t != TAG_DT && t != TAG_DUR then throw s!"pshnum of tag {t} at byte {p}"
    pure (.pshnum t (← i64 b))
  | 58 => pure .dumsec
  | op => throw s!"unknown opcode {op} at byte {p}"

/-- A program (`what` names it in errors): its number of result slots, its
    literal arena, then its instructions. Rejects a program with no
    instruction or beyond the limits (`withinLimits`). -/
def program (b : ByteArray) (what : String) : D PProg := do
  let nres ← u32 b
  let arena : Arena := { data := ← bytes b (← u32 b) }
  let n ← u32 b
  if n = 0 then throw s!"{what}: no instruction"
  let mut prog := #[]
  for _ in [0:n] do prog := prog.push (← instr b)
  if !withinLimits prog arena then
    throw s!"{what}: {prog.size} instructions and {litBytes prog arena} literal bytes, beyond the limits"
  pure { prog, arena, nres }

/-- The metadata after the version: the hash, the schema id, the payload, then the sections,
    whose ids start at 1 and increase. The links section (`Wire.sectionLinks`)
    is returned apart, and is not in the metadata's sections. A section of
    another id with the bit `Wire.sectionCritical` is rejected; the others are
    kept. -/
def metadata (b : ByteArray) : D (Wire.Metadata × Option ByteArray) := do
  let hash ← bytes b Wire.hashSize
  let schemaId ← bytes b Wire.hashSize
  let payload ← str b
  let n ← u32 b
  let mut sections := #[]
  let mut links := none
  let mut last := 0
  for _ in [0:n] do
    let p ← get
    let id ← u32 b
    let s ← bytes b (← u32 b)
    if id ≤ last then throw s!"section {id} at byte {p}: ids start at 1 and increase"
    last := id
    if id.toUInt32 == Wire.sectionLinks then
      links := some s
    else if id.toUInt32 &&& Wire.sectionCritical != 0 then
      throw s!"unknown critical section {id} at byte {p}"
    else
      sections := sections.push (id.toUInt32, s)
  pure ({ hash, schemaId, payload, sections := sections.toList }, links)

def effect (b : ByteArray) : D Effect := do
  match ← u8 b with
  | 0 => pure Effect.permit
  | 1 => pure Effect.forbid
  | e => throw s!"effect code {e}"

def slotTest (b : ByteArray) : D SlotTest := do
  match ← u8 b with
  | 0 => pure .none
  | 1 => pure .eq
  | 2 => pure .mem
  | t => throw s!"slot test code {t}"

def uid (b : ByteArray) : D EntityUID := do
  let p ← get
  let ty ← str b
  let some n := decName ty | throw s!"entity type {ty} at byte {p} is not an encoded name"
  pure { ty := n, eid := ← str b }

def testCount : SlotTest → Nat
  | .none => 0
  | _ => 1

/-- The links section of a set of kind `kind` whose header is `pols`: the
    templates, the links and the forbids program. Rejects a template with both
    tests `none`, a template block whose program does not end at its length, a
    program with `nres ≠ 1`, a template index out of range, a
    link whose uids are beyond `linkUidsMax`, a header whose last entries are not the links' ids and template effects, no
    template, and trailing bytes. Returns the set's fields and the number of
    static policies. -/
def linksSection (s : ByteArray) (kind : Kind) (pols : Array (PolicyID × Effect)) :
    Except String (ByteArray × List PTemplate × List PLink × Option PProg) := (do
  let digest ← bytes s Wire.hashSize
  let nt ← u32 s
  if nt = 0 then throw "links section with no template"
  let mut tpls := #[]
  for _ in [0:nt] do
    let id ← str s
    let eff ← effect s
    let ptest ← slotTest s
    let rtest ← slotTest s
    if ptest == SlotTest.none && rtest == SlotTest.none then throw s!"template {id} with no slot"
    let blen ← u32 s
    let p0 ← get
    let prog ← program s s!"template {id}"
    if (← get) != p0 + blen then
      throw s!"template {id}: a block of {blen} bytes that holds {(← get) - p0}"
    if prog.nres != 1 then throw s!"template {id}: {prog.nres} result slots, expected 1"
    tpls := tpls.push { id, effect := eff, ptest, rtest, prog : PTemplate }
  let nl ← u32 s
  if nl > pols.size then throw s!"{nl} links and {pols.size} policies in the header"
  let mut rows := #[]
  for k in [0:nl] do
    let id ← str s
    let i ← u32 s
    let some t := tpls[i]? | throw s!"link {id}: template index {i} of {nt}"
    let mut uids := #[]
    for _ in [0:testCount t.ptest + testCount t.rtest] do uids := uids.push (← uid s)
    if uidsBytes uids.toList > linkUidsMax then
      throw s!"link {id}: UIDs of {uidsBytes uids.toList} bytes, beyond the limit"
    if pols[pols.size - nl + k]? != some (id, t.effect) then
      throw s!"link {id}: header entry {pols.size - nl + k} is not the link's id and effect"
    rows := rows.push { id, tpl := i, uids := uids.toList : PLink }
  let forbids ← match kind with
    | .full => pure none
    | .decision => do
      let f ← program s "forbids program"
      if f.nres != 1 then throw s!"forbids program: {f.nres} result slots, expected 1"
      pure (some f)
  let p ← get
  if p != s.size then throw s!"{s.size - p} trailing bytes in the links section"
  pure (digest, tpls.toList, rows.toList, forbids)).run' 0

/-- The compiled policy set: the metadata, the policy table, then the kind and the
    program, and the links section if present. Rejects first a compiled policy set of more than
    `policySetMax` bytes, with the message of `Wire.checkPolicySetSize`. -/
def artifact (b : ByteArray) : D (Wire.Metadata × PCompiledPolicySet) := do
  if let .error e := Wire.checkPolicySetSize b then throw e
  let magic ← bytes b 4
  if magic != "CEPA".toUTF8 then throw "not a CEPA compiled policy set (bad magic)"
  let version ← u32 b
  if version < Wire.minVersion.toNat || version > Wire.version.toNat then
    throw s!"format version {version}, expected {Wire.minVersion} to {Wire.version}"
  let (md, lsec) ← metadata b
  let np ← u32 b
  let mut pols := #[]
  for _ in [0:np] do
    let id ← str b
    let eff ← effect b
    pols := pols.push (id, eff)
  let kind ← match ← u8 b with
    | 0 => pure Kind.full
    | 1 => pure Kind.decision
    | k => throw s!"program kind {k}"
  let prog ← program b "program"
  let lfields ← match lsec with
    | none => pure none
    | some s => some <$> StateT.lift (linksSection s kind pols)
  let ns := np - (lfields.map (·.2.2.1.length)).getD 0
  if prog.nres != (match kind with | .full => ns | .decision => 1) then
    throw s!"{prog.nres} result slots for a {repr kind} program of {ns} {if lfields.isSome then "static " else ""}policies"
  let p ← get
  if p != b.size then throw s!"{b.size - p} trailing bytes after the compiled policy set"
  match lfields with
  | none => pure (md, { kind, prog, policies := pols.toList })
  | some (linksDigest, templates, links, forbids) =>
    pure (md, { kind, prog, policies := pols.toList, templates, links, forbids, linksDigest })

def decodeArtifact (b : ByteArray) : Except String (Wire.Metadata × PCompiledPolicySet) :=
  (artifact b).run' 0

end Cli.Decode
