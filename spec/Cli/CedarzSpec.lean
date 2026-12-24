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
  cedarz-spec — run the symbolic VM (CedarzSpec) on a `cedarc` compiled policy set, and
  test it against the Lean VM (CedarxSpec).

      cedarz-spec <policy.cepa> <request.pb>... [--trials K] [--seed S] [--p P]

  The files are those of `cedarx-spec` (`Cli/CedarxSpec.lean`). For each
  request, trial 0 runs the symbolic VM on the concrete input, and each other
  trial on a partial input made from it by replacing parts with unknowns, each
  with probability `P` percent (default 30): a request variable by a hole (a
  UID by a UID of known type, the context by an open record), an attribute or
  tag value by a hole, the existence of an entity by an unknown, and a table of
  an entity, or the store, by an open one with some of its entries left out.
  The concrete input is consistent with the partial one, and `σ` gives the
  value of each hole.

  On each run of the program of the compiled policy set (full or decision), it checks the
  invariant of docs/symbolic-vm-design.md §10 on the concrete input: exactly
  one leaf's guard evaluates to `true`, and that leaf's result slots evaluate
  to those of the Lean VM (`runProg`). It prints the number of leaves and, for
  a decision program, how often the decision is known from the partial input
  (every leaf gives the same decision).
-/
import Cli.Decode
import CedarProto
import CedarzSpec

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed
open Cedarz

/-! ### Making a partial input -/

structure Gen where
  g : StdGen
  p : Nat
  sigma : Array Value

abbrev G := StateM Gen

/-- `true` with probability `p` percent. -/
def coin (p : Nat) : G Bool := do
  let s ← get
  let (r, g) := randNat s.g 0 99
  set { s with g }
  pure (r < p)

def chance : G Bool := do coin (← get).p

def freshHole (v : Value) : G Nat := do
  let s ← get
  set { s with sigma := s.sigma.push v }
  pure s.sigma.size

/-- A UID: a hole, a UID of known type, or the literal. -/
def punchUid (u : EntityUID) : G Term := do
  if ← chance then
    let n ← freshHole (.prim (.entityUID u))
    if ← coin 50 then pure (.uidh n u.ty) else pure (.hole n)
  else pure (.lit (.prim (.entityUID u)))

/-- A value (erased): a hole, or for a record, a record of punched fields, or
    an open record with some fields left out. -/
def punchVal (v : Value) : G Term := do
  if ← chance then
    let n ← freshHole v
    pure (.hole n)
  else
    match v with
    | .record m =>
      let isOpen ← chance
      let mut fs := #[]
      let mut changed := isOpen
      for (k, x) in m.toList do
        if isOpen && (← coin 50) then continue
        if ← chance then
          let n ← freshHole x
          fs := fs.push (k, Term.hole n)
          changed := true
        else fs := fs.push (k, Term.lit x)
      if !changed then pure (.lit v)
      else if isOpen then
        let n ← freshHole v
        pure (.orec n fs.toList)
      else pure (.record fs.toList)
    | _ => pure (.lit v)

/-- The entries of a table, punched, and whether the table is open. -/
def punchTable (kvs : List (String × Value)) : G (List (String × Term) × Bool) := do
  let isOpen ← chance
  let mut out := #[]
  for (k, v) in kvs do
    if isOpen && (← coin 50) then continue
    out := out.push (k, ← punchVal (InstrSem.erase v))
  pure (out.toList, isOpen)

def punchStore (es : Entities) : G PStore := do
  let isOpen ← chance
  let mut ents := #[]
  for (uid, d) in es.toList do
    if isOpen && (← coin 20) then continue
    let ex := if ← chance then none else some true
    let (attrs, attrsOpen) ← punchTable d.attrs.toList
    let (tags, tagsOpen) ← punchTable d.tags.toList
    let ancOpen ← chance
    let mut anc := #[]
    for a in d.ancestors.toList do
      if ancOpen && (← coin 50) then continue
      anc := anc.push a
    ents := ents.push (uid, ({ exists? := ex, attrs, attrsOpen, tags, tagsOpen,
                               ancestors := anc.toList, ancOpen } : PEntity))
  pure { ents := Map.make ents.toList, isOpen }

def punchRequest (req : Request) : G PRequest := do
  pure { principal := ← punchUid req.principal, action := ← punchUid req.action,
         resource := ← punchUid req.resource,
         context := ← punchVal (InstrSem.erase (.record req.context)) }

/-! ### Checking a run -/

def slotOf (σ : Nat → Value) (es : Entities) (t : Term) : Option UInt8 :=
  match t.eval σ es with
  | .prim (.int i) => some i.toInt.toNat.toUInt8
  | _ => none

/-- The decision of a leaf of the decision program, if it is a literal. -/
def leafDecision? (l : Leaf) : Option Bool :=
  match l.out with
  | .done res =>
    match (res[0]? : Option Term) with
    | some (.lit (.prim (.int i))) => some (i == 1)
    | _ => none
  | _ => none

structure Tally where
  runs : Nat := 0
  fails : Nat := 0
  leaves : Nat := 0
  maxLeaves : Nat := 0
  decided : Nat := 0
  outOfFuel : Nat := 0
  steps : Nat := 0
  merges : Nat := 0

/-- Check one run against the concrete slots; returns an error message. -/
def check (r : SResult) (σ : Nat → Value) (es : Entities) (expect : Array UInt8) :
    Option String :=
  match r.leaves with
  | none => some "out of fuel"
  | some ls =>
    let live := ls.filter fun l => valBool (l.guard.eval σ es)
    match live with
    | [l] =>
      match l.out with
      | .done res =>
        let got := res.toList.map (slotOf σ es)
        if got == expect.toList.map some then none
        else some s!"slots {got} expected {expect.toList}"
      | .err e => some s!"leaf raised {repr e}"
      | .ok _ => some "leaf returned a value"
    | _ => some s!"{live.length} leaves hold on the concrete input, of {ls.length}"

def record (t : Tally) (r : SResult) (failed : Bool) (decided : Bool) : Tally :=
  let n := (r.leaves.map List.length).getD 0
  { t with runs := t.runs + 1, fails := t.fails + (if failed then 1 else 0),
           leaves := t.leaves + n, maxLeaves := max t.maxLeaves n,
           decided := t.decided + (if decided then 1 else 0),
           outOfFuel := t.outOfFuel + (if r.leaves.isNone then 1 else 0),
           steps := t.steps + r.stats.steps, merges := t.merges + r.stats.merges }

def pad (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def runRequest (cps : PCompiledPolicySet) (path : System.FilePath) (trials p : Nat)
    (g : StdGen) (t : Tally) : IO (StdGen × Tally) := do
  let bytes ← IO.FS.readBinFile path
  let ar ← match (Proto.Message.interpret? bytes : Except String AuthorizationRequest) with
    | .ok ar => pure ar
    | .error e => throw (IO.userError s!"{path}: {e}")
  let some store := Store.ofEntities ar.entities
    | throw (IO.userError s!"{path}: the entities do not fit in the packed store")
  let some exp := (runProg cps.prog ar.request store).toOption
    | throw (IO.userError s!"{path}: the Lean VM fails on the program")
  let mut g := g
  let mut t := t
  for k in [0:trials + 1] do
    let ((preq, pstore), s) :=
      (do pure (← punchRequest ar.request, ← punchStore ar.entities) : G _).run
        { g, p := if k == 0 then 0 else p, sigma := #[] }
    g := s.g
    let σ := fun n => s.sigma[n]?.getD default
    let r := runSym cps.prog.prog cps.prog.arena cps.prog.nres pstore preq
    let e := check r σ ar.entities exp
    let decided := cps.kind == .decision &&
      let ds := ((r.leaves.getD []).map leafDecision?).eraseDups
      ds.length == 1 && ds.head! != none
    t := record t r e.isSome decided
    if let some m := e then IO.println s!"MISMATCH {path} trial {k}: {m}"
    if k == 0 && cps.kind == .decision && (r.leaves.map List.length) != some 1 then
      IO.println s!"NOTE {path}: concrete input gives {(r.leaves.map List.length)} leaves"
  pure (g, t)

def summary (name : String) (t : Tally) : String :=
  let avg := if t.runs == 0 then 0 else t.leaves * 10 / t.runs
  s!"{pad name 9} runs {t.runs}  mismatches {t.fails}  out of fuel {t.outOfFuel}  leaves avg {avg / 10}.{avg % 10} max {t.maxLeaves}  decided {t.decided}  steps {t.steps}  merges {t.merges}"

def main (args : List String) : IO UInt32 := do
  let rec opts : List String → Nat × Nat × Nat × List String
    | "--trials" :: n :: rest => let (_, s, p, fs) := opts rest; (n.toNat?.getD 20, s, p, fs)
    | "--seed" :: n :: rest => let (t, _, p, fs) := opts rest; (t, n.toNat?.getD 0, p, fs)
    | "--p" :: n :: rest => let (t, s, _, fs) := opts rest; (t, s, n.toNat?.getD 30, fs)
    | f :: rest => let (t, s, p, fs) := opts rest; (t, s, p, f :: fs)
    | [] => (20, 0, 30, [])
  let (trials, seed, p, files) := opts args
  match files with
  | cepa :: reqs@(_ :: _) =>
    let bytes ← IO.FS.readBinFile cepa
    let (_, cps) ← match Cli.Decode.decodeArtifact bytes with
      | .ok c => pure c
      | .error e => IO.eprintln s!"cedarz-spec: {cepa}: {e}"; return 1
    let mut g := mkStdGen seed
    let mut t : Tally := {}
    for r in reqs do
      (g, t) ← runRequest cps r trials p g t
    IO.println s!"{cepa}: {reqs.length} requests, {trials} partial inputs each, p = {p}%"
    IO.println (summary (match cps.kind with | .full => "full" | .decision => "decision") t)
    return (if t.fails == 0 then 0 else 2)
  | _ =>
    IO.eprintln "usage: cedarz-spec <policy.cepa> <request.pb>... [--trials K] [--seed S] [--p P]"
    return 1
