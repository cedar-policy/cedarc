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
  cedarx-spec — run the Lean VM (CedarxSpec) on a `cedarc` compiled policy set.

      cedarx-spec <policy.cepa> <request.pb>... [--iters N]

  The compiled policy set is the policy set compiled to a full or a decision program
  (`CedarxSpec/Exec/Wire.lean`), the same bytes the Rust runtime (cedarx)
  runs. `cedarx-spec` decodes it (`Cli/Decode.lean`) and
  checks that re-encoding gives the file back. Each request file is a protobuf `AuthorizationRequest` (request
  = 1, policies = 2, entities = 3; `cedar-lean-ffi/protobuf_schema/Messages.proto`),
  as `demo encode` writes them. For each one, `cedarx-spec`:
  1. builds the packed store from the entities (`Store.ofEntities`);
  2. runs the program: a full program (`isAuthorizedP`) returns the decision,
     the determining policies and the erroring policies, a decision program
     (`decideP`) the decision;
  3. runs the Cedar Lean spec, `Cedar.Spec.isAuthorized`, on the request,
     entities and source policies, and compares the whole response (full) or
     the decision (decision).

  The `ns` column is the mean time of the program over N runs (default
  10000). It erases the request variables into the arena on every use.

      cedarx-spec --summary <name> <budget-ms> <full.cepa> <decision.cepa> <request.pb>...

  takes the compiled policy sets of both kinds, checks the same agreement on every
  request for both, then prints one line,
  `summary <name> <requests> <full ns> <decision ns> <spec ns> <agree>
  <full p50> <full p99> <decision p50> <decision p99> <spec p50> <spec p99>`:
  the mean time per request of `isAuthorizedP` (the full program), `decideP`
  (the decision program) and `Cedar.Spec.isAuthorized`, each over passes
  through all the requests until `budget-ms` has elapsed (at least one pass),
  then the median and 99th percentile of the same calls timed one by one
  (`timeCalls`, the same budget, at least 100 calls).
  `cedarx/scripts/bench_table.py` runs it on the files the Rust bench writes.

      cedarx-spec --decode <file.cepa>...

  decodes each file and prints one line per file, in order: `ok` if it decodes
  and re-encodes to the same bytes, `reencodes` if it decodes to something
  that encodes to other bytes (a field with a second encoding), `error <msg>`
  if it does not decode. `cedarx/tests/format.rs` compares it with the Rust
  decoder on mutated compiled policy sets.

      cedarx-spec --limits <file.cepa>...

  prints, for each program of each file, `limits <file> <program>
  <instructions> <literal bytes>` (`litBytes`, `CedarxSpec/Exec/VM.lean`),
  `<program>` being `main`, `t<i>` for the block of template `i`, or
  `forbids`; or `error <file> <msg>` if the file does not decode.
  `cedarx/tests/format.rs` compares the sizes with the Rust decoder's.
-/
import Cli.Decode
import Cli.Sha256
import CedarProto

open Cedar.Spec
open Cedarx.Packed
open Cedar.Validation

def decStr : Decision → String | .allow => "allow" | .deny => "deny"

def pad (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def padL (s : String) (w : Nat) : String :=
  String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- The decision of `cps` on a request: through the whole response for a
    full program, directly for a decision program. -/
def decisionOf (cps : PCompiledPolicySet) (req : Request) (store : Store) :
    Except VmFailure Decision :=
  match cps.kind with
  | .full => (isAuthorizedP cps req store).map (·.decision)
  | .decision => decideP cps req store

@[noinline] def timeDecision (req : Request) (store : Store) (cps : PCompiledPolicySet)
    (iters : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  let mut allows := 0
  for _ in [0:iters] do
    match decisionOf cps req store with
    | .ok d => if d == .allow then allows := allows + 1
    | .error _ => pure ()
  let stop ← IO.monoNanosNow
  -- `allows` is printed by nobody but keeps the loop from being dropped.
  if allows > iters then IO.println "unreachable"
  pure ((stop - start) / iters)

/-- Whether the program of `cps` agrees with Cedar's spec on a request: the
    whole response for a full program, the decision for a decision program. -/
def agrees (cps : PCompiledPolicySet) (req : Request) (store : Store) (spec : Response) : Bool :=
  match cps.kind with
  | .full => isAuthorizedP cps req store == .ok spec
  | .decision => decideP cps req store == .ok spec.decision

/-- Run one request file; `true` if the VM and the spec agree. -/
def runOne (cps : PCompiledPolicySet) (path : System.FilePath) (iters : Nat) : IO Bool := do
  -- `demo encode` names the files `NN-<request>.pb`; show `<request>`.
  let stem := path.fileStem.getD path.toString
  let name := match stem.splitOn "-" with
    | n :: rest@(_ :: _) => if n.all Char.isDigit then "-".intercalate rest else stem
    | _ => stem
  let bytes ← IO.FS.readBinFile path
  let ar ← match (Proto.Message.interpret? bytes : Except String AuthorizationRequest) with
    | .ok ar => pure ar
    | .error e => throw (IO.userError s!"{path}: {e}")
  let some store := Store.ofEntities ar.entities
    | throw (IO.userError s!"{name}: the entities do not fit in the packed store")
  let (d, det) ← match cps.kind with
    | .full => match isAuthorizedP cps ar.request store with
      | .ok r => pure (r.decision, r.determiningPolicies.toList)
      | .error e => throw (IO.userError s!"{name}: {repr e}")
    | .decision => match decideP cps ar.request store with
      | .ok d => pure (d, [])
      | .error e => throw (IO.userError s!"{name}: {repr e}")
  let spec := isAuthorized ar.request ar.entities ar.policies
  let agree := agrees cps ar.request store spec
  let ns ← timeDecision ar.request store cps iters
  let detS := if det.isEmpty then "-" else ",".intercalate det
  IO.println s!"{pad name 30} {pad (decStr d) 7} {pad (decStr spec.decision) 7} {pad detS 34} {padL (toString ns) 9}{if agree then "" else "  MISMATCH"}"
  pure agree

/-- Mean ns per call of `f i`, `i` cycling through `0..n`, over whole passes
    until `budget` ns have elapsed. -/
@[noinline] def timePasses (n : Nat) (budget : Nat) (f : Nat → Bool) : IO Nat := do
  let start ← IO.monoNanosNow
  let mut calls := 0
  let mut hits := 0
  for _ in [0:1000000000] do
    for i in [0:n] do
      if f i then hits := hits + 1
    calls := calls + n
    if (← IO.monoNanosNow) - start ≥ budget then break
  let stop ← IO.monoNanosNow
  if hits > calls then IO.println "unreachable"
  pure ((stop - start) / max 1 calls)

/-- The median and the 99th percentile, ns, of single calls of `f i`, `i`
    cycling through `0..n`, for `budget` ns and at least 100 calls. `f i` is
    evaluated before the second clock read: the read is chosen by its value. -/
@[noinline] def timeCalls (n : Nat) (budget : Nat) (f : Nat → Bool) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut ts : Array Nat := #[]
  let mut i := 0
  for _ in [0:100000000] do
    let t0 ← IO.monoNanosNow
    let t1 ← if f (i % max 1 n) then IO.monoNanosNow else IO.monoNanosNow
    ts := ts.push (t1 - t0)
    i := i + 1
    if ts.size ≥ 100 && t1 - start ≥ budget then break
  let sorted := ts.qsort (· < ·)
  let pct (q : Nat) := sorted[min (sorted.size - 1) (sorted.size * q / 100)]!
  pure (pct 50, pct 99)

def readArtifact (path : String) (kind : Kind) : IO (Option PCompiledPolicySet) := do
  let bytes ← IO.FS.readBinFile path
  match Cli.Decode.decodeArtifact bytes with
  | .ok (_, c) =>
    if c.kind == kind then pure (some c)
    else IO.eprintln s!"cedarx-spec: {path}: a {repr c.kind} program, expected {repr kind}"; pure none
  | .error e => IO.eprintln s!"cedarx-spec: {path}: {e}"; pure none

def summary (name : String) (budgetMs : Nat) (fullCepa decCepa : String) (reqs : List String) :
    IO UInt32 := do
  let some cps ← readArtifact fullCepa .full | return 1
  let some dps ← readArtifact decCepa .decision | return 1
  let mut items : Array (Request × Store × Entities × Policies) := #[]
  let mut agree := true
  for r in reqs do
    let b ← IO.FS.readBinFile r
    let ar ← match (Proto.Message.interpret? b : Except String AuthorizationRequest) with
      | .ok ar => pure ar
      | .error e => IO.eprintln s!"cedarx-spec: {r}: {e}"; return 1
    let some store := Store.ofEntities ar.entities
      | IO.eprintln s!"cedarx-spec: {r}: the entities do not fit in the packed store"; return 1
    let spec := isAuthorized ar.request ar.entities ar.policies
    agree := agree && agrees cps ar.request store spec && agrees dps ar.request store spec
    items := items.push (ar.request, store, ar.entities, ar.policies)
  let n := items.size
  let budget := budgetMs * 1000000
  let full ← timePasses n budget fun i =>
    let (q, st, _, _) := items[i]!
    match isAuthorizedP cps q st with | .ok r => r.decision == .allow | .error _ => false
  let dec ← timePasses n budget fun i =>
    let (q, st, _, _) := items[i]!
    decideP dps q st == .ok .allow
  let spec ← timePasses n budget fun i =>
    let (q, _, es, ps) := items[i]!
    (isAuthorized q es ps).decision == .allow
  let fullP ← timeCalls n budget fun i =>
    let (q, st, _, _) := items[i]!
    match isAuthorizedP cps q st with | .ok r => r.decision == .allow | .error _ => false
  let decP ← timeCalls n budget fun i =>
    let (q, st, _, _) := items[i]!
    decideP dps q st == .ok .allow
  let specP ← timeCalls n budget fun i =>
    let (q, _, es, ps) := items[i]!
    (isAuthorized q es ps).decision == .allow
  IO.println s!"summary {name} {n} {full} {dec} {spec} {agree} {fullP.1} {fullP.2} {decP.1} {decP.2} {specP.1} {specP.2}"
  return (if agree then 0 else 2)

def main (args : List String) : IO UInt32 := do
  if let "--summary" :: name :: budget :: full :: dec :: reqs@(_ :: _) := args then
    return ← summary name (budget.toNat?.getD 200) full dec reqs
  if let "--limits" :: files := args then
    for f in files do
      match Cli.Decode.decodeArtifact (← IO.FS.readBinFile f) with
      | .error e => IO.println s!"error {f} {e}"
      | .ok (_, cps) =>
        let line (name : String) (p : PProg) :=
          IO.println s!"limits {f} {name} {p.prog.size} {litBytes p.prog p.arena}"
        line "main" cps.prog
        for (t, i) in cps.templates.zipIdx do line s!"t{i}" t.prog
        if let some p := cps.forbids then line "forbids" p
    return 0
  if let "--decode" :: files := args then
    for f in files do
      let bytes ← IO.FS.readBinFile f
      match Cli.Decode.decodeArtifact bytes with
      -- An error can quote decoded bytes; one line per file needs its newlines escaped.
      | .error e => IO.println s!"error {e.replace "\n" "\\n"}"
      | .ok (md, cps) =>
        match Wire.encodePolicySet md cps with
        | .ok b' => IO.println (if b' == bytes then "ok" else "reencodes")
        | .error e => IO.println s!"error re-encoding: {e.replace "\n" "\\n"}"
    return 0
  let (iters, files) := match args.reverse with
    | n :: "--iters" :: rest => ((n.toNat?.getD 10000), rest.reverse)
    | _ => (10000, args)
  match files with
  | cepa :: reqs@(_ :: _) =>
    let bytes ← IO.FS.readBinFile cepa
    let (md, cps) ← match Cli.Decode.decodeArtifact bytes with
      | .ok c => pure c
      | .error e => IO.eprintln s!"cedarx-spec: {cepa}: {e}"; return 1
    match Wire.encodePolicySet md cps with
    | .ok b' =>
      if b' != bytes then
        IO.eprintln "cedarx-spec: decoded compiled policy set does not re-encode to the input"; return 1
    | .error e => IO.eprintln s!"cedarx-spec: re-encoding: {e}"; return 1
    let kindS := match cps.kind with | .full => "full" | .decision => "decision"
    IO.println s!"Lean VM on {cepa}: {cps.policies.length} policies; {kindS} program of {cps.prog.prog.size} instructions; the decoded compiled policy set re-encodes to the same {bytes.size} bytes; {iters} iterations per timing"
    IO.println s!"input hash {Cli.Sha256.hex md.hash}; payload of {md.payload.utf8ByteSize} bytes"
    IO.println s!"{pad "request" 30} {pad "lean" 7} {pad "spec" 7} {pad "determining policies" 34} {padL "lean ns" 9}"
    let mut ok := true
    for r in reqs do
      try
        ok := (← runOne cps r iters) && ok
      catch e =>
        IO.eprintln s!"cedarx-spec: {e}"
        ok := false
    IO.println s!"lean: {match cps.kind with | .full => "isAuthorizedP" | .decision => "decideP"} on the program of the compiled policy set; spec: Cedar.Spec.isAuthorized on the source policies"
    return (if ok then 0 else 2)
  | _ =>
    IO.eprintln "usage: cedarx-spec <policy.cepa> <request.pb>... [--iters N] | cedarx-spec --summary <name> <budget-ms> <full.cepa> <decision.cepa> <request.pb>..."
    return 1
