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
  Cedarc — execution-time benchmark for the PACKED VM.

  Built as a native Lean executable (`lake exe bench`): measures compiled code,
  not the `#eval` interpreter. Each policy set fixture is compiled once for its
  schema (`compilePolicySet`), and its packed entity store built once, up front.
  The timed loop runs `isAuthorizedP`: the whole set is one program, and the
  response has the decision, the determining policies and the erroring
  policies. Each iteration folds its result into a printed counter so the loop
  is not optimized away.
  For comparison, the same loop runs the Cedar spec's `isAuthorized` on the
  same inputs (`timeSpec`), and the bench prints whether the two responses are
  equal.
-/

import CedarcSpec.Exec.Authorizer
import CedarxSpec.Exec.Authorizer
import Cedar.Spec

open Cedarx

namespace Bench

open Cedar.Spec
open Cedar.Data
open Cedarx.Packed Cedarc

/-! Construction helpers. -/

def ety (s : String) : EntityType := { id := s, path := [] }
def uid (ty eid : String) : EntityUID := { ty := ety ty, eid := eid }
def eInt (i : Int64) : Expr := .lit (.int i)
def entity (ty eid : String) (ancestors : List EntityUID)
    (attrs : List (Attr × Value)) : EntityUID × EntityData :=
  (uid ty eid, { attrs := Map.make attrs, ancestors := Set.make ancestors, tags := Map.make [] })

/-- A fixture: name, compiled policy set, request, packed store. -/
structure Fixture where
  name  : String
  cps   : PCompiledPolicySet
  dec   : PProg              -- `compileDecision`: the decision only
  req   : Request
  store : Store
  ps    : List Policy    -- for the Cedar spec's `isAuthorized`
  es    : Entities
deriving Inhabited

open Cedar.Validation in
def stdEntry (ancestors : List String) (attrs : List (Attr × QualifiedType)) : EntitySchemaEntry :=
  .standard { ancestors := Set.make (ancestors.map ety), attrs := Map.make attrs, tags := none }

open Cedar.Validation in
/-- Request environment for `User` performing `act` on `Doc`, with `ets` the
    entity types (by name) and `ctx` the context type. Declares only `act`. -/
def mkEnv (ets : List (String × EntitySchemaEntry)) (act : EntityUID)
    (ctx : List (Attr × QualifiedType) := []) : TypeEnv :=
  let ctxTy : RecordType := Map.make ctx
  { ets := Map.make (ets.map fun (n, entry) => (ety n, entry)),
    acts := Map.make [(act, { appliesToPrincipal := Set.singleton (ety "User"),
                              appliesToResource := Set.singleton (ety "Doc"),
                              ancestors := Set.empty, context := ctxTy })],
    reqty := { principal := ety "User", action := act, resource := ety "Doc", context := ctxTy } }

/-- Panic if a fixture fails to compile for the schema of `env` (its entity and
    action tables) or its store fails to build. -/
def mkFixture (name : String) (env : Cedar.Validation.TypeEnv) (ps : List Policy) (req : Request)
    (es : Entities) : Fixture :=
  let schema : Cedar.Validation.Schema := { ets := env.ets, acts := env.acts }
  match compilePolicySet ps schema .full, compileDecision ps schema, Store.ofEntities es with
  | .ok cps, .ok dec, some store =>
    { name := name, cps := cps, dec := dec, req := req, store := store, ps := ps, es := es }
  | .error e, _, _ | _, .error e, _ => panic! s!"fixture {name} failed to compile: {e}"
  | _, _, none => panic! s!"fixture {name} store failed to build (unsupported value?)"

/-! ### Fixtures. -/

def alice := uid "User" "alice"
def admins := uid "Group" "admins"
def readAct := uid "Action" "read"
def doc := uid "Doc" "d"

def scopeFixture : Fixture :=
  mkFixture "scope_eq" (mkEnv [("User", stdEntry [] []), ("Doc", stdEntry [] [])] readAct)
    [{ id := "p", effect := .permit,
       principalScope := .principalScope (.eq alice),
       actionScope := .actionScope (.eq readAct),
       resourceScope := .resourceScope .any, condition := [] }]
    { principal := alice, action := readAct, resource := doc, context := Map.make [] }
    (Map.make [])

def hierFixture : Fixture :=
  let chain : List (EntityUID × EntityData) :=
    [ entity "User" "alice" [uid "Group" "g1", uid "Group" "g2", uid "Group" "g3",
                             uid "Group" "g4", admins] [],
      entity "Group" "g1" [] [], entity "Group" "g2" [] [],
      entity "Group" "g3" [] [], entity "Group" "g4" [] [],
      entity "Group" "admins" [] [] ]
  mkFixture "hierarchy_in"
    (mkEnv [("User", stdEntry ["Group"] []), ("Group", stdEntry [] []), ("Doc", stdEntry [] [])] readAct)
    [{ id := "p", effect := .permit,
       principalScope := .principalScope (.mem admins),
       actionScope := .actionScope (.eq readAct),
       resourceScope := .resourceScope .any, condition := [] }]
    { principal := alice, action := readAct, resource := doc, context := Map.make [] }
    (Map.make chain)

def abacFixture : Fixture :=
  let cond : Expr :=
    .and
      (.unaryApp .not (.binaryApp .less (.getAttr (.var .principal) "age") (eInt 18)))
      (.binaryApp .less (.getAttr (.var .context) "count") (eInt 100))
  mkFixture "abac_when"
    (mkEnv [("User", stdEntry [] [("age", .required .int)]), ("Doc", stdEntry [] [])] readAct
      [("count", .required .int)])
    [{ id := "p", effect := .permit,
       principalScope := .principalScope .any,
       actionScope := .actionScope .any,
       resourceScope := .resourceScope .any,
       condition := [{ kind := .when, body := cond }] }]
    { principal := alice, action := readAct, resource := doc,
      context := Map.make [("count", .prim (.int 5))] }
    (Map.make [entity "User" "alice" [] [("age", .prim (.int 30))]])

def aclFixture : Fixture :=
  let permits := (List.range 20).map (fun i =>
    { id := s!"p{i}", effect := .permit,
      principalScope := .principalScope (.eq (uid "User" s!"u{i}")),
      actionScope := .actionScope .any,
      resourceScope := .resourceScope .any, condition := [] : Policy })
  mkFixture "acl_scan" (mkEnv [("User", stdEntry [] []), ("Doc", stdEntry [] [])] readAct)
    permits
    { principal := uid "User" "u19", action := readAct, resource := doc, context := Map.make [] }
    (Map.make [])

/-! ### Large fixtures

The same policies, entities and request as `benches/gen_large.py`
writes for the Rust benchmark (`large_context`, `large_hierarchy`); keep the two in
sync. -/

def var (v : Var) : Expr := .var v
def eStr (s : String) : Expr := .lit (.string s)
def eUid (ty eid : String) : Expr := .lit (.entityUID (uid ty eid))

/-- `large_context`: `pCtx` policies of `cCtx` conjuncts over a context of `fCtx`
    longs, `fCtx` strings and a set of strings; only the last policy is satisfied,
    by its last conjunct. -/
def pCtx : Nat := 100
def cCtx : Nat := 40
def fCtx : Nat := 20

def ctxConjunct (i j : Nat) : Expr :=
  let k := j % fCtx
  let n := Expr.getAttr (var .context) s!"n{k}"
  match j % 4 with
  | 0 => .binaryApp .less (.binaryApp .add n (eInt (Int64.ofNat i))) (eInt 1000000)
  | 1 => .binaryApp .eq (.getAttr (var .context) s!"s{k}") (eStr s!"v{k}")
  | 2 => .binaryApp .contains (.getAttr (var .context) "tags") (eStr s!"t{j % 10}")
  | _ => .binaryApp .lessEq (eInt 0) (.binaryApp .mul n (eInt 2))

/-- `a && b && c`, associated to the left as Cedar parses it. -/
def andAll : List Expr → Expr
  | [] => .lit (.bool true)
  | e :: es => es.foldl .and e

open Cedar.Validation in
def largeCtxFixture : Fixture :=
  let pol (i : Nat) : Policy :=
    let last : Expr := .binaryApp .eq (.getAttr (var .context) "n0") (eInt (Int64.ofNat i))
    let body := andAll ((List.range (cCtx - 1)).map (ctxConjunct i) ++ [last])
    { id := s!"p{i}", effect := .permit,
      principalScope := .principalScope .any,
      actionScope := .actionScope (.eq readAct),
      resourceScope := .resourceScope .any,
      condition := [{ kind := .when, body := body }] }
  let ctxTy : List (Attr × QualifiedType) :=
    (List.range fCtx).map (fun k => (s!"n{k}", .required .int)) ++
    (List.range fCtx).map (fun k => (s!"s{k}", .required .string)) ++
    [("tags", .required (.set .string))]
  let ctx : List (Attr × Value) :=
    (List.range fCtx).map (fun k =>
      (s!"n{k}", .prim (.int (Int64.ofNat (if k = 0 then pCtx - 1 else k))))) ++
    (List.range fCtx).map (fun k => (s!"s{k}", .prim (.string s!"v{k}"))) ++
    [("tags", .set (Set.make ((List.range 10).map fun m => .prim (.string s!"t{m}"))))]
  mkFixture "large_context"
    (mkEnv [("User", stdEntry [] []), ("Doc", stdEntry [] [])] readAct ctxTy)
    ((List.range pCtx).map pol)
    { principal := alice, action := readAct, resource := doc, context := Map.make ctx }
    (Map.make [])

/-- `large_hierarchy`: trees of groups and folders (branching `bH`, depth `dH`),
    `uH` users in `mH` leaf groups each, `uH` documents in one leaf folder each. -/
def bH : Nat := 10
def dH : Nat := 4
def uH : Nat := 2000
def mH : Nat := 5
def pHier : Nat := 100

def nTree : Nat := (List.range dH).foldl (fun acc l => acc + bH ^ l) 0
def nLeaves : Nat := bH ^ (dH - 1)
def firstLeaf : Nat := nTree - nLeaves

/-- `k` and its ancestors in the tree. -/
def chainOf (k : Nat) : List Nat :=
  let rec go (fuel k : Nat) : List Nat :=
    match fuel with
    | 0 => [k]
    | fuel + 1 => if k = 0 then [0] else k :: go fuel ((k - 1) / bH)
  go dH k

def userLeaves (k : Nat) : List Nat :=
  (List.range mH).map fun m => firstLeaf + (k * 37 + m * 101) % nLeaves

def docLeaf (k : Nat) : Nat := firstLeaf + (k * 53) % nLeaves

def sortNat (l : List Nat) : List Nat := (l.mergeSort (· ≤ ·)).eraseDups

def userGroups (k : Nat) : List Nat := sortNat ((userLeaves k).flatMap chainOf)
def docFolders (k : Nat) : List Nat := sortNat (chainOf (docLeaf k))

/-- (principal group, resource folder, owner group) of policy `i`. -/
def hierPolicy (i : Nat) : Nat × Nat × Nat :=
  let ug := userGroups 0
  let df := docFolders 0
  let og := userGroups 1
  let other := ((List.range nTree).filter (· ≥ firstLeaf)).filter (fun g => !og.contains g)
  let c := if i = pHier - 1 then 0 else other[i % other.length]!
  (ug[i % ug.length]!, df[i % df.length]!, c)

open Cedar.Validation in
def largeHierFixture : Fixture :=
  let grp (k : Nat) := uid "Group" s!"g{k}"
  let fld (k : Nat) := uid "Folder" s!"f{k}"
  let groups := (List.range nTree).map fun k =>
    entity "Group" s!"g{k}" ((chainOf k).tail.map grp) []
  let folders := (List.range nTree).map fun k =>
    entity "Folder" s!"f{k}" ((chainOf k).tail.map fld) []
  let users := (List.range uH).map fun k =>
    entity "User" s!"u{k}" ((userGroups k).map grp) [("level", .prim (.int (Int64.ofNat (k % 10))))]
  let docs := (List.range uH).map fun k =>
    entity "Doc" s!"d{k}" ((docFolders k).map fld)
      [("owner", .prim (.entityUID (uid "User" s!"u{(k + 1) % uH}")))]
  let pol (i : Nat) : Policy :=
    let (a, b, c) := hierPolicy i
    let owner := Expr.getAttr (var .resource) "owner"
    let body := andAll [
      .binaryApp .lessEq (eInt 0) (.getAttr (var .principal) "level"),
      .binaryApp .less (.getAttr owner "level") (eInt 100),
      .binaryApp .mem owner (eUid "Group" s!"g{c}")]
    { id := s!"p{i}", effect := .permit,
      principalScope := .principalScope (.mem (grp a)),
      actionScope := .actionScope (.eq readAct),
      resourceScope := .resourceScope (.mem (fld b)),
      condition := [{ kind := .when, body := body }] }
  mkFixture "large_hierarchy"
    (mkEnv [("Group", stdEntry ["Group"] []),
            ("User", stdEntry ["Group"] [("level", .required .int)]),
            ("Folder", stdEntry ["Folder"] []),
            ("Doc", stdEntry ["Folder"] [("owner", .required (.entity (ety "User")))])] readAct)
    ((List.range pHier).map pol)
    { principal := uid "User" "u0", action := readAct, resource := uid "Doc" "d0",
      context := Map.make [] }
    (Map.make (groups ++ folders ++ users ++ docs))

def fixtures : List Fixture :=
  [scopeFixture, hierFixture, abacFixture, aclFixture, largeCtxFixture, largeHierFixture]

/-! ### Timing -/

@[noinline] def timeAuthorize (f : Fixture) (iters : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut allows := 0
  for _ in [0:iters] do
    match isAuthorizedP f.cps f.req f.store with
    | .ok r => if r.decision == .allow then allows := allows + 1
    | .error _ => pure ()
  let stop ← IO.monoNanosNow
  pure (allows, stop - start)

/-- The same loop on the Cedar Lean spec's `isAuthorized` (evaluation of each
    policy by `Cedar.Spec.evaluate`), for comparison. -/
@[noinline] def timeSpec (f : Fixture) (iters : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut allows := 0
  for _ in [0:iters] do
    if (isAuthorized f.req f.es f.ps).decision == .allow then allows := allows + 1
  let stop ← IO.monoNanosNow
  pure (allows, stop - start)

/-- The same loop on the decision-only program (`decideProg`). -/
@[noinline] def timeDecide (f : Fixture) (iters : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut allows := 0
  for _ in [0:iters] do
    match decideProg f.dec f.req f.store with
    | .ok d => if d == .allow then allows := allows + 1
    | .error _ => pure ()
  let stop ← IO.monoNanosNow
  pure (allows, stop - start)

def fmtNanosPerOp (nanos iters : Nat) : String :=
  let perOpTenths := (nanos * 10) / iters
  s!"{perOpTenths / 10}.{perOpTenths % 10} ns/op"

def pad (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def decisionStr : Except VmFailure Decision → String
  | .ok .allow => "allow" | .ok .deny => "deny" | .error e => s!"error {repr e}"

def run (iters : Nat) : IO Unit := do
  IO.println s!"Cedarc packed-VM bench — {iters} iters/fixture (scaled down by instructions above 32), compiled exe"
  IO.println "----------------------------------------------------------------"
  for f in fixtures do
    -- sanity: show the decision once (confirms the packed VM executes end to end)
    let d := (isAuthorizedP f.cps f.req f.store).map (·.decision)
    let instrs := f.cps.prog.prog.size
    -- Fixtures with more than 32 instructions run proportionally fewer iterations.
    let n := max 1 (iters * 32 / max 32 instrs)
    let _ ← timeAuthorize f (n / 10 + 1)   -- warmup
    let (allows, nanos) ← timeAuthorize f n
    let _ ← timeSpec f (n / 10 + 1)
    let (sAllows, sNanos) ← timeSpec f n
    let _ ← timeDecide f (n / 10 + 1)
    let (dAllows, dNanos) ← timeDecide f n
    let spec := isAuthorized f.req f.es f.ps
    let same := isAuthorizedP f.cps f.req f.store == .ok spec &&
      decideProg f.dec f.req f.store == .ok spec.decision
    IO.println s!"{pad f.name 16} | full {pad (fmtNanosPerOp nanos n) 16} | decision {pad (fmtNanosPerOp dNanos n) 14} | spec {pad (fmtNanosPerOp sNanos n) 16} | {decisionStr d} | same={same} | iters={n} | allows={allows}/{dAllows}/{sAllows} | instrs={instrs}/{f.dec.prog.size}"

end Bench

def main (args : List String) : IO Unit := do
  let iters := (args.head?.bind String.toNat?).getD 100000
  Bench.run iters
