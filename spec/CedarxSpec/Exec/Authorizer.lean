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
  CedarxSpec.Exec.Authorizer — compiled policy sets and authorization.

  A policy set is compiled once for a schema, to one program of one of two
  kinds (`Kind`), by `compilePolicySet ps schema kind mode`:

  * `.full`, for the whole response: the full program
    (`CedarcSpec/Exec/FullPath.lean`, built in `mode`), which leaves in result
    slot `i` the status of policy `i`: `0` (the condition is false), `1`
    (true) or `errStatus e` (it raised the Cedar error `e`);
  * `.decision`, for the decision only: the decision program
    (`CedarcSpec/Exec/DecisionPath.lean`), with one result slot, `1` for allow and
    `0` for deny. `compileDecision ps schema` returns the same program alone,
    and `decideProg` runs it.

  The program is assembled (`CedarcSpec/Exec/Assemble.lean`) and packed for
  the VM. It refers to policies by their position only; the header kept next
  to it maps a position to the policy's id and effect.

  `isAuthorizedP` runs a full program on a request and builds Cedar's
  `Response` from the result slots and the header: the decision (forbid
  overrides permit, default deny), the determining policies (the satisfied
  forbids on `deny`, the satisfied permits on `allow`) and the erroring
  policies. `decideP` runs a decision program. Each fails with `wrongKind` on
  a set of the other kind. A VM failure is an error, never a decision.

  A set compiled with templates (`Cedarc.compileSetT`) also holds one block
  per template and one row per link (`PTemplate`, `PLink`). Per link, the slot
  tests of its template (`principal == u`, `principal in u`, the same for the
  resource) are evaluated on the request and the store (`linkHolds`). A
  template's block runs at most once per request, and only if some link of it
  holds; a link's status is the block's status if its tests hold, and `0`
  otherwise. On the full kind the response is built from the statuses of the
  static policies followed by those of the links; on the decision kind the
  decision of the static program is combined with the links and the forbids
  program (`combineDecision`), and a search of the links of one effect stops
  at the first satisfied link (`anyLinkSat`).

  There is no check that the request is in a request environment of the
  schema: the programs are correct for requests of every environment
  (`docs/COMPILER_DESIGN.md` §3), and the correctness theorems (`CedarcSpec/Thm/Authorization.lean`) take
  "the request is in one of them" as a hypothesis, as they do for the entities.

  This file holds the executable functions only.
-/
module

public import CedarxSpec.Exec.VM
public import Cedar.Spec.Authorizer

namespace Cedarx.Packed

open Cedar.Spec Cedar.Data

/-- A packed program: its instructions, its seeded literal arena and the number
    of its result slots. -/
public structure PProg where
  prog  : PProgram
  arena : Arena
  nres  : Nat
deriving Inhabited

/-- The kind of program a policy set is compiled to: the full program, whose
    result slot `i` is the status of policy `i`, or the decision program, with
    one result slot. -/
public inductive Kind where
  | full
  | decision
deriving Repr, DecidableEq, Inhabited

/-- The test a link of a template makes on the request variable of one scope:
    none (the scope has no slot), `==` the slot's uid, or `in` the slot's uid
    (`in ?s`, and the `in` of `is E in ?s`, whose `is E` is in the block). -/
public inductive SlotTest where
  | none
  | eq
  | mem
deriving Repr, DecidableEq, Inhabited

/-- A compiled template: its id and effect, the slot tests of its principal and
    resource scopes, and its block: the program of the template with its slot
    tests replaced by `true` (`Cedarc.trueified`), one result slot. -/
public structure PTemplate where
  id     : String
  effect : Effect
  ptest  : SlotTest
  rtest  : SlotTest
  prog   : PProg
deriving Inhabited

/-- A link: its id, the index of its template, and the uid of each slot test of
    the template that is not `none`, principal first. -/
public structure PLink where
  id   : PolicyID
  tpl  : Nat
  uids : List EntityUID
deriving Inhabited

/-- A compiled policy set: its kind, its program, and the header: the id and
    effect of policy `i`, at position `i`. With templates, the header lists the
    static policies, then the links with the effect of their template; the
    program is that of the static policies; `templates` and `links` hold the
    blocks and the rows; on the decision kind `forbids` is the program of the
    static forbids as permits (`1` iff one holds); `linksDigest` is the digest
    of the rows (`Wire.linksDigestInput`). Without templates the
    four fields keep their defaults. -/
public structure PCompiledPolicySet where
  kind     : Kind
  prog     : PProg
  policies : List (PolicyID × Effect)
  templates : List PTemplate := []
  links : List PLink := []
  forbids : Option PProg := none
  linksDigest : ByteArray := ByteArray.empty
deriving Inhabited

/-- The VM's own failures, and a set of the wrong kind (`wrongKind`). None of
    them is a verdict of a policy. -/
public inductive VmFailure where
  | outOfFuel
  | outOfMemory
  | fault
  | wrongKind
deriving Repr, DecidableEq, Inhabited

/-- The satisfied forbids, the satisfied permits and the erroring policies, from
    the header and the status array, in policy order. -/
public def statusLists : List (PolicyID × Effect) → List UInt8 →
    List PolicyID × List PolicyID × List PolicyID
  | (id, eff) :: hs, r :: rs =>
    let (fs, ps, es) := statusLists hs rs
    if r == 1 then
      if eff == .forbid then (id :: fs, ps, es) else (fs, id :: ps, es)
    else if r == 0 then (fs, ps, es)
    else (fs, ps, id :: es)
  | _, _ => ([], [], [])

/-- Cedar's response, from the header and the status array. -/
public def responseOf (hdr : List (PolicyID × Effect)) (res : List UInt8) : Response :=
  let (fs, ps, es) := statusLists hdr res
  let forbids := Set.make fs
  let permits := Set.make ps
  let erroringPolicies := Set.make es
  if forbids.isEmpty && !permits.isEmpty
  then { decision := .allow, determiningPolicies := permits, erroringPolicies }
  else { decision := .deny,  determiningPolicies := forbids, erroringPolicies }

/-- Run a packed program to its result slots. A program that ends otherwise
    than with `haltpg` is a fault: none of the compiled ones does. -/
public def runProg (p : PProg) (req : Request) (store : Store) : Except VmFailure (Array UInt8) :=
  match (runProgFull p.prog p.nres req store p.arena).1 with
  | .done res    => .ok res
  | .outOfFuel   => .error .outOfFuel
  | .outOfMemory => .error .outOfMemory
  | _            => .error .fault

/-- A slot test on the uid `v` of a request variable: `==` is equality of
    uids, `in` is `Store.memUid` on the type (`encName`) and eid strings, as
    `inuids` does (`Exec/VM.lean`). A test without its uid fails. -/
public def SlotTest.holds (store : Store) (v : EntityUID) : SlotTest → Option EntityUID → Bool
  | .none, _ => true
  | .eq, some u => v == u
  | .mem, some u => store.memUid (encName v.ty) v.eid (encName u.ty) u.eid
  | _, Option.none => false

/-- The slot tests of the template `t` hold for the link `l` on the request. -/
public def linkHolds (store : Store) (req : Request) (t : PTemplate) (l : PLink) : Bool :=
  let (pu, rest) := match t.ptest with
    | .none => (none, l.uids)
    | _ => (l.uids.head?, l.uids.drop 1)
  t.ptest.holds store req.principal pu && t.rtest.holds store req.resource rest.head?

/-- The status of the block of each template: its result slot if some link of
    the template holds (the block runs once), `0` if none does (it does not
    run). -/
public def templateStatuses (cps : PCompiledPolicySet) (req : Request) (store : Store) :
    Except VmFailure (List UInt8) :=
  cps.templates.zipIdx.mapM fun (t, i) =>
    if cps.links.any (fun l => l.tpl == i && linkHolds store req t l) then
      (runProg t.prog req store).map (·[0]!)
    else .ok 0

/-- The status of each link, from the statuses `ts` of the blocks: its
    template's status if the link holds, `0` otherwise. -/
public def linkStatuses (cps : PCompiledPolicySet) (ts : List UInt8) (req : Request)
    (store : Store) : List UInt8 :=
  cps.links.map fun l => match cps.templates[l.tpl]? with
    | some t => if linkHolds store req t l then ts.getD l.tpl 0 else 0
    | none => 0

/-- Cedar's `isAuthorized` on the VM: run the full program of the set on the
    request and build the response from the result slots. Fails with
    `wrongKind` on a decision program.

    With templates, the result slots of the main program are the statuses of the
    static policies, and `linkStatuses` gives those of the links, in the order
    of the header. -/
public def isAuthorizedP (cps : PCompiledPolicySet) (req : Request) (store : Store) :
    Except VmFailure Response :=
  match cps.kind with
  | .full =>
    if cps.templates.isEmpty then
      (runProg cps.prog req store).map fun res => responseOf cps.policies res.toList
    else do
      let res ← runProg cps.prog req store
      let ts ← templateStatuses cps req store
      .ok (responseOf cps.policies (res.toList ++ linkStatuses cps ts req store))
  | .decision => .error .wrongKind

/-- Cedar's decision on the VM: run a decision program. -/
public def decideProg (p : PProg) (req : Request) (store : Store) : Except VmFailure Decision :=
  (runProg p req store).map fun res => if res[0]! == 1 then .allow else .deny

/-- Is a link satisfied whose template has the effect `eff`, from the
    templates `ts` with their indices in `cps.templates`? The templates are
    tried in order. The block of a template of effect `eff` runs only if some
    link of it holds, and the search stops at the first block that returns `1`.
    A link of `cps.links` is satisfied iff its slot tests hold and its
    template's block returns `1`, so this is `true` iff one of the links of
    these templates with effect `eff` is satisfied. -/
public def anyLinkSatIn (cps : PCompiledPolicySet) (eff : Effect) (req : Request)
    (store : Store) : List (PTemplate × Nat) → Except VmFailure Bool
  | [] => .ok false
  | (t, i) :: rest =>
    if t.effect == eff && cps.links.any (fun l => l.tpl == i && linkHolds store req t l) then
      match runProg t.prog req store with
      | .ok r => if r[0]! == 1 then .ok true else anyLinkSatIn cps eff req store rest
      | .error e => .error e
    else anyLinkSatIn cps eff req store rest

/-- Is a link of effect `eff` satisfied (`anyLinkSatIn` on every template)? -/
public def anyLinkSat (cps : PCompiledPolicySet) (eff : Effect) (req : Request) (store : Store) :
    Except VmFailure Bool :=
  anyLinkSatIn cps eff req store cps.templates.zipIdx

/-- The decision with links, from the decision `d` of the static policies,
    whether a forbid link is satisfied (`fl`), whether a permit link is (`pl`),
    and the decision of the forbids program (`allow` iff a static forbid
    holds) (`docs/DESIGN.md` §9). Each of the three is computed only if the
    decision still depends on it: on `allow`, `fl` alone; on `deny`, `pl`, then
    `fl` if `pl` holds, then the forbids program if `fl` does not. -/
public def combineDecision (d : Decision) (fl pl : Unit → Except VmFailure Bool)
    (forbids : Unit → Except VmFailure Decision) : Except VmFailure Decision :=
  match d with
  | .allow => (fl ()).map fun f => if f then .deny else .allow
  | .deny =>
    match pl () with
    | .error e => .error e
    | .ok false => .ok .deny
    | .ok true =>
      match fl () with
      | .error e => .error e
      | .ok true => .ok .deny
      | .ok false =>
        (forbids ()).map fun f => match f with
          | .allow => .deny
          | .deny => .allow

/-- Cedar's decision on the VM: run the decision program of a compiled set.
    Fails with `wrongKind` on a full program.

    With templates, the main program decides on the static policies; a block's
    result slot is `1` iff its template, trueified, is satisfied. -/
public def decideP (cps : PCompiledPolicySet) (req : Request) (store : Store) :
    Except VmFailure Decision :=
  match cps.kind with
  | .decision =>
    if cps.templates.isEmpty then decideProg cps.prog req store
    else do
      let d ← decideProg cps.prog req store
      combineDecision d (fun _ => anyLinkSat cps .forbid req store)
        (fun _ => anyLinkSat cps .permit req store) fun _ => match cps.forbids with
        | some f => decideProg f req store
        | none => .error .fault
  | .full => .error .wrongKind

end Cedarx.Packed
