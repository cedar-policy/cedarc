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

import KernelProofs.SliceLink
import KernelProofs.CheckedEndToEnd
import CedarcSpec.Thm.Insensitive

/-!
# Slicing: end to end

Design `docs/SLICING_DESIGN.md` §7.3, `SliceEnd`. Experimental.

A full policy set sliced to the fixed request variables of `req0` (`slice::slice_program`) answers
every request that agrees with `req0` on those variables as the unsliced set does: the decision,
the determining policies and the erroring policies of Cedar's `isAuthorized` on all the policies,
and the three lists of policy ids in Cedar's order. The response indices of the sliced set are
positions in `keep`; `ps[keep[k]]` is the policy at index `k`.

* `Agrees fx req0 req`: `req` has the UIDs of `req0` for the variables `fx` fixes.
* `MainCrateSliceRequest req0 rq0 vars0 pin Pv`: the main crate packed the fixed request and then
  the pinned ancestors `Pv v` of each variable (`SliceWithHierarchy::pack`, `src/slice.rs`); with no
  ancestors and `pin.hier` false it is `MainCrateRequest` (`SliceWith`).
* `HierAgrees fx Pv req es`: in `es`, the entity of each fixed variable of `req` has exactly the
  ancestors `Pv v` (an entity absent from `es` has none).
* `SlicedAuthzPost`: `Authz.AuthzPost` with the policies read through `keep`.
* `LoadSliceProg sp q`: `q` is the sliced program, or the program `fuse_program` returns on it.
* `isAuthorized_drop`: removing policies whose status is 0 does not change Cedar's response.
* `end_to_end_sliced`, `end_to_end_sliced_checked`, `end_to_end_sliced_t`: the theorems.
* `slice_matches_sound`, `slice_matches_complete`: the per-request check returns 0 exactly for the
  requests that agree with `req0`.
* `slice_hier_matches_sound`: the hierarchy check returns 0 only when `HierAgrees` holds.
* `checked_hier_matches_sound`: the hierarchy check on a checked store (`actions.rs`) returns 0
  only when `HierAgrees` holds on the entities with the schema's actions (`insertActions`).
* `checked_hier_matches_complete`: the same check returns 0 whenever `HierAgrees` holds there.

With `pin.hier` the theorems need, for each request, `HierAgrees` (`end_to_end_sliced`) or the
hierarchy check returning 0 (`end_to_end_sliced_checked`); a request outside it can get a different
answer from the sliced set than from the unsliced one, and the main crate refuses it
(`AuthzError::InvalidHierarchyForSlice`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data

namespace KernelProofs.SliceEnd

open KernelProofs KernelProofs.SliceRust KernelProofs.SliceAbs KernelProofs.SliceLink

/-! ### Definitions -/

/-- `req` has the UIDs of `req0` for the variables that `fx` fixes. -/
def Agrees (fx : slice.SliceFix) (req0 req : Request) : Prop :=
  (fx.principal = true → req.principal = req0.principal) ∧
  (fx.action = true → req.action = req0.action) ∧
  (fx.resource = true → req.resource = req0.resource)

theorem agrees_fixP {fx : slice.SliceFix} {req0 req : Request} (h : Agrees fx req0 req) :
    ∀ v, FixP fx v → varUid req v = varUid req0 v := by
  intro v hv
  cases v <;> simp only [FixP] at hv <;> simp [varUid, h.1, h.2.1, h.2.2, hv]

/-- The policy at index `k` of a sliced set. -/
def kp (ps : List Policy) (keep : alloc.vec.Vec Std.U32) (k : Nat) : Policy :=
  ps[(keep.val[k]!).val]!

/-- `Authz.AuthzPost`, with the policy at response index `k` read as `ps[keep[k]]`. -/
def SlicedAuthzPost (ps : List Policy) (keep : alloc.vec.Vec Std.U32) (req : Request) (es : Entities) :
    Authz.AuthzOut → Prop
  | (r, _, _, _, _, _, _, permits, forbids, erroring) =>
    (∀ f, r = .Err f → f = .OutOfMemory) ∧
    (∀ allow, r = .Ok allow →
      (allow = true ↔ (isAuthorized req es ps).decision = .allow) ∧
      (isAuthorized req es ps).determiningPolicies =
        Set.make ((if allow then permits else forbids).val.map (fun k => (kp ps keep k.val).id)) ∧
      (isAuthorized req es ps).erroringPolicies =
        Set.make (erroring.val.map (fun x => (kp ps keep x.1.val).id)) ∧
      (∀ x ∈ erroring.val, evaluate (kp ps keep x.1.val).toExpr req es = .error (toCedarError x.2)))

/-- The three lists of a sliced set, read as `ps[keep[k]]`, are Cedar's lists over `ps`. -/
def SlicedOrdered (ps : List Policy) (keep : alloc.vec.Vec Std.U32) (req : Request) (es : Entities)
    (r : Authz.AuthzOut) : Prop :=
  ∀ allow, r.1 = .Ok allow →
    r.2.2.2.2.2.2.2.1.val.map (fun k => (kp ps keep k.val).id) =
      ps.filterMap (satisfiedWithEffect .permit · req es) ∧
    r.2.2.2.2.2.2.2.2.1.val.map (fun k => (kp ps keep k.val).id) =
      ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
    r.2.2.2.2.2.2.2.2.2.val.map (fun x => (kp ps keep x.1.val).id) =
      ps.filterMap (errored · req es)

/-- The program a sliced set runs: the sliced program (`SlicedPolicySet::from_bytes`), or the
    program `fuse_program` returns on it (`SlicedPolicySet::from_bytes_with`). -/
def LoadSliceProg (sp : slice.Sliced) (q : prog.Program) : Prop :=
  q = sp.prog ∨ prog.fuse_program sp.prog = Result.ok q

/-! ### The fixed request with pinned ancestors -/

/-- `pack_uid` of each UID of `us`, in order, into segment 1 (`SEG_REQUEST`) from `buf`, returning
    the addresses `as` and the buffer `bf`. -/
inductive PackPins : alloc.vec.Vec Std.U8 → List EntityUID → alloc.vec.Vec Std.U8 → List Std.U32 → Prop
  | nil (buf : alloc.vec.Vec Std.U8) : PackPins buf [] buf []
  | cons {buf b1 bf ty eid : alloc.vec.Vec Std.U8} {u : EntityUID} {us : List EntityUID} {a : Std.U32}
      {ads : List Std.U32} :
      ty.val.map toU8 = utf8 (encName u.ty) → eid.val.map toU8 = utf8 u.eid →
      pack.pack_uid buf 1#u32 ty eid = Result.ok (.Ok a, b1) → PackPins b1 us bf ads →
      PackPins buf (u :: us) bf (a :: ads)

/-- `SliceWithHierarchy::pack` (`src/slice.rs`): the fixed request packed as `MainCrateRequest`
    into `rqA`, then `pack_uid` of the pinned ancestors of the principal, the action and the
    resource, in this order, into the same buffer, which ends as `rq0`; the addresses are the lists
    of `pin`. `SliceWith` is the case with no ancestors (`of_request`). -/
structure MainCrateSliceRequest (req0 : Request) (rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars)
    (pin : slice.Pin) (Pv : prog.Var → List EntityUID) : Prop where
  args : ∃ rqA b1 b2, EndToEnd.MainCrateRequest req0 rqA vars0 ∧
    PackPins rqA (Pv .Principal) b1 pin.principal.val ∧ PackPins b1 (Pv .Action) b2 pin.action.val ∧
    PackPins b2 (Pv .Resource) rq0 pin.resource.val

/-- `SliceWith`: no ancestors, `Pin::default()`. -/
theorem MainCrateSliceRequest.of_request {req0 : Request} {rq0 : alloc.vec.Vec Std.U8}
    {vars0 : exec.Vars} (h : EndToEnd.MainCrateRequest req0 rq0 vars0) :
    MainCrateSliceRequest req0 rq0 vars0
      ⟨false, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ (fun _ => []) :=
  ⟨⟨rq0, rq0, rq0, h, .nil _, .nil _, .nil _⟩⟩

theorem PackPins.facts (hplat : System.Platform.numBits = 64) {buf bf : alloc.vec.Vec Std.U8}
    {us : List EntityUID} {ads : List Std.U32} (h : PackPins buf us bf ads) :
    BExt (toBytes buf) (toBytes bf) ∧ ads.length = us.length ∧
      ∀ k (hk : k < us.length), Pack.Holds 1 (toBytes bf) (.prim (.entityUID us[k])) (toU32 ads[k]!) := by
  induction h with
  | nil => exact ⟨List.prefix_refl _, rfl, fun k hk => by simp at hk⟩
  | @cons buf b1 bf ty eid u us a ads ht he hpk _ ih =>
    have hs : (1#u32 : Std.U32).val < 4 := by decide
    have hs' : (1#u32 : Std.U32).val = 1 := by decide
    obtain ⟨p1, -⟩ := Pack.pack_uid_spec hplat ht he hs hpk
    obtain ⟨eR, hlen, hH⟩ := ih
    refine ⟨Pack.bext_trans p1.bext eR, by simp [hlen], fun k hk => ?_⟩
    cases k with
    | zero =>
      have := p1.holds.extend hs eR
      rw [hs'] at this; simpa using this
    | succ k => simpa using hH k (by simpa using hk)

/-- `PackedRequest::repack` into a buffer that later grows: the four addresses hold the request
    in the grown buffer. -/
theorem reqR_ext (hplat : System.Platform.numBits = 64) {req : Request} {rq rq' : alloc.vec.Vec Std.U8}
    {vars : exec.Vars} (h : EndToEnd.MainCrateRequest req rq vars) (he : BExt (toBytes rq) (toBytes rq')) :
    Pack.ReqR rq' req vars := by
  obtain ⟨pt, pe, at', ae, rt, re, ctx, b1, b2, b3, stk, stk', hargs, h1, h2, h3, h4⟩ := h.args
  have hs : (1#u32 : Std.U32).val < 4 := by decide
  obtain ⟨p1, -⟩ := Pack.pack_uid_spec hplat hargs.pt hargs.pe hs h1
  obtain ⟨p2, -⟩ := Pack.pack_uid_spec hplat hargs.at' hargs.ae hs h2
  obtain ⟨p3, -⟩ := Pack.pack_uid_spec hplat hargs.rt hargs.re hs h3
  obtain ⟨-, p4⟩ := Pack.pack_record_in_value hplat hargs.ctx hargs.canon hs h4
  have e34 := Pack.bext_trans p4.bext he
  have e24 := Pack.bext_trans p3.bext e34
  have e14 := Pack.bext_trans p2.bext e24
  have hs' : (1#u32 : Std.U32).val = 1 := by decide
  refine ⟨fun st li wk => ?_, fun st li wk => ?_, fun st li wk => ?_, fun st li wk => ?_,
    hargs.canon⟩
  · have := (p1.holds.extend hs e14) (Mem.ofVecs st rq' li wk)
    rw [hs'] at this; exact this (Pack.segIs_rq st rq' li wk)
  · have := (p2.holds.extend hs e24) (Mem.ofVecs st rq' li wk)
    rw [hs'] at this; exact this (Pack.segIs_rq st rq' li wk)
  · have := (p3.holds.extend hs e34) (Mem.ofVecs st rq' li wk)
    rw [hs'] at this; exact this (Pack.segIs_rq st rq' li wk)
  · have := (p4.holds.extend hs he) (Mem.ofVecs st rq' li wk)
    rw [hs'] at this; exact this (Pack.segIs_rq st rq' li wk)

/-- The fixed request and the pinned ancestors in `rq0`. -/
theorem sliceRequest_facts (hplat : System.Platform.numBits = 64) {req0 : Request}
    {rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    (h : MainCrateSliceRequest req0 rq0 vars0 pin Pv) :
    Pack.ReqR rq0 req0 vars0 ∧ PinR rq0 pin Pv := by
  obtain ⟨rqA, b1, b2, hA, hP, hAc, hR⟩ := h.args
  obtain ⟨eP, lP, hHP⟩ := hP.facts hplat
  obtain ⟨eA, lA, hHA⟩ := hAc.facts hplat
  obtain ⟨eR, lR, hHR⟩ := hR.facts hplat
  have hs : (1 : Nat) < 4 := by decide
  refine ⟨reqR_ext hplat hA (Pack.bext_trans eP (Pack.bext_trans eA eR)), fun v hv => ?_⟩
  cases v with
  | Context => exact absurd rfl hv
  | Principal =>
    refine ⟨lP, fun k hk st li wk => ?_⟩
    exact ((hHP k hk).extend hs (Pack.bext_trans eA eR)) _ (Pack.segIs_rq st rq0 li wk)
  | Action =>
    refine ⟨lA, fun k hk st li wk => ?_⟩
    exact ((hHA k hk).extend hs eR) _ (Pack.segIs_rq st rq0 li wk)
  | Resource =>
    refine ⟨lR, fun k hk st li wk => ?_⟩
    exact (hHR k hk) _ (Pack.segIs_rq st rq0 li wk)

/-- In `es`, the entity of each fixed variable of `req` has exactly the ancestors `Pv v`. -/
def HierAgrees (fx : slice.SliceFix) (Pv : prog.Var → List EntityUID) (req : Request)
    (es : Entities) : Prop :=
  ∀ v a, fixedB fx v = true → varUid req (toVar v) = some a →
    ∀ u, u ∈ es.ancestorsOrEmpty a ↔ u ∈ Pv v

/-- `HierAgrees` gives the hypothesis of `SliceLink.slice_run` on the ancestors. -/
theorem anc_of_hier {fx : slice.SliceFix} {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    {req : Request} {es : Entities} {lits : Array Lit} (h : pin.hier = true → HierAgrees fx Pv req es) :
    ∀ v a (l : Nat) u, FixP fx v → varUid req v = some a → lits[l]? = some (Lit.uid u) →
      ¬ PinP pin.hier Pv v u → u ∉ es.ancestorsOrEmpty a := by
  intro v a l u hfx hva _ hnp
  cases hh : pin.hier
  · exact absurd (.inl hh) hnp
  · have hnp' : u ∉ Pv (ofVar v) := fun hm => hnp (.inr hm)
    obtain ⟨v', rfl, hv'⟩ : ∃ v', v = toVar v' ∧ fixedB fx v' = true := by
      cases v
      · exact ⟨.Principal, rfl, hfx⟩
      · exact ⟨.Action, rfl, hfx⟩
      · exact ⟨.Resource, rfl, hfx⟩
      · exact absurd hfx (by simp [FixP])
    simp only [ofVar_toVar] at hnp'
    exact fun hm => hnp' ((h hh v' a hv' hva u).1 hm)

/-! ### Dropping policies of status 0 -/

theorem stat_zero {p : Policy} {req : Request} {es : Entities} (h : IR.stat p.toExpr req es = 0)
    (eff : Effect) : satisfiedWithEffect eff p req es = none ∧ errored p req es = none := by
  unfold IR.stat at h
  split at h
  · cases h
  · rename_i v hv he
    refine ⟨?_, ?_⟩
    · simp [satisfiedWithEffect, satisfied, he]; intro _ e; exact hv e
    · simp [errored, hasError, he]
  · rename_i e he
    exact absurd h (Authz.errStatus_ne e).1

theorem filterMap_drop {α β : Type} (u : Nat → Bool) (g : Nat → α) (f : α → Option β) :
    ∀ l : List Nat, (∀ k ∈ l, u k = false → f (g k) = none) →
      ((l.filter u).map g).filterMap f = (l.map g).filterMap f
  | [], _ => rfl
  | k :: l, h => by
    have ih := filterMap_drop u g f l (fun k' hk' => h k' (by simp [hk']))
    by_cases hk : u k = true
    · rw [List.filter_cons_of_pos hk]
      simp only [List.map_cons, List.filterMap_cons]
      rw [ih]
    · have : f (g k) = none := h k (by simp) (by simpa using hk)
      rw [List.filter_cons_of_neg hk]
      simp only [List.map_cons, List.filterMap_cons, this]
      exact ih

theorem map_range_get (ps : List Policy) : (List.range ps.length).map (fun k => ps[k]!) = ps := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos ps i h2]

/-- **Removing policies of status 0.** The policies of `ps` at the marked positions of `used`,
    when every unmarked policy has status 0, give Cedar's lists of `ps`. -/
theorem filterMap_keep {ps : List Policy} {used : List Bool} {req : Request} {es : Entities}
    (h0 : ∀ k < ps.length, used[k]! = false → IR.stat ps[k]!.toExpr req es = 0) (eff : Effect) :
    ((marks used ps.length).map (fun k => ps[k]!)).filterMap (satisfiedWithEffect eff · req es) =
      ps.filterMap (satisfiedWithEffect eff · req es) ∧
    ((marks used ps.length).map (fun k => ps[k]!)).filterMap (errored · req es) =
      ps.filterMap (errored · req es) := by
  have hz : ∀ k ∈ List.range ps.length, used[k]! = false →
      satisfiedWithEffect eff ps[k]! req es = none ∧ errored ps[k]! req es = none :=
    fun k hk hu => stat_zero (h0 k (List.mem_range.1 hk) hu) eff
  refine ⟨?_, ?_⟩
  · conv => rhs; rw [← map_range_get ps]
    exact filterMap_drop (fun k => used[k]!) (fun k => ps[k]!) _ _ (fun k hk hu => (hz k hk hu).1)
  · conv => rhs; rw [← map_range_get ps]
    exact filterMap_drop (fun k => used[k]!) (fun k => ps[k]!) _ _ (fun k hk hu => (hz k hk hu).2)

/-- **Cedar's response does not change** when policies of status 0 are removed. -/
theorem isAuthorized_drop {ps : List Policy} {used : List Bool} {req : Request} {es : Entities}
    (h0 : ∀ k < ps.length, used[k]! = false → IR.stat ps[k]!.toExpr req es = 0) :
    isAuthorized req es ((marks used ps.length).map (fun k => ps[k]!)) = isAuthorized req es ps := by
  have e1 := (filterMap_keep h0 .permit).1
  have e2 := (filterMap_keep h0 .forbid).1
  have e3 := (filterMap_keep h0 .permit).2
  unfold isAuthorized satisfiedPolicies errorPolicies
  rw [e1, e2, e3]

/-! ### From the kept policies to all the policies -/

theorem idxs_lt {n : Nat} (hn : n ≤ 2^32) {k : Std.U32} (h : k ∈ Authz.idxs 0 n) : k.val < n := by
  have : k.val ∈ (Authz.idxs 0 n).map (·.val) := List.mem_map.2 ⟨k, h, rfl⟩
  rw [Authz.idxs_val hn] at this
  simpa using this

theorem errOf_fst {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    {x : Std.U32 × prog.CedarError} (h : Authz.errOf ps req es k = some x) : x.1 = k := by
  unfold Authz.errOf at h
  split at h
  · cases h; rfl
  · cases h

/-- The policies of the sliced set, in their order. -/
def keptPs (ps : List Policy) (used : List Bool) : List Policy :=
  (marks used ps.length).map (fun k => ps[k]!)

theorem kept_get {ps : List Policy} {used : List Bool} {keep : alloc.vec.Vec Std.U32}
    (hkeep : keep.val.map (·.val) = marks used ps.length) {k : Nat}
    (hk : k < (keptPs ps used).length) : (keptPs ps used)[k]! = kp ps keep k := by
  have hk' : k < (marks used ps.length).length := by simpa [keptPs] using hk
  have hkl : k < keep.val.length := by
    have := congrArg List.length hkeep; simp at this; omega
  have hv : (keep.val[k]!).val = (marks used ps.length)[k] := by
    have := congrArg (fun l => l[k]?) hkeep
    simp only [List.getElem?_map, List.getElem?_eq_getElem hkl, List.getElem?_eq_getElem hk',
      Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos _ k hkl]; exact this
  rw [getElem!_pos _ k hk, kp, hv]
  simp [keptPs]

/-- `RunPost` on the kept policies gives the statements about all the policies. -/
theorem sliced_of_run {ps : List Policy} {used : List Bool} {keep : alloc.vec.Vec Std.U32}
    {req : Request} {es : Entities} (hmax : ps.length < 2^32)
    (hkeep : keep.val.map (·.val) = marks used ps.length)
    (h0 : ∀ k < ps.length, used[k]! = false → IR.stat ps[k]!.toExpr req es = 0)
    (out : Authz.AuthzOut) (hrun : Authz.RunPost (keptPs ps used) req es out) :
    SlicedAuthzPost ps keep req es out ∧ SlicedOrdered ps keep req es out := by
  have hlen : (keptPs ps used).length ≤ ps.length := by
    simp only [keptPs, List.length_map, marks]
    exact (List.length_filter_le _ _).trans (by simp)
  have hmax' : (keptPs ps used).length < 2^32 := by omega
  have hA := Authz.authzPost_of_run hmax' out hrun
  have hO := Authz.orderedPost_of_run hmax' out hrun
  have hdrop : isAuthorized req es (keptPs ps used) = isAuthorized req es ps := isAuthorized_drop h0
  have hfm := fun eff => filterMap_keep (ps := ps) (used := used) (req := req) (es := es) h0 eff
  obtain ⟨r, a1, a2, a3, a4, a5, a6, P, F, Er⟩ := out
  have hn' : (keptPs ps used).length ≤ 2^32 := by omega
  -- the indices of the three vectors are below the number of kept policies
  have hbound : ∀ allow, r = .Ok allow →
      (∀ k ∈ P.val, k.val < (keptPs ps used).length) ∧ (∀ k ∈ F.val, k.val < (keptPs ps used).length) ∧
      (∀ x ∈ Er.val, x.1.val < (keptPs ps used).length) := by
    intro allow hr
    obtain ⟨hP, hF, hE, -⟩ := hrun.2 allow hr
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun x hx => ?_⟩
    · rw [hP] at hk; exact idxs_lt hn' (List.mem_filter.1 hk).1
    · rw [hF] at hk; exact idxs_lt hn' (List.mem_filter.1 hk).1
    · rw [hE] at hx
      obtain ⟨k, hk, hkx⟩ := List.mem_filterMap.1 hx
      rw [errOf_fst hkx]; exact idxs_lt hn' hk
  have hmapP : ∀ (l : List Std.U32), (∀ k ∈ l, k.val < (keptPs ps used).length) →
      l.map (fun k => (keptPs ps used)[k.val]!.id) = l.map (fun k => (kp ps keep k.val).id) :=
    fun l hl => List.map_congr_left (fun k hk => by rw [kept_get hkeep (hl k hk)])
  have hmapE : ∀ (l : List (Std.U32 × prog.CedarError)), (∀ x ∈ l, x.1.val < (keptPs ps used).length) →
      l.map (fun x => (keptPs ps used)[x.1.val]!.id) = l.map (fun x => (kp ps keep x.1.val).id) :=
    fun l hl => List.map_congr_left (fun x hx => by rw [kept_get hkeep (hl x hx)])
  refine ⟨⟨hA.1, fun allow hr => ?_⟩, fun allow hr => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hA.2 allow hr
    obtain ⟨hbP, hbF, hbE⟩ := hbound allow hr
    rw [hdrop] at b1 b2 b3
    refine ⟨b1, ?_, ?_, fun x hx => ?_⟩
    · rw [b2]; congr 1; split
      · exact hmapP _ hbP
      · exact hmapP _ hbF
    · rw [b3, hmapE _ hbE]
    · rw [← kept_get hkeep (hbE x hx)]; exact b4 x hx
  · simp only at hr
    obtain ⟨o1, o2, o3⟩ := hO allow hr
    obtain ⟨hbP, hbF, hbE⟩ := hbound allow hr
    simp only at o1 o2 o3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmapP _ hbP, o1]; exact (hfm .permit).1
    · rw [← hmapP _ hbF, o2]; exact (hfm .forbid).1
    · rw [← hmapE _ hbE, o3]; exact (hfm .permit).2

/-! ### The Rust loop on the sliced program -/

/-- The Rust loop on the program `fp` of either load path of the sliced program `spp` computes
    what the program machine computes on `c'` within `m` steps, for every fuel `F ≥ m`. -/
theorem progRun_sliced (hplat : System.Platform.numBits = 64) {c' : Compiled} {spp fp : prog.Program}
    {la : Array UInt32} (hwf : Heights.WfP spp) (hsim : ProgSim c' spp la)
    (hlits : ∀ st rq wk : alloc.vec.Vec Std.U8, Decode.LitsEnv (Mem.ofVecs st rq spp.lits wk) c'.lits la)
    (hload : LoadProg spp fp)
    {req : Request} {es : Entities} {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {ix : index.SortedIndex}
    (hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es)
    (n : Std.Usize) {r : Array UInt8} {m : Nat} {F : Std.Usize} (hm : m ≤ F.val)
    (hrun : ProgSem.pexec m (InstrSem.Env.of c' req es) (ProgSem.PState.init n.val) = .done r) :
    Authz.FullProgOK_f Index.EI fp F bf rq vars ix n r := by
  intro wk stack refs fields res
  obtain ⟨hwfF, hlitsF, hsimF⟩ := loadProg_correct hwf hsim hload
  have henvP : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs bf rq fp.lits wk0) (InstrSem.Env.of c' req es) la Index.EI vars ix :=
    fun wk0 _ => hlitsF ▸ Decode.envR_of (hlits bf rq wk0)
      ⟨hR.principal _ _ _, hR.action _ _ _, hR.resource _ _ _, hR.context _ _ _, hR.ctxCanon⟩
  exact ProgRun.exec_prog_f_correct hplat hwfF hsimF henvP (fun wk0 => hsto _ _ wk0)
    (by simp [index.SortedIndex.Insts.Cedarx_kernelExecEntities.large]) wk stack refs fields res n r F m
    hm hrun


/-- `progRun_sliced` for any `Entities` instance that is a store of `es`. -/
theorem progRun_sliced_on (hplat : System.Platform.numBits = 64) {c' : Compiled} {spp fp : prog.Program}
    {la : Array UInt32} (hwf : Heights.WfP spp) (hsim : ProgSim c' spp la)
    (hlits : ∀ st rq wk : alloc.vec.Vec Std.U8, Decode.LitsEnv (Mem.ofVecs st rq spp.lits wk) c'.lits la)
    (hload : LoadProg spp fp)
    {req : Request} {es : Entities} {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es)
    (n : Std.Usize) {r : Array UInt8} {m : Nat} {F : Std.Usize} (hm : m ≤ F.val)
    (hrun : ProgSem.pexec m (InstrSem.Env.of c' req es) (ProgSem.PState.init n.val) = .done r) :
    Authz.FullProgOK_f EI fp F bf rq vars ix n r := by
  intro wk stack refs fields res
  obtain ⟨hwfF, hlitsF, hsimF⟩ := loadProg_correct hwf hsim hload
  have henvP : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs bf rq fp.lits wk0) (InstrSem.Env.of c' req es) la EI vars ix :=
    fun wk0 _ => hlitsF ▸ Decode.envR_of (hlits bf rq wk0)
      ⟨hR.principal _ _ _, hR.action _ _ _, hR.resource _ _ _, hR.context _ _ _, hR.ctxCanon⟩
  exact ProgRun.exec_prog_f_correct hplat hwfF hsimF henvP (fun wk0 => hsto _ wk0)
    hlarge wk stack refs fields res n r F m
    hm hrun

/-! ### End to end -/

/-- `end_to_end_sliced` for any `Entities` instance that is a store of `es`. -/
theorem end_to_end_sliced_on (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fx : slice.SliceFix} {rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {req0 : Request}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    {sp : slice.Sliced}
    (hsp : slice.slice_program kps.prog kps.effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    {fp : prog.Program} (hload : LoadSliceProg sp fp) {fuel : Std.Usize}
    (hfuel : fuel.val = kps.prog.ops.length)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (hagree : Agrees fx req0 req)
    (hhier : pin.hier = true → HierAgrees fx Pv req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_f EI fp fuel kps.links lx sp.effects bf rq vars ix wk stack refs fields
        res tres permits forbids erroring ⦃ r =>
          SlicedAuthzPost ps sp.keep req es r ∧ SlicedOrdered ps sp.keep req es r ⦄) := by
  -- the decoded artifact
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, heffs, hkind, ⟨cpF, hpath, hfull⟩, hlt, hll⟩ := H kps rfl
  obtain ⟨helen, heff0⟩ := EndToEnd.effects_of heffs
  have hmax : ps.length < 2^32 := (Artifact.compileArtifact_ok hc).choose_spec.choose_spec.2.1
  obtain ⟨nA, cA, hasm⟩ := hpath.assemble
  have hlk := Decode.resolveHints_litKind (ets := schema.ets) (Decode.assembleProg_litKind hasm)
  have hd : DecOK ⟨(resolveHints schema.ets cpF).instrs, (resolveHints schema.ets cpF).lits⟩ kps.prog
      (DecodeInstr.litAddrs (seedLits (resolveHints schema.ets cpF).lits).2) :=
    ⟨hfull.1, hfull.2.1, hfull.2.2, hlk⟩
  -- the requests and the store
  have hR := EndToEnd.request_facts hplat hreq
  obtain ⟨hR0, hPR⟩ := sliceRequest_facts hplat hreq0
  -- the program machine runs the code
  obtain ⟨hrun, hn⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
  have hsz : (resolveHints schema.ets cpF).instrs.size = cpF.instrs.size := by simp [resolveHints]
  have hrun' : ProgSem.pexec (resolveHints schema.ets cpF).instrs.size
      (InstrSem.Env.of ⟨(resolveHints schema.ets cpF).instrs, (resolveHints schema.ets cpF).lits⟩ req es)
      (ProgSem.PState.init kps.effects.length) = .done (ps.map fun q => IR.stat q.toExpr req es).toArray := by
    have := (Proof.prun_resolveHints schema.ets cpF _ req es).trans hrun
    rw [hsz]
    have hnr : (resolveHints schema.ets cpF).nres = kps.effects.length := by
      simp [resolveHints, hn, helen]
    rw [← hnr]
    exact this
  -- the slicing
  obtain ⟨c', used, hcl, hsim', hwf', hlits', hkeep, hul, heffs', hslice⟩ :=
    slice_run hplat hd hR0 (fun _ => hPR) hsp
  rw [helen] at hkeep hul
  obtain ⟨r', hr', hrs, hrs', hrj, hr0⟩ := hslice req es (agrees_fixP hagree) (anc_of_hier hhier) _ hrun'
  -- the slots of the sliced run are the statuses of the kept policies
  have hstat : ∀ k (hk : k < ps.length), (ps.map fun q => IR.stat q.toExpr req es).toArray[k]! =
      IR.stat ps[k]!.toExpr req es := by
    intro k hk
    rw [getElem!_pos _ k (by simpa using hk), getElem!_pos ps k hk]
    simp
  have hkl : sp.keep.length = (keptPs ps used).length := by
    have := congrArg List.length hkeep; simpa [keptPs] using this
  have hr'eq : r' = ((keptPs ps used).map fun q => IR.stat q.toExpr req es).toArray := by
    apply Array.ext
    · simp [hrs', hkl]
    · intro j h1 h2
      have hj : j < sp.keep.length := by rw [hrs'] at h1; exact h1
      have hjk : j < (keptPs ps used).length := by rw [← hkl]; exact hj
      have e1 := hrj j hj
      rw [getElem!_pos r' j h1] at e1
      rw [e1]
      simp only [List.getElem_toArray, List.getElem_map]
      have hkv : (sp.keep.val[j]!).val < ps.length := by
        have : (sp.keep.val[j]!).val ∈ marks used ps.length := by
          rw [← hkeep]; exact List.mem_map.2 ⟨_, by rw [getElem!_pos _ j hj]; exact List.getElem_mem _, rfl⟩
        exact (mem_marks.1 this).1
      rw [hstat _ hkv]
      congr 2
      rw [← getElem!_pos (keptPs ps used) j hjk, kept_get hkeep hjk]
      rfl
  have h0 : ∀ k < ps.length, used[k]! = false → IR.stat ps[k]!.toExpr req es = 0 := by
    intro k hk hu
    have := hr0 k (by rw [helen]; exact hk) hu
    rwa [hstat k hk] at this
  -- the Rust loop on the sliced program
  have hlitsS : ∀ st rq wk : alloc.vec.Vec Std.U8,
      Decode.LitsEnv (Mem.ofVecs st rq sp.prog.lits wk) c'.lits
        (DecodeInstr.litAddrs (seedLits (resolveHints schema.ets cpF).lits).2) := by
    intro st rq wk; rw [hlits', hcl]; exact hd.lits st rq wk
  have hm : (resolveHints schema.ets cpF).instrs.size ≤ fuel.val := by
    rw [hfuel, ← hd.sim.size]
  have hFull : Authz.FullProgOK_f EI fp fuel bf rq vars ix (alloc.vec.Vec.len sp.effects)
      ((keptPs ps used).map (fun q => IR.stat q.toExpr req es)).toArray := by
    refine progRun_sliced_on hplat hwf' hsim' hlitsS hload hR EI ix hlarge hsto _ hm ?_
    rw [← hr'eq]
    have : (alloc.vec.Vec.len sp.effects).val = sp.keep.length := by
      simp only [alloc.vec.Vec.len_val]
      have := congrArg List.length heffs'; simpa using this
    rw [this]; exact hr'
  -- the effect bytes of the kept policies
  have hel' : sp.effects.length = (keptPs ps used).length := by
    have := congrArg List.length heffs'; simp at this; rw [← hkl]; exact this
  have hmax' : (keptPs ps used).length < 2^32 := by
    have : (keptPs ps used).length ≤ ps.length := by
      simp only [keptPs, List.length_map, marks]; exact (List.length_filter_le _ _).trans (by simp)
    omega
  have heff' : ∀ k (hk : k < (keptPs ps used).length),
      (sp.effects.val[k]! = authz.PERMIT ↔ (keptPs ps used)[k].effect = .permit) := by
    intro k hk
    have hkk : k < sp.keep.val.length := by rw [← hkl] at hk; exact hk
    have hkv : (sp.keep.val[k]!).val < ps.length := by
      have : (sp.keep.val[k]!).val ∈ marks used ps.length := by
        rw [← hkeep]; exact List.mem_map.2 ⟨_, by rw [getElem!_pos _ k hkk]; exact List.getElem_mem _, rfl⟩
      exact (mem_marks.1 this).1
    have e1 : sp.effects.val[k]! = kps.effects.val[(sp.keep.val[k]!).val]! := by
      rw [heffs', getElem!_pos _ k (by simpa using hkk), List.getElem_map, getElem!_pos sp.keep.val k hkk]
    have e2 : (keptPs ps used)[k] = ps[(sp.keep.val[k]!).val] := by
      rw [← getElem!_pos (keptPs ps used) k hk, kept_get hkeep hk, kp, getElem!_pos ps _ hkv]
    rw [e1, e2]
    have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
    rw [hpermit]; exact heff0 _ hkv
  refine ⟨?_, fun lx wk stack refs fields res tres permits forbids erroring => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold artifact.KIND_FULL; rfl
  exact WP.spec_mono (Authz.is_authorized_run_f EI (keptPs ps used) kps.links lx hlt hll sp.effects
    hFull hel' hmax' heff' wk stack refs fields res tres permits forbids erroring)
    (sliced_of_run hmax hkeep h0)

/-- **End to end, sliced full program.** The artifact `bytes` that
    `Cedarc.compileArtifact ps schema .full md` writes is decoded into `kps`; the main crate packed
    the fixed UIDs into a request `req0` (`MainCrateRequest`: `rq0`, `vars0`) and
    `slice_program` on the decoded program, the effect bytes, `rq0`, `vars0` and the flags `fx`
    returned `sp`; `fp` is the program the sliced set runs (`LoadSliceProg`) and the fuel is the
    number of instructions of the decoded program. With `pin.hier`, the main crate also packed the
    pinned ancestors `Pv v` of each fixed variable into `rq0` (`MainCrateSliceRequest`); for
    `SliceWith` there are none (`MainCrateSliceRequest.of_request`). For a request `req` that
    agrees with `req0` on the variables `fx` fixes, whose entities give each fixed entity exactly
    the pinned ancestors when `pin.hier` holds (`HierAgrees`), with the hypotheses of
    `EndToEnd.end_to_end` on `req`, `es` and the main crate, the kind byte is `KIND_FULL`, and `authz.is_authorized_f` on `fp`, the fuel, the
    links of `kps` (none here), the effect bytes `sp.effects`, the store and the request returns
    what `isAuthorized req es ps` decides, over all the policies of `ps`: every VM failure is
    `OutOfMemory`, and on `Ok allow` the decision, the determining policies and the erroring
    policies are Cedar's, with the policy at response index `k` read as `ps[keep[k]]`, and the
    three vectors, so read, are Cedar's lists before `Set.make`, in order.

    Main-crate facts that are choices of the arguments (design §7.4): the program is `fp` and the
    fuel `|kps.prog|`; the effect bytes are `sp.effects` and the ids `ps[keep[k]]`; `fx`, `rq0`,
    `vars0` and `pin` are those that `slice_program` got; the links are `kps.links`, which have no
    template here. -/
theorem end_to_end_sliced (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fx : slice.SliceFix} {rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {req0 : Request}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    {sp : slice.Sliced}
    (hsp : slice.slice_program kps.prog kps.effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    {fp : prog.Program} (hload : LoadSliceProg sp fp) {fuel : Std.Usize}
    (hfuel : fuel.val = kps.prog.ops.length)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive) (hagree : Agrees fx req0 req)
    (hhier : pin.hier = true → HierAgrees fx Pv req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_f Index.EI fp fuel kps.links lx sp.effects bf rq vars ix wk stack refs fields
        res tres permits forbids erroring ⦃ r =>
          SlicedAuthzPost ps sp.keep req es r ∧ SlicedOrdered ps sp.keep req es r ⦄) := by
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  exact end_to_end_sliced_on hplat hc v hv hdec hreq0 hsp hload hfuel hmem hwf hin hagree hhier hreq
    Index.EI ix (WithActions.indexEI_large ix)
    (fun li wk => IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr rq li wk)

/-! ### The per-request check -/

/-- `uid_eq` on UIDs held by two memories. -/
theorem uid_eq_corr2 (hplat : System.Platform.numBits = 64) (st rq li wk st' rq' li' wk' : alloc.vec.Vec Std.U8)
    (x1 x2 : Std.U32) (o1 o2 : Std.Usize) (ty1 eid1 ty2 eid2 : String)
    (ho1 : o1.val = x1.val % 2^30) (ho2 : o2.val = x2.val % 2^30)
    (h1 : MUidAt (Mem.ofVecs st rq li wk) (toU32 x1) ty1 eid1)
    (h2 : MUidAt (Mem.ofVecs st' rq' li' wk') (toU32 x2) ty2 eid2) :
    mem.uid_eq (segOf st rq li wk x1) o1 (segOf st' rq' li' wk' x2) o2 ⦃ b =>
      (b = true ↔ ty1 = ty2 ∧ eid1 = eid2) ⦄ := by
  have hb1 : o1.val < 2^30 := by rw [ho1]; exact Nat.mod_lt _ (by decide)
  have hb2 : o2.val < 2^30 := by rw [ho2]; exact Nat.mod_lt _ (by decide)
  apply WP.spec_mono (uid_eq_spec hplat _ _ _ _ hb1 hb2)
  intro b hb
  simp only [MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32, size_ofVecs,
    ← ho1, ← ho2, bytesAt_toBytes] at h1 h2
  obtain ⟨r1, t1, el1, e1⟩ := h1
  obtain ⟨r2, t2, el2, e2⟩ := h2
  have hk1 : uidKeyLen (segOf st rq li wk x1) o1.val =
      8 + uidTl (segOf st rq li wk x1) o1.val + uidEl (segOf st rq li wk x1) o1.val := rfl
  have hk2 : uidKeyLen (segOf st' rq' li' wk' x2) o2.val =
      8 + uidTl (segOf st' rq' li' wk' x2) o2.val + uidEl (segOf st' rq' li' wk' x2) o2.val := rfl
  have q1 := readU32_toNat_lt (toBytes (segOf st rq li wk x1)) (o1.val + 1)
  have q2 := readU32_toNat_lt (toBytes (segOf st' rq' li' wk' x2)) (o2.val + 1)
  have q3 := readU32_toNat_lt (toBytes (segOf st rq li wk x1))
    (o1.val + 5 + uidTl (segOf st rq li wk x1) o1.val)
  have q4 := readU32_toNat_lt (toBytes (segOf st' rq' li' wk' x2))
    (o2.val + 5 + uidTl (segOf st' rq' li' wk' x2) o2.val)
  simp only [uidTl, uidEl] at hk1 hk2 q3 q4
  rw [hb (by simp only [uidTl]; omega) (by simp only [uidTl]; omega)]
  simp only [uidKey]
  constructor
  · rintro ⟨_, _, _, he⟩
    apply uidKeyBytes_inj (by omega) (by omega)
    rw [← e1, ← e2, ← hk1, ← hk2, he]
  · rintro ⟨rfl, rfl⟩
    have l1 := congrArg List.length e1
    have l2 := congrArg List.length e2
    rw [List.length_map, length_take_drop _ _ _ (by omega)] at l1 l2
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hk1, hk2]
    exact map_toU8_inj (e1.trans e2.symm)

/-- A UID of a packed request is in the request segment. -/
theorem req_seg {rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32}
    (h : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a)) :
    a.val / 2^30 = 1 := by
  have h0 := h (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  simp only [OCorr, MCorr] at h0
  obtain ⟨-, h1, -⟩ := h0
  rw [size_ofVecs] at h1
  have hlt : a.val < 2^32 := by scalar_tac
  unfold segOf at h1
  split at h1
  · simp at h1
  · split at h1
    · assumption
    · split at h1 <;> simp at h1

/-- `var_matches` decides the equality of the UIDs that two packed requests hold. -/
theorem var_matches_spec (hplat : System.Platform.numBits = 64) {rq0 rq : alloc.vec.Vec Std.U8}
    {u0 u : EntityUID} {a0 a : Std.U32}
    (h0 : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID u0)) (toU32 a0))
    (h : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a)) :
    slice.var_matches rq0 a0 rq a ⦃ b => (b = true ↔ u = u0) ⦄ := by
  have hs0 := req_seg h0
  have hs := req_seg h
  have hm0 := h0 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  have hm := h (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  simp only [OCorr, MCorr] at hm0 hm
  have hseg0 : segOf (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a0 = rq0 := by
    unfold segOf; rw [hs0]; simp
  have hseg : segOf (alloc.vec.Vec.new Std.U8) rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a = rq := by
    unfold segOf; rw [hs]; simp
  have h30 : (mem.SEG_SHIFT).val = 30 := by simp [mem.SEG_SHIFT]
  unfold slice.var_matches slice.var_is_uid
  step as ⟨i, hi⟩
  have hiR : i = mem.SEG_REQUEST := by
    apply UScalar.eq_of_val_eq
    rw [hi, h30, Nat.shiftRight_eq_div_pow, hs]; simp [mem.SEG_REQUEST]
  simp only [hiR, ↓reduceIte]
  step as ⟨i1, hi1⟩
  step with tag_at_spec as ⟨i2, hi2a, hi2b⟩
  have hi2 : i2 = mem.TAG_UID := by
    apply toU8_inj
    rw [hi2a, hi1]
    have := hm.1
    rw [tag_ofVecs, hseg] at this
    rw [this]; simp [mem.TAG_UID]; rfl
  simp only [hi2, decide_true, ↓reduceIte]
  step as ⟨o0, ho0⟩
  step as ⟨o, ho⟩
  have hu := uid_eq_corr2 hplat (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8) rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a0 a o0 o _ _ _ _
    ho0 ho hm0.2 hm.2
  rw [hseg0, hseg] at hu
  apply WP.spec_mono hu
  intro b hb
  rw [hb, encName_eq_iff]
  rcases u0 with ⟨t1, e1⟩
  rcases u with ⟨t2, e2⟩
  simp only [EntityUID.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- `slice_matches` returns 0 exactly when the request agrees with the fixed one. -/
theorem slice_matches_iff (hplat : System.Platform.numBits = 64) {rq0 rq : alloc.vec.Vec Std.U8}
    {req0 req : Request} {vars0 vars : exec.Vars} (hR0 : Pack.ReqR rq0 req0 vars0)
    (hR : Pack.ReqR rq req vars) (fx : slice.SliceFix) :
    slice.slice_matches rq0 vars0 rq vars fx ⦃ r => (r = 0#u8 ↔ Agrees fx req0 req) ⦄ := by
  have sP := var_matches_spec hplat hR0.principal hR.principal
  have sA := var_matches_spec hplat hR0.action hR.action
  have sR := var_matches_spec hplat hR0.resource hR.resource
  unfold slice.slice_matches
  rcases fx with ⟨fp, fa, fr⟩
  cases fp <;> cases fa <;> cases fr <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals (repeat (first
    | (apply WP.spec_bind sP; intro b hb; split)
    | (apply WP.spec_bind sA; intro b hb; split)
    | (apply WP.spec_bind sR; intro b hb; split)))
  all_goals simp_all [Agrees]

/-- **The check is sound.** `slice_matches` returns 0 only for a request that agrees with the
    fixed one on the fixed variables. -/
theorem slice_matches_sound (hplat : System.Platform.numBits = 64) {rq0 rq : alloc.vec.Vec Std.U8}
    {req0 req : Request} {vars0 vars : exec.Vars}
    (hreq0 : EndToEnd.MainCrateRequest req0 rq0 vars0) (hreq : EndToEnd.MainCrateRequest req rq vars)
    (fx : slice.SliceFix) :
    slice.slice_matches rq0 vars0 rq vars fx ⦃ r => r = 0#u8 → Agrees fx req0 req ⦄ :=
  WP.spec_mono (slice_matches_iff hplat (EndToEnd.request_facts hplat hreq0)
    (EndToEnd.request_facts hplat hreq) fx) (fun _ h => h.1)

/-- **The check is complete.** `slice_matches` returns 0 for every request that agrees with the
    fixed one on the fixed variables. -/
theorem slice_matches_complete (hplat : System.Platform.numBits = 64) {rq0 rq : alloc.vec.Vec Std.U8}
    {req0 req : Request} {vars0 vars : exec.Vars}
    (hreq0 : EndToEnd.MainCrateRequest req0 rq0 vars0) (hreq : EndToEnd.MainCrateRequest req rq vars)
    (fx : slice.SliceFix) :
    slice.slice_matches rq0 vars0 rq vars fx ⦃ r => Agrees fx req0 req → r = 0#u8 ⦄ :=
  WP.spec_mono (slice_matches_iff hplat (EndToEnd.request_facts hplat hreq0)
    (EndToEnd.request_facts hplat hreq) fx) (fun _ h => h.2)

/-! ### The hierarchy check -/

/-- An injective map from `L` positions into an interval of length `L` reaches every position. -/
theorem pigeon {L lo : Nat} (J : Nat → Nat) (hJ : ∀ m < L, lo ≤ J m ∧ J m < lo + L)
    (hinj : ∀ m < L, ∀ m' < L, J m = J m' → m = m') :
    ∀ j, lo ≤ j → j < lo + L → ∃ m < L, J m = j := by
  intro j h1 h2
  have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range L) (t := Finset.Ico lo (lo + L))
    (fun m _ => J m)
    (fun m hm => by
      have := hJ m (Finset.mem_range.1 hm)
      exact Finset.mem_Ico.2 this)
    (fun m m' hm hm' e => hinj m (Finset.mem_range.1 hm) m' (Finset.mem_range.1 hm') e)
    (by simp) j (Finset.mem_Ico.2 ⟨h1, h2⟩)
  obtain ⟨m, hm, e⟩ := this
  exact ⟨m, Finset.mem_range.1 hm, e.symm⟩

/-- The key bytes of a UID fix the UID when they fit a `u32` length. -/
theorem ukb_inj {a b : EntityUID} (h : Index.ukb a = Index.ukb b) (hl : (Index.ukb a).length < 2^32) :
    a = b := by
  have la : (Index.ukb a).length = 4 + (utf8 (encName a.ty)).length + 4 + (utf8 a.eid).length := by
    simp [Index.ukb, uidKeyBytes, le32_length]; omega
  have lb : (Index.ukb b).length = 4 + (utf8 (encName b.ty)).length + 4 + (utf8 b.eid).length := by
    simp [Index.ukb, uidKeyBytes, le32_length]; omega
  have hlb : (Index.ukb b).length < 2^32 := h ▸ hl
  obtain ⟨e1, e2⟩ := uidKeyBytes_inj (by omega) (by omega) h
  rcases a with ⟨ta, ea⟩
  rcases b with ⟨tb, eb⟩
  simp only at e1 e2
  rw [encName_eq_iff] at e1
  subst e1 e2; rfl

/-- The key bytes of an entry of an index fit a `u32` length. -/
theorem kb_len_lt {ix : index.SortedIndex} (hix : Index.IxOK ix) {i : Nat} (hi : i < Index.N ix) :
    (Index.kb ix i).length < 2^32 := by
  rw [hix.kb_length hi]
  have := Index.toU32_lt (ix.starts.val.getD (i + 1) 0#u32)
  simp only [Index.klen, Index.st]
  omega

theorem ancs_have_loop_ps (ix : index.SortedIndex) (id : Std.U32) (rq0 : alloc.vec.Vec Std.U8)
    (pins : alloc.vec.Vec Std.U32) :
    ∀ i r, slice.ancs_have_loop ix id rq0 pins i = Result.ok r → r = true →
      ∀ m, i.val ≤ m → m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
        mem.uid_key rq0 o = Result.ok (kk, nn) ∧ index.SortedIndex.anc_find ix id rq0 kk nn = Result.ok true := by
  refine slice.ancs_have_loop.fixpoint_induct ix id rq0 pins
    (fun f => ∀ i r, f i = Result.ok r → r = true →
      ∀ m, i.val ≤ m → m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
        mem.uid_key rq0 o = Result.ok (kk, nn) ∧ index.SortedIndex.anc_find ix id rq0 kk nn = Result.ok true)
    (adm_fun _) ?_
  intro f ih i r hr hrt m him hm
  beta_reduce at hr
  try dsimp only at hr
  split at hr
  case isFalse hge => exfalso; scalar_tac
  obtain ⟨x, hx, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨-, rfl⟩ := ps_index _ _ x hx
  obtain ⟨o, ho, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨⟨kk, nn⟩, hk, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases ok_inj hr; simp at hrt
  simp only [↓reduceIte] at hr
  obtain ⟨i4, hi4, hr⟩ := bind_eq_ok.1 hr
  have e4 := add_ok hi4
  rcases Nat.eq_or_lt_of_le him with h | h
  · subst h; exact ⟨o, kk, nn, ho, hk, hb⟩
  · exact ih i4 r hr hrt m (by simp at e4; omega) hm

theorem off_val {a : Std.U32} {o : Std.Usize} (h : mem.off a = Result.ok o) : o.val = a.val % 2^30 := by
  obtain ⟨o', h1, h2⟩ := KernelProofs.off_eq a
  rw [h] at h1; cases ok_inj h1; exact h2

/-- A UID that a request segment holds at `a`: `segOf` reads `rq` at `a`. -/
theorem segOf_rq {rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32}
    (h : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (st li wk : alloc.vec.Vec Std.U8) : segOf st rq li wk a = rq := by
  unfold segOf; rw [req_seg h]; simp

/-- `uid_key` on a UID that a request segment holds. -/
theorem keyAt_rq (hplat : System.Platform.numBits = 64) {rq : alloc.vec.Vec Std.U8} {u : EntityUID}
    {a : Std.U32}
    (h : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    {o kk nn : Std.Usize} (ho : mem.off a = Result.ok o) (hk : mem.uid_key rq o = Result.ok (kk, nn)) :
    KeyAt rq kk nn u := by
  have ei : o.val = a.val % 2^30 := off_val ho
  have hs := uid_key_at (alloc.vec.Vec.new Std.U8) rq (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8) hplat a o u ei
    (h (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)).mcorr
  rw [segOf_rq h] at hs
  have := ok_of_spec hs hk
  simpa using this

/-- **`hier_var_matches` is sound.** On `true`, the entity of the UID `u` at `a` of `rq` has in
    `es` exactly the ancestors `us` that the addresses `pins` of `rq0` hold. -/
theorem hier_var_matches_ps (hplat : System.Platform.numBits = 64) {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    (hix : Index.IxOK ix) (hs : Index.IndexSem ix es ds addrs)
    {rq0 rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32} {pins : alloc.vec.Vec Std.U32}
    {us : List EntityUID}
    (hu : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (hl : pins.length = us.length)
    (hp : ∀ k (hk : k < us.length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID us[k])) (toU32 pins.val[k]!))
    (hok : PinOK rq0 pins) :
    PS (slice.hier_var_matches ix rq0 pins rq a)
      (fun b => b = true → ∀ w, w ∈ es.ancestorsOrEmpty u ↔ w ∈ us) := by
  intro b hb hbt
  unfold slice.hier_var_matches at hb
  obtain ⟨b0, -, hb⟩ := bind_eq_ok.1 hb
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases ok_inj hb; simp at hbt
  simp only [↓reduceIte] at hb
  obtain ⟨i, hi, hb⟩ := bind_eq_ok.1 hb
  obtain ⟨⟨k, n⟩, hkn, hb⟩ := bind_eq_ok.1 hb
  have hK := keyAt_rq hplat hu hi hkn
  obtain ⟨hq, hq8⟩ := Index.keyAt_bounds hK
  have hqb : Index.qb rq k n = Index.ukb u := hK.2
  obtain ⟨o, ho, hb⟩ := bind_eq_ok.1 hb
  have hE := ok_of_spec (Index.entity_spec ix hix a rq k n hq hq8) ho
  cases o with
  | none =>
    simp only at hb
    cases ok_inj hb
    have hl0 : pins.length = 0 := by
      have := congrArg UScalar.val (of_decide_eq_true hbt); simpa using this
    have hus : us = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hus
    have hf : es.find? u = none := by
      cases hf : es.find? u with
      | none => rfl
      | some d =>
        obtain ⟨j, hj, hkj, hdj⟩ := hs.complete u d hf
        rw [hE j hj (hkj.trans hqb.symm)] at hdj; cases hdj
    intro w
    simp [Entities.ancestorsOrEmpty, hf, Cedar.Data.Set.empty, Membership.mem]
  | some id =>
    simp only at hE
    obtain ⟨hid, hkid, hdat⟩ := hE
    obtain ⟨kd, hk1, hk2, hfd, -, -, hanc⟩ := hs.sound id.val hid hdat u (hkid.trans hqb)
    have hA : es.ancestorsOrEmpty u = ds[kd].ancestors := by simp [Entities.ancestorsOrEmpty, hfd]
    simp only at hb
    obtain ⟨i1, hi1, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨i2, hi2, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨lo, hlo, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨i3, hi3, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨i4, hi4, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨i5, hi5, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨hi, hhi, hb⟩ := bind_eq_ok.1 hb
    have e1 : i1.val = id.val := by rw [(ok_inj hi1).symm]; simp
    have e3 : i3.val = id.val := by rw [(ok_inj hi3).symm]; simp
    have e4 : i4.val = id.val + 1 := by have := add_ok hi4; simp at this; omega
    have e2 := ok_of_spec (Index.rd_at_spec _ _) hi2
    have e5 := ok_of_spec (Index.rd_at_spec _ _) hi5
    have elo : lo.val = Index.ast ix id.val := by
      rw [(ok_inj hlo).symm]; simp [Index.ast, e2, e1]
    have ehi : hi.val = Index.ast ix (id.val + 1) := by
      rw [(ok_inj hhi).symm]; simp [Index.ast, e5, e4]
    split at hb
    case isTrue => cases ok_inj hb; simp at hbt
    rename_i hlh
    split at hb
    case isTrue => cases ok_inj hb; simp at hbt
    obtain ⟨i7, hi7, hb⟩ := bind_eq_ok.1 hb
    obtain ⟨e7, -⟩ := sub_ok hi7
    split at hb
    case isTrue => cases ok_inj hb; simp at hbt
    rename_i hne
    have e7' : i7.val = pins.length := by simpa using hne
    have hlh' : lo.val ≤ hi.val := by
      have : ¬ lo.val > hi.val := fun h => hlh (by scalar_tac)
      omega
    have hrun : Index.ast ix (id.val + 1) = Index.ast ix id.val + us.length := by
      rw [← elo, ← ehi, ← hl]; omega
    -- each pinned UID is in the run
    have hfound : ∀ m (hm : m < us.length), ∃ j, Index.ast ix id.val ≤ j ∧
        j < Index.ast ix (id.val + 1) ∧ Index.kb ix (Index.anc ix j) = Index.ukb us[m] := by
      intro m hm
      obtain ⟨o', kk, nn, ho', hk', hf'⟩ :=
        ancs_have_loop_ps ix id rq0 pins 0#usize b hb hbt m (by simp) (by omega)
      have hK' := keyAt_rq hplat (hp m hm) ho' hk'
      obtain ⟨hq', hq8'⟩ := Index.keyAt_bounds hK'
      obtain ⟨j, j1, j2, j3⟩ := (IndexBuild.anc_find_eq hix hid hq' hq8' hf').1 rfl
      exact ⟨j, j1, j2, j3.trans hK'.2⟩
    intro w
    rw [hA]
    constructor
    · intro hw
      obtain ⟨j, j1, j2, j3⟩ := (hanc w).1 hw
      let J : Nat → Nat := fun m => if hm : m < us.length then (hfound m hm).choose else 0
      have hJ : ∀ m (hm : m < us.length), Index.ast ix id.val ≤ J m ∧
          J m < Index.ast ix (id.val + 1) ∧ Index.kb ix (Index.anc ix (J m)) = Index.ukb us[m] := by
        intro m hm
        simp only [J, hm, ↓reduceDIte]
        exact (hfound m hm).choose_spec
      have hlenj : ∀ j', Index.ast ix id.val ≤ j' → j' < Index.ast ix (id.val + 1) →
          (Index.kb ix (Index.anc ix j')).length < 2^32 := fun j' a1 a2 =>
        kb_len_lt hix (hix.ancs_ok id.val hid j' a1 a2).1
      have hinj : ∀ m < us.length, ∀ m' < us.length, J m = J m' → m = m' := by
        intro m hm m' hm' e
        have k1 := (hJ m hm).2.2
        have k2 := (hJ m' hm').2.2
        rw [e] at k1
        have hlen := hlenj (J m') (hJ m' hm').1 (hJ m' hm').2.1
        have heq : us[m] = us[m'] := ukb_inj (k1.symm.trans k2) (by rw [← k1]; exact hlen)
        by_contra hmm
        have hdiff : ∀ x y (hx : x < us.length) (hy : y < us.length), x < y → us[x] ≠ us[y] := by
          intro x y hx hy hxy
          obtain ⟨-, hdup⟩ := hok y (by omega)
          obtain ⟨o1, o2, h1, h2, h3⟩ := hdup x hxy
          have hx' := hp x hx (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
            (alloc.vec.Vec.new Std.U8)
          have hy' := hp y hy (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
            (alloc.vec.Vec.new Std.U8)
          have hu := uid_eq_mcorr hplat (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8)
            (alloc.vec.Vec.new Std.U8) _ _ o1 o2 _ _ (off_val h1) (off_val h2) hx'.mcorr hy'.mcorr
          rw [segOf_rq (hp x hx), segOf_rq (hp y hy)] at hu
          have := ok_of_spec hu h3
          intro e; rw [e] at this; simp at this
        rcases Nat.lt_or_gt_of_ne hmm with hlt | hlt
        · exact hdiff m m' hm hm' hlt heq
        · exact hdiff m' m hm' hm hlt heq.symm
      obtain ⟨m, hm, hjm⟩ := pigeon J (fun m hm => ⟨(hJ m hm).1, by rw [← hrun]; exact (hJ m hm).2.1⟩)
        hinj j j1 (by rw [← hrun]; exact j2)
      have k1 := (hJ m hm).2.2
      rw [hjm, j3] at k1
      have hw' : w = us[m] := ukb_inj k1 (by rw [← j3]; exact hlenj j j1 j2)
      rw [hw']; exact List.getElem_mem hm
    · intro hw
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
      exact (hanc _).2 (hfound m hm)

/-- `slice_hier_matches` returned 0: `hier_var_matches` returned `true` on each fixed variable. -/
theorem slice_hier_matches_zero {ix : index.SortedIndex} {rq0 rq : alloc.vec.Vec Std.U8}
    {pin : slice.Pin} {vars : exec.Vars} {fx : slice.SliceFix}
    (h : slice.slice_hier_matches ix rq0 pin rq vars fx = Result.ok 0#u8) :
    ∀ v, fixedB fx v = true →
      slice.hier_var_matches ix rq0 (pinL pin v) rq (varAddr vars v) = Result.ok true := by
  have peel : ∀ {l : alloc.vec.Vec Std.U32} {x : Std.U32} {k : Std.Result Std.U8} {c : Std.U8},
      c ≠ 0#u8 →
      (do
        let b ← slice.hier_var_matches ix rq0 l rq x
        if b = true then k else Result.ok c) = Result.ok 0#u8 →
      slice.hier_var_matches ix rq0 l rq x = Result.ok true ∧ k = Result.ok 0#u8 := by
    intro l x k c hc hk
    obtain ⟨b, hb, hk⟩ := bind_eq_ok.1 hk
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk; exact absurd (ok_inj hk) hc
    · simp only [↓reduceIte] at hk; exact ⟨hb, hk⟩
  unfold slice.slice_hier_matches at h
  rcases fx with ⟨fp, fa, fr⟩
  intro v hv
  have c1 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
  have c2 : (2#u8 : Std.U8) ≠ 0#u8 := by decide
  have c3 : (3#u8 : Std.U8) ≠ 0#u8 := by decide
  cases fp <;> cases fa <;> cases fr <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    cases v <;> simp [fixedB] at hv <;> simp only [pinL, varAddr]
  all_goals first
    | exact (peel c1 h).1
    | exact (peel c2 h).1
    | exact (peel c3 h).1
    | exact (peel c2 (peel c1 h).2).1
    | exact (peel c3 (peel c1 h).2).1
    | exact (peel c3 (peel c2 h).2).1
    | exact (peel c3 (peel c2 (peel c1 h).2).2).1

/-- **The hierarchy check is sound.** On the store `build_index` returned for transitively closed
    entities `es`, `slice_hier_matches` returns 0 only when, for each fixed variable, the entity of
    the request has in `es` exactly the pinned ancestors (`HierAgrees`). -/
theorem slice_hier_matches_sound (hplat : System.Platform.numBits = 64)
    {p : prog.Program} {effects : alloc.vec.Vec Std.U8} {sp : slice.Sliced}
    {rq0 rq : alloc.vec.Vec Std.U8} {req0 req : Request} {vars0 vars : exec.Vars}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} {fx : slice.SliceFix}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    (hreq : EndToEnd.MainCrateRequest req rq vars)
    {es : Entities} {fe : build_index.KEntities} {ix : index.SortedIndex} {ds addrs us}
    (hrel : IndexBuild.KRel fe es ds addrs us) (htr : es.Transitive)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (h : slice.slice_hier_matches ix rq0 pin rq vars fx = Result.ok 0#u8) :
    HierAgrees fx Pv req es := by
  obtain ⟨-, hPR⟩ := sliceRequest_facts hplat hreq0
  have hR := EndToEnd.request_facts hplat hreq
  obtain ⟨ixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  obtain ⟨_, _, _, _, _, _, hF⟩ := slice_program_facts hsp
  intro v a hv hva w
  obtain ⟨hl, hp⟩ := hPR v (fixed_ne_context hv)
  have hm := slice_hier_matches_zero h v hv
  have hu : ∀ st li wk : alloc.vec.Vec Std.U8,
      OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID a)) (toU32 (varAddr vars v)) := by
    cases v
    · simp only [toVar, varUid] at hva; cases hva; exact hR.principal
    · simp only [toVar, varUid] at hva; cases hva; exact hR.action
    · simp only [toVar, varUid] at hva; cases hva; exact hR.resource
    · simp [fixedB] at hv
  exact hier_var_matches_ps hplat ixok hsem hu hl hp (hF.pinok v hv) true hm rfl w

/-! ### The hierarchy check on a checked store -/

/-- The UIDs the distinct pinned addresses hold are distinct (`PinOK`). -/
theorem pins_nodup (hplat : System.Platform.numBits = 64) {rq0 : alloc.vec.Vec Std.U8}
    {pins : alloc.vec.Vec Std.U32} {us : List EntityUID}
    (hp : ∀ k (hk : k < us.length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID us[k])) (toU32 pins.val[k]!))
    (hl : pins.length = us.length) (hok : PinOK rq0 pins) : us.Nodup := by
  have hdiff : ∀ x y (hx : x < us.length) (hy : y < us.length), x < y → us[x] ≠ us[y] := by
    intro x y hx hy hxy
    obtain ⟨-, hdup⟩ := hok y (by omega)
    obtain ⟨o1, o2, h1, h2, h3⟩ := hdup x hxy
    have hx' := hp x hx (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8)
    have hy' := hp y hy (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8)
    have hu := uid_eq_mcorr hplat (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) _ _ o1 o2 _ _ (off_val h1) (off_val h2) hx'.mcorr hy'.mcorr
    rw [segOf_rq (hp x hx), segOf_rq (hp y hy)] at hu
    have := ok_of_spec hu h3
    intro e; rw [e] at this; simp at this
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact hdiff i j hi hj hij

/-- `pinned_in` returned `true`: each pinned UID is found by `key_in` in the spans `ancs`. -/
theorem pinned_in_loop_ps (bf rq0 : alloc.vec.Vec Std.U8) (pins : alloc.vec.Vec Std.U32)
    (ancs : alloc.vec.Vec schema.Span) :
    ∀ i r, actions.pinned_in_loop bf rq0 pins ancs i = Result.ok r → r = true →
      ∀ m, i.val ≤ m → m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
        mem.uid_key rq0 o = Result.ok (kk, nn) ∧ schema.key_in rq0 kk nn bf ancs = Result.ok true := by
  refine actions.pinned_in_loop.fixpoint_induct bf rq0 pins ancs
    (fun f => ∀ i r, f i = Result.ok r → r = true →
      ∀ m, i.val ≤ m → m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
        mem.uid_key rq0 o = Result.ok (kk, nn) ∧ schema.key_in rq0 kk nn bf ancs = Result.ok true)
    (adm_fun _) ?_
  intro f ih i r hr hrt m him hm
  beta_reduce at hr
  try dsimp only at hr
  split at hr
  case isFalse hge => exfalso; scalar_tac
  obtain ⟨x, hx, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨-, rfl⟩ := ps_index _ _ x hx
  obtain ⟨o, ho, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨⟨kk, nn⟩, hk, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases ok_inj hr; simp at hrt
  simp only [↓reduceIte] at hr
  obtain ⟨i4, hi4, hr⟩ := bind_eq_ok.1 hr
  have e4 := add_ok hi4
  rcases Nat.eq_or_lt_of_le him with h | h
  · subst h; exact ⟨o, kk, nn, ho, hk, hb⟩
  · exact ih i4 r hr hrt m (by simp at e4; omega) hm

/-- The ancestors of an entity depend only on its lookup. -/
theorem ancestorsOrEmpty_congr {es es' : Entities} {u : EntityUID} (h : es.find? u = es'.find? u) :
    es.ancestorsOrEmpty u = es'.ancestorsOrEmpty u := by
  unfold Entities.ancestorsOrEmpty; rw [h]

/-- An action's ancestors in a schema with an environment have no duplicate. -/
theorem action_ancestors_nodup {s : Schema} {cs : Cedarc.Schema.CompiledSchema}
    (hcs : Cedarc.Schema.compileSchema s = .ok cs) {env : TypeEnv} (henv : env ∈ s.environments)
    {a : Cedarc.Schema.ActionEntry} (ha : a ∈ cs.acts) : a.ancestors.Nodup := by
  obtain ⟨-, hanc⟩ := Cedarc.Schema.Thm.env_action_facts hcs henv ha
  have hwf := Set.make_wf a.ancestors
  rw [Set.wf_iff_sorted] at hwf
  have hpw := Cedarc.Schema.Thm.sortedBy_pairwise' hwf
  have he : (Set.make a.ancestors).elts = a.ancestors := hanc
  rw [he] at hpw
  rw [List.nodup_iff_pairwise_ne]
  exact hpw.imp (fun {x y} h e => by subst e; exact StrictLT.irreflexive (id x) h)

/-- **`var_hier_matches` is sound.** On `true`, the UID `u` at `a` of `rq` has, in the
    entities `es` of the index with the schema's actions they lack (`insertActions`), exactly the
    ancestors `us` that the addresses `pins` of `rq0` hold. An action of the schema is answered
    from the schema (its entity in `es`, if any, has the schema's ancestors: `hck`), any other
    UID from the index (`hier_var_matches_ps`). -/
theorem var_hier_matches_ps (hplat : System.Platform.numBits = 64) {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    (hix : Index.IxOK ix) (hs : Index.IndexSem ix es ds addrs)
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    (hck : Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true)
    {rq0 rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32} {pins : alloc.vec.Vec Std.U32}
    {us : List EntityUID}
    (hu : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (hl : pins.length = us.length)
    (hp : ∀ k (hk : k < us.length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID us[k])) (toU32 pins.val[k]!))
    (hok : PinOK rq0 pins) :
    PS (actions.var_hier_matches ks ix rq0 pins rq a)
      (fun b => b = true → ∀ w, w ∈ (Cedarc.Schema.insertActions cs es).ancestorsOrEmpty u ↔ w ∈ us) := by
  have hdist := SchemaCheck.acts_distinct_env hcs henv
  have hlK := hK.2.2.length_eq
  intro b hb hbt
  unfold actions.var_hier_matches at hb
  obtain ⟨i0, -, hb⟩ := bind_eq_ok.1 hb
  split at hb
  · cases ok_inj hb; simp at hbt
  obtain ⟨i1, hi1, hb⟩ := bind_eq_ok.1 hb
  obtain ⟨i2, -, hb⟩ := bind_eq_ok.1 hb
  split at hb
  · cases ok_inj hb; simp at hbt
  obtain ⟨⟨k, n⟩, hkn, hb⟩ := bind_eq_ok.1 hb
  have hK' := keyAt_rq hplat hu hi1 hkn
  obtain ⟨hq, -⟩ := Index.keyAt_bounds hK'
  have hut := WithActions.uid_ty_lt (hu (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8)).mcorr
  obtain ⟨o, ho, hb⟩ := bind_eq_ok.1 hb
  cases o with
  | none =>
    simp only at hb
    have hnone : cs.acts.find? (·.uid == u) = none := by
      apply WithActions.acts_find_none
      intro p hp hpu
      have H := SchemaComplete.find_action_sorted_true hK hO hdist hq hp
        (by rw [hpu]; exact hK'.2.symm)
      rw [ho, WP.spec_ok] at H
      obtain ⟨y, hy, -⟩ := H
      cases hy
    have hfe : (Cedarc.Schema.insertActions cs es).find? u = es.find? u := by
      rw [Cedarc.Schema.Thm.insertActions_find?, hnone]
      cases es.find? u <;> rfl
    rw [ancestorsOrEmpty_congr hfe]
    exact hier_var_matches_ps hplat hix hs hu hl hp hok b hb hbt
  | some x =>
    simp only at hb
    obtain ⟨act, hact, hkey⟩ := SchemaCheck.find_action_sorted_ok ho x rfl
    have hxl : x.val < cs.acts.length := by
      have := (List.getElem?_eq_some_iff.mp hact).1; omega
    have hxa : ks.acts.val[x.val]'(by omega) = act := (List.getElem?_eq_some_iff.mp hact).2
    have hR := (List.forall₂_iff_get.mp hK.2.2).2 x.val (by omega) hxl
    simp only [List.get_eq_getElem] at hR
    rw [hxa] at hR
    obtain ⟨-, -, hkv⟩ := SchemaCheck.key_is_ok hkey
    have huu : u = (cs.acts[x.val]).uid := by
      apply SchemaCheck.uid_of_key hut hR.1
      exact hK'.2.symm.trans (hkv.trans hR.2.1.2)
    have hfind : (Cedarc.Schema.insertActions cs es).find? u =
        some (Cedarc.Schema.actionData cs.acts[x.val]) := by
      rw [huu]
      exact Cedarc.Schema.Thm.insertActions_find?_action hcs henv hck
        (WithActions.acts_find_at hdist hxl)
    have hAnc : (Cedarc.Schema.insertActions cs es).ancestorsOrEmpty u =
        Set.make (cs.acts[x.val]).ancestors := by
      simp [Entities.ancestorsOrEmpty, hfind, Cedarc.Schema.actionData]
    rw [hAnc]
    obtain ⟨s0, hs0, hb⟩ := bind_eq_ok.1 hb
    have hs0e : s0 = act := by
      rw [alloc.vec.Vec.index_slice_index] at hs0
      simp only [alloc.vec.Vec.index_usize] at hs0
      split at hs0
      · simp at hs0
      · rename_i y hy
        cases ok_inj hs0
        have h2 := hy.symm.trans hact
        cases h2
        rfl
    rw [hs0e] at hb
    split at hb
    swap
    · cases ok_inj hb; simp at hbt
    rename_i hlen
    have hlen' : act.ancestors.length = pins.length := by
      have := congrArg UScalar.val hlen; simpa using this
    have hA := hR.2.2.1
    have hEx := hE _ (List.getElem_mem hxl)
    have hmem : ∀ m (hm : m < us.length), us[m] ∈ (cs.acts[x.val]).ancestors := by
      intro m hm
      obtain ⟨o', kk, nn, ho', hk', hf'⟩ :=
        pinned_in_loop_ps ks.bytes rq0 pins act.ancestors 0#usize b hb hbt m (by simp) (by omega)
      have hKm := keyAt_rq hplat (hp m hm) ho' hk'
      exact (ok_of_spec (WithActions.key_in_uids hA hEx hKm) hf').1 rfl
    have hnd := pins_nodup hplat hp hl hok
    have hsub : us ⊆ (cs.acts[x.val]).ancestors := by
      intro w hw
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
      exact hmem m hm
    have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le (by
      have e1 := hA.length_eq
      have e2 : act.ancestors.val.length = pins.val.length := hlen'
      have e3 : pins.val.length = us.length := hl
      omega)
    intro w
    rw [Set.mem_make]
    exact hperm.mem_iff.symm

/-- `checked_hier_matches` returned 0: `var_hier_matches` returned `true` on each fixed
    variable. -/
theorem checked_hier_matches_zero {ks : schema.KSchema} {ix : index.SortedIndex}
    {rq0 rq : alloc.vec.Vec Std.U8} {pin : slice.Pin} {vars : exec.Vars} {fx : slice.SliceFix}
    (h : actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8) :
    ∀ v, fixedB fx v = true →
      actions.var_hier_matches ks ix rq0 (pinL pin v) rq (varAddr vars v) = Result.ok true := by
  have peel : ∀ {l : alloc.vec.Vec Std.U32} {x : Std.U32} {k : Std.Result Std.U8} {c : Std.U8},
      c ≠ 0#u8 →
      (do
        let b ← actions.var_hier_matches ks ix rq0 l rq x
        if b = true then k else Result.ok c) = Result.ok 0#u8 →
      actions.var_hier_matches ks ix rq0 l rq x = Result.ok true ∧ k = Result.ok 0#u8 := by
    intro l x k c hc hk
    obtain ⟨b, hb, hk⟩ := bind_eq_ok.1 hk
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk; exact absurd (ok_inj hk) hc
    · simp only [↓reduceIte] at hk; exact ⟨hb, hk⟩
  unfold actions.checked_hier_matches at h
  rcases fx with ⟨fp, fa, fr⟩
  intro v hv
  have c1 : (1#u8 : Std.U8) ≠ 0#u8 := by decide
  have c2 : (2#u8 : Std.U8) ≠ 0#u8 := by decide
  have c3 : (3#u8 : Std.U8) ≠ 0#u8 := by decide
  cases fp <;> cases fa <;> cases fr <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    cases v <;> simp [fixedB] at hv <;> simp only [pinL, varAddr]
  all_goals first
    | exact (peel c1 h).1
    | exact (peel c2 h).1
    | exact (peel c3 h).1
    | exact (peel c2 (peel c1 h).2).1
    | exact (peel c3 (peel c1 h).2).1
    | exact (peel c3 (peel c2 h).2).1
    | exact (peel c3 (peel c2 (peel c1 h).2).2).1

/-- **The hierarchy check on a checked store is sound**, on any index that satisfies `IxOK` and
    holds `es` (`IndexSem`). With the tables `ks` decoded from the compiled schema of `cs` and
    `checkEntities` accepting `insertActions cs es`, `checked_hier_matches` returns 0 only when, for
    each fixed variable, the entity of the request has in `insertActions cs es` exactly the pinned
    ancestors (`HierAgrees`). -/
theorem checked_hier_matches_sound_sem (hplat : System.Platform.numBits = 64)
    {p : prog.Program} {effects : alloc.vec.Vec Std.U8} {sp : slice.Sliced}
    {rq0 rq : alloc.vec.Vec Std.U8} {req0 req : Request} {vars0 vars : exec.Vars}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} {fx : slice.SliceFix}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    (hreq : EndToEnd.MainCrateRequest req rq vars)
    {es : Entities} {ix : index.SortedIndex} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)}
    (hixok : Index.IxOK ix) (hsem : Index.IndexSem ix es ds addrs)
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    (hck : Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true)
    (h : actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8) :
    HierAgrees fx Pv req (Cedarc.Schema.insertActions cs es) := by
  obtain ⟨-, hPR⟩ := sliceRequest_facts hplat hreq0
  have hR := EndToEnd.request_facts hplat hreq
  obtain ⟨_, _, _, _, _, _, hF⟩ := slice_program_facts hsp
  intro v a hv hva w
  obtain ⟨hl, hp⟩ := hPR v (fixed_ne_context hv)
  have hm := checked_hier_matches_zero h v hv
  have hu : ∀ st li wk : alloc.vec.Vec Std.U8,
      OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID a)) (toU32 (varAddr vars v)) := by
    cases v
    · simp only [toVar, varUid] at hva; cases hva; exact hR.principal
    · simp only [toVar, varUid] at hva; cases hva; exact hR.action
    · simp only [toVar, varUid] at hva; cases hva; exact hR.resource
    · simp [fixedB] at hv
  exact var_hier_matches_ps hplat hixok hsem hcs henv hK hO hE hck hu hl hp (hF.pinok v hv) true hm
    rfl w

/-- **The hierarchy check on a checked store is sound.** On the index `build_index` returned for
    transitively closed entities `es`, with the tables `ks` decoded from the compiled schema of
    `cs` and `checkEntities` accepting `insertActions cs es`, `checked_hier_matches` returns 0
    only when, for each fixed variable, the entity of the request has in `insertActions cs es`
    exactly the pinned ancestors (`HierAgrees`). -/
theorem checked_hier_matches_sound (hplat : System.Platform.numBits = 64)
    {p : prog.Program} {effects : alloc.vec.Vec Std.U8} {sp : slice.Sliced}
    {rq0 rq : alloc.vec.Vec Std.U8} {req0 req : Request} {vars0 vars : exec.Vars}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} {fx : slice.SliceFix}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    (hreq : EndToEnd.MainCrateRequest req rq vars)
    {es : Entities} {fe : build_index.KEntities} {ix : index.SortedIndex} {ds addrs us}
    (hrel : IndexBuild.KRel fe es ds addrs us) (htr : es.Transitive)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    (hck : Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true)
    (h : actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8) :
    HierAgrees fx Pv req (Cedarc.Schema.insertActions cs es) := by
  obtain ⟨ixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  exact checked_hier_matches_sound_sem hplat hreq0 hsp hreq ixok hsem hcs henv hK hO hE hck h

/-! ### Completeness of the hierarchy check on a checked store

`IxOK` and `IndexSem` do not suffice for completeness: `IndexSem` relates the ancestors of an
entity to the entries of its ancestor run whose key bytes are those of a UID, and says nothing of
an entry whose key bytes are not, so a run could be longer than the ancestor set and the length
test of `hier_var_matches` would fail. `RunKeys` excludes this; every index `build_index` returns
for a `KEntities` whose parent keys are UID keys satisfies it (`build_index_runKeys`). -/

/-- `Vec::index` within bounds returns the element. -/
theorem index_ok' {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index]
  simp only [alloc.vec.Vec.index_usize]
  have h' : i.val < v.val.length := by scalar_tac
  split
  · rename_i hx
    have hx' : v.val[i.val]? = none := hx
    rw [List.getElem?_eq_none_iff] at hx'; omega
  · rename_i x hx
    have hx' : v.val[i.val]? = some x := hx
    rw [getElem!_pos v.val i.val h']
    exact congrArg Result.ok ((List.getElem?_eq_some_iff.mp hx').2).symm

/-- `ancs_have` returns `true` when `anc_find` returns `true` on every pinned UID. -/
theorem ancs_have_loop_true (ix : index.SortedIndex) (id : Std.U32) (rq0 : alloc.vec.Vec Std.U8)
    (pins : alloc.vec.Vec Std.U32)
    (hall : ∀ m, m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
      mem.uid_key rq0 o = Result.ok (kk, nn) ∧ index.SortedIndex.anc_find ix id rq0 kk nn = Result.ok true)
    (i : Std.Usize) : slice.ancs_have_loop ix id rq0 pins i = Result.ok true := by
  unfold slice.ancs_have_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < pins.length := by scalar_tac
    obtain ⟨o, kk, nn, ho, hk, hf⟩ := hall i.val hlt'
    obtain ⟨i4, hi4, e4⟩ : ∃ i4, i + 1#usize = Result.ok i4 ∧ i4.val = i.val + 1 := by
      have := of_spec (show (i + 1#usize) ⦃ z => z.val = i.val + 1 ⦄ by step*)
      exact this
    simp only [index_ok' pins i hlt', ho, hk, bind_ok, hi4]
    show (do
      let b ← index.SortedIndex.anc_find ix id rq0 kk nn
      if b = true then slice.ancs_have_loop ix id rq0 pins i4 else Result.ok false) = Result.ok true
    rw [hf]; simp only [bind_ok, ↓reduceIte]
    exact ancs_have_loop_true ix id rq0 pins hall i4
  · rfl
termination_by pins.length - i.val
decreasing_by scalar_tac

/-- `pinned_in` returns `true` when `key_in` returns `true` on every pinned UID. -/
theorem pinned_in_loop_true (bf rq0 : alloc.vec.Vec Std.U8) (pins : alloc.vec.Vec Std.U32)
    (ancs : alloc.vec.Vec schema.Span)
    (hall : ∀ m, m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
      mem.uid_key rq0 o = Result.ok (kk, nn) ∧ schema.key_in rq0 kk nn bf ancs = Result.ok true)
    (i : Std.Usize) : actions.pinned_in_loop bf rq0 pins ancs i = Result.ok true := by
  unfold actions.pinned_in_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < pins.length := by scalar_tac
    obtain ⟨o, kk, nn, ho, hk, hf⟩ := hall i.val hlt'
    obtain ⟨i4, hi4, e4⟩ : ∃ i4, i + 1#usize = Result.ok i4 ∧ i4.val = i.val + 1 := by
      have := of_spec (show (i + 1#usize) ⦃ z => z.val = i.val + 1 ⦄ by step*)
      exact this
    simp only [index_ok' pins i hlt', ho, hk, bind_ok, hi4]
    show (do
      let b ← schema.key_in rq0 kk nn bf ancs
      if b = true then actions.pinned_in_loop bf rq0 pins ancs i4 else Result.ok false) = Result.ok true
    rw [hf]; simp only [bind_ok, ↓reduceIte]
    exact pinned_in_loop_true bf rq0 pins ancs hall i4
  · rfl
termination_by pins.length - i.val
decreasing_by scalar_tac


/-- Every entry of the ancestor run of an entry with data of `ix` has the key bytes of some UID
    (the field `run` of `IndexReach.IndexKeyed`). -/
def RunKeys (ix : index.SortedIndex) : Prop :=
  ∀ i < Index.N ix, Index.hasData ix i = true → ∀ j, Index.ast ix i ≤ j → j < Index.ast ix (i + 1) →
    ∃ u, Index.kb ix (Index.anc ix j) = Index.ukb u

open KernelProofs.Index KernelProofs.IndexBuild in
/-- On a `KEntities` whose parent items have the key bytes of UIDs, the index `build_index`
    returns satisfies `RunKeys`. -/
theorem build_index_runKeys {fe : build_index.KEntities} {ix : index.SortedIndex}
    (h : build_index.build_index fe = Result.ok (.Ok ix))
    (hpar : ∀ k < fe.attrs.length, ∀ t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) →
      ∃ u, ib fe.buf fe.off t = ukb u) : RunKeys ix := by
  obtain ⟨ks, ent, item_id, F⟩ := build_index_ok h
  have hib : ∀ t, ib ks.buf ks.off t = ib fe.buf fe.off t := by intro t; rw [F.buf, F.off]
  let Gd : Nat → Nat → Prop := fun _ x => ∃ u, kb ix x = ukb u
  have h1 : H1 Gd item_id fe.pst fe.attrs.length := by
    intro e he t ht1 ht2
    obtain ⟨-, -, hkb, -⟩ := F.pars e he t ht1 ht2
    obtain ⟨u, hu⟩ := hpar e he t ht1 ht2
    exact ⟨u, hkb.trans ((hib t).trans hu)⟩
  have h2 : H2 Gd ent item_id fe.pst fe.attrs.length := by
    intro e he p hp _ hpe t ht1 ht2
    obtain ⟨-, -, hkb, -⟩ := F.pars _ hpe t ht1 ht2
    obtain ⟨u, hu⟩ := hpar _ hpe t ht1 ht2
    exact ⟨u, hkb.trans ((hib t).trans hu)⟩
  intro i hi _ j hj1 hj2
  exact (F.runs Gd h1 h2 i hi j hj1 hj2).2.2

/-- On a `KEntities` that holds Cedar entities (`KRel`), the index `build_index` returns
    satisfies `RunKeys`. -/
theorem build_index_runKeys_of_rel {fe : build_index.KEntities} {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    (h : build_index.build_index fe = Result.ok (.Ok ix)) (hrel : IndexBuild.KRel fe es ds addrs us) :
    RunKeys ix :=
  build_index_runKeys h fun k hk t ht1 ht2 => by
    obtain ⟨u, -, hu⟩ := hrel.par_anc k hk t ht1 ht2
    exact ⟨u, hu⟩

/-- An ancestor run of an index satisfying `IxOK` and `RunKeys` has as many entries as the
    UIDs without repetition whose key bytes are its keys. -/
theorem run_count {ix : index.SortedIndex} (hix : Index.IxOK ix) (hrk : RunKeys ix) {i : Nat}
    (hi : i < Index.N ix) (hd : Index.hasData ix i = true) {us : List EntityUID} (hnd : us.Nodup)
    (hrun : ∀ w, w ∈ us ↔ ∃ j, Index.ast ix i ≤ j ∧ j < Index.ast ix (i + 1) ∧
      Index.kb ix (Index.anc ix j) = Index.ukb w) :
    Index.ast ix (i + 1) = Index.ast ix i + us.length := by
  have hle := hix.ast_mono i hi
  let lo := Index.ast ix i
  let L := Index.ast ix (i + 1) - lo
  have hk : ∀ m, m < L → ∃ u, Index.kb ix (Index.anc ix (lo + m)) = Index.ukb u := fun m hm =>
    hrk i hi hd (lo + m) (by omega) (by omega)
  let f : Nat → EntityUID := fun m => if hm : m < L then (hk m hm).choose else default
  have hf : ∀ m (hm : m < L), Index.kb ix (Index.anc ix (lo + m)) = Index.ukb (f m) := by
    intro m hm; simp only [f, hm, ↓reduceDIte]; exact (hk m hm).choose_spec
  have hanc : ∀ m, m < L → Index.anc ix (lo + m) < Index.N ix := fun m hm =>
    (hix.ancs_ok i hi (lo + m) (by omega) (by omega)).1
  have hinj : ∀ m < L, ∀ m' < L, f m = f m' → m = m' := by
    intro m hm m' hm' e
    have e1 : Index.kb ix (Index.anc ix (lo + m)) = Index.kb ix (Index.anc ix (lo + m')) := by
      rw [hf m hm, hf m' hm', e]
    have e2 := IndexBuild.kb_inj hix (hanc m hm) (hanc m' hm') e1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd e2 (Nat.ne_of_lt (hix.anc_lt_of_lt hi (by omega) (by omega) (by omega)))
    · exact absurd e2.symm (Nat.ne_of_lt (hix.anc_lt_of_lt hi (by omega) (by omega) (by omega)))
  let l := (List.range L).map f
  have hlnd : l.Nodup := by
    refine List.Nodup.map_on (fun m hm m' hm' e => ?_) List.nodup_range
    exact hinj m (List.mem_range.1 hm) m' (List.mem_range.1 hm') e
  have hmem : ∀ w, w ∈ l ↔ w ∈ us := by
    intro w
    constructor
    · intro hw
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw
      have hm' := List.mem_range.1 hm
      exact (hrun _).2 ⟨lo + m, by omega, by omega, hf m hm'⟩
    · intro hw
      obtain ⟨j, j1, j2, j3⟩ := (hrun w).1 hw
      have hm : j - lo < L := by omega
      have e := hf (j - lo) hm
      rw [show lo + (j - lo) = j by omega, j3] at e
      have hw' : w = f (j - lo) :=
        IndexBuild.ukb_inj (by rw [← e, ← j3]; exact IndexBuild.kb_length_lt ix _) e
      rw [hw']
      exact List.mem_map.2 ⟨j - lo, List.mem_range.2 hm, rfl⟩
  have hp := (List.perm_ext_iff_of_nodup hlnd hnd).2 hmem
  have := hp.length_eq
  simp only [l, List.length_map, List.length_range] at this
  omega

/-- `var_is_uid` returns `true` on the address of a UID of a request segment. -/
theorem var_is_uid_true {rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32}
    (h : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a)) :
    slice.var_is_uid rq a = Result.ok true := by
  have hs := req_seg h
  have hm := h (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  simp only [OCorr, MCorr] at hm
  have hseg := segOf_rq h (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  have h30 : (mem.SEG_SHIFT).val = 30 := by simp [mem.SEG_SHIFT]
  have hw : slice.var_is_uid rq a ⦃ b => b = true ⦄ := by
    unfold slice.var_is_uid
    step as ⟨i, hi⟩
    have hiR : i = mem.SEG_REQUEST := by
      apply UScalar.eq_of_val_eq
      rw [hi, h30, Nat.shiftRight_eq_div_pow, hs]; simp [mem.SEG_REQUEST]
    simp only [hiR, ↓reduceIte]
    step as ⟨i1, hi1⟩
    step with tag_at_spec as ⟨i2, hi2a, hi2b⟩
    have hi2 : i2 = mem.TAG_UID := by
      apply toU8_inj
      rw [hi2a, hi1]
      have := hm.1
      rw [tag_ofVecs, hseg] at this
      rw [this]; simp [mem.TAG_UID]; rfl
    simp [hi2]
  obtain ⟨b, hb, rfl⟩ := of_spec hw
  exact hb


/-- The pinned UIDs `us` at the addresses `pins` of `rq0`: `off` and `uid_key` return, and the
    key bytes are those of `us[m]`. -/
theorem pin_keys (hplat : System.Platform.numBits = 64) {rq0 : alloc.vec.Vec Std.U8}
    {pins : alloc.vec.Vec Std.U32} {us : List EntityUID}
    (hp : ∀ k (hk : k < us.length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID us[k])) (toU32 pins.val[k]!))
    (m : Nat) (hm : m < us.length) :
    ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧ mem.uid_key rq0 o = Result.ok (kk, nn) ∧
      KeyAt rq0 kk nn us[m] := by
  obtain ⟨o, ho, hov⟩ := KernelProofs.off_eq pins.val[m]!
  have hsk := uid_key_at (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8) hplat _ o us[m] hov
    (hp m hm (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)).mcorr
  rw [segOf_rq (hp m hm)] at hsk
  obtain ⟨⟨kk, nn⟩, hkn, -⟩ := of_spec hsk
  exact ⟨o, kk, nn, ho, hkn, keyAt_rq hplat (hp m hm) ho hkn⟩

/-- **`hier_var_matches` is complete.** On an index satisfying `IxOK` and `RunKeys` that holds
    `es`, if the entity of the UID `u` at `a` of `rq` has in `es` exactly the ancestors `us` that
    the distinct addresses `pins` of `rq0` hold, `hier_var_matches` returns `true`. -/
theorem hier_var_matches_complete (hplat : System.Platform.numBits = 64) {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    (hix : Index.IxOK ix) (hs : Index.IndexSem ix es ds addrs) (hrk : RunKeys ix)
    {rq0 rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32} {pins : alloc.vec.Vec Std.U32}
    {us : List EntityUID}
    (hu : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (hl : pins.length = us.length)
    (hp : ∀ k (hk : k < us.length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID us[k])) (toU32 pins.val[k]!))
    (hok : PinOK rq0 pins) (hanc : ∀ w, w ∈ es.ancestorsOrEmpty u ↔ w ∈ us) :
    slice.hier_var_matches ix rq0 pins rq a = Result.ok true := by
  have hnd := pins_nodup hplat hp hl hok
  have hw : slice.hier_var_matches ix rq0 pins rq a ⦃ b => b = true ⦄ := by
    unfold slice.hier_var_matches
    rw [var_is_uid_true hu]
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := KernelProofs.off_eq a
    rw [hi]; simp only [bind_ok]
    have hsk := uid_key_at (alloc.vec.Vec.new Std.U8) rq (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) hplat a i u hiv
      (hu (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)).mcorr
    rw [segOf_rq hu] at hsk
    step with hsk as ⟨k, n, hK⟩
    obtain ⟨hq, hq8⟩ := Index.keyAt_bounds hK
    have hqb : Index.qb rq k n = Index.ukb u := hK.2
    obtain ⟨o, ho, hE⟩ := of_spec (Index.entity_spec ix hix a rq k n hq hq8)
    rw [ho]; simp only [bind_ok]
    cases o with
    | none =>
      have hf : es.find? u = none := by
        cases hf : es.find? u with
        | none => rfl
        | some d =>
          obtain ⟨j, hj, hkj, hdj⟩ := hs.complete u d hf
          rw [hE j hj (hkj.trans hqb.symm)] at hdj; cases hdj
      have hus : us = [] := by
        cases us with
        | nil => rfl
        | cons w _ =>
          exfalso
          have := (hanc w).2 List.mem_cons_self
          simp [Entities.ancestorsOrEmpty, hf, Cedar.Data.Set.empty, Membership.mem] at this
          cases this
      subst hus
      simp only [WP.spec_ok]
      have : pins.len = 0#usize := by
        apply UScalar.eq_of_val_eq; simpa using hl
      simp [this]
    | some id =>
      obtain ⟨hid, hkid, hdat⟩ := hE
      obtain ⟨kd, hk1, hk2, hfd, -, -, hrun⟩ := hs.sound id.val hid hdat u (hkid.trans hqb)
      have hA : es.ancestorsOrEmpty u = ds[kd].ancestors := by simp [Entities.ancestorsOrEmpty, hfd]
      have hrun' : ∀ w, w ∈ us ↔ ∃ j, Index.ast ix id.val ≤ j ∧ j < Index.ast ix (id.val + 1) ∧
          Index.kb ix (Index.anc ix j) = Index.ukb w := by
        intro w; rw [← hanc w, hA]; exact hrun w
      have hcnt := run_count hix hrk hid hdat hnd hrun'
      have hmono := hix.ast_mono id.val hid
      have hend := hix.run_in hid
      have hall : ∀ m, m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
          mem.uid_key rq0 o = Result.ok (kk, nn) ∧
          index.SortedIndex.anc_find ix id rq0 kk nn = Result.ok true := by
        intro m hm
        obtain ⟨o, kk, nn, ho, hkn, hKm⟩ := pin_keys hplat hp m (by omega)
        obtain ⟨hq', hq8'⟩ := Index.keyAt_bounds hKm
        obtain ⟨b, hb, -⟩ := of_spec (Index.is_ancestor_spec ix hix id hid rq0 kk nn hq' hq8')
        have hb' : index.SortedIndex.anc_find ix id rq0 kk nn = Result.ok b := hb
        refine ⟨o, kk, nn, ho, hkn, ?_⟩
        rw [hb']
        congr 1
        apply (IndexBuild.anc_find_eq hix hid hq' hq8' hb').2
        obtain ⟨j, j1, j2, j3⟩ := (hrun' _).1 (List.getElem_mem (by omega : m < us.length))
        exact ⟨j, j1, j2, j3.trans hKm.2.symm⟩
      simp only
      step*
      all_goals
        have e4 : i4.val = id.val + 1 := by simp [i4_post, i3_post]
        have elo : lo.val = Index.ast ix id.val := by simp [Index.ast, lo_post, i2_post, i1_post]
        have ehi : hi.val = Index.ast ix (id.val + 1) := by simp [Index.ast, hi_post, i5_post, e4]
      all_goals first
        | (unfold slice.ancs_have; rw [ancs_have_loop_true ix id rq0 pins hall]; simp)
        | (exfalso; rename_i h; simp only [bne_iff_ne, ne_eq] at h; apply h
           apply UScalar.eq_of_val_eq; simp; omega)
        | (exfalso; scalar_tac)
  obtain ⟨b, hb, rfl⟩ := of_spec hw
  exact hb

/-- **`var_hier_matches` is complete.** On an index satisfying `IxOK` and `RunKeys` that holds
    `es`, with the tables `ks` of the compiled schema `cs` and `checkEntities` accepting
    `insertActions cs es`: if the UID `u` at `a` of `rq` has in `insertActions cs es` exactly the
    ancestors `us` that the distinct addresses `pins` of `rq0` hold, `var_hier_matches` returns
    `true`. For an action of the schema the ancestor list of the schema has no repeated UID
    (`action_ancestors_nodup`), so it has as many entries as `us`; any other UID is answered by
    `hier_var_matches_complete`. -/
theorem var_hier_matches_complete (hplat : System.Platform.numBits = 64) {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    (hix : Index.IxOK ix) (hs : Index.IndexSem ix es ds addrs) (hrk : RunKeys ix)
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    (hck : Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true)
    {rq0 rq : alloc.vec.Vec Std.U8} {u : EntityUID} {a : Std.U32} {pins : alloc.vec.Vec Std.U32}
    {us : List EntityUID}
    (hu : ∀ st li wk : alloc.vec.Vec Std.U8, OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (hl : pins.length = us.length)
    (hp : ∀ k (hk : k < us.length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID us[k])) (toU32 pins.val[k]!))
    (hok : PinOK rq0 pins)
    (hanc : ∀ w, w ∈ (Cedarc.Schema.insertActions cs es).ancestorsOrEmpty u ↔ w ∈ us) :
    actions.var_hier_matches ks ix rq0 pins rq a = Result.ok true := by
  have hdist := SchemaCheck.acts_distinct_env hcs henv
  have hlK := hK.2.2.length_eq
  have hnd := pins_nodup hplat hp hl hok
  have hsg := req_seg hu
  have hm0 := hu (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  simp only [OCorr, MCorr] at hm0
  have hseg := segOf_rq hu (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  have h30 : (mem.SEG_SHIFT).val = 30 := by simp [mem.SEG_SHIFT]
  have hut := WithActions.uid_ty_lt (hu (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8)).mcorr
  have hw : actions.var_hier_matches ks ix rq0 pins rq a ⦃ b => b = true ⦄ := by
    unfold actions.var_hier_matches
    step as ⟨i0, hi0⟩
    have hiR : i0 = mem.SEG_REQUEST := by
      apply UScalar.eq_of_val_eq
      rw [hi0, h30, Nat.shiftRight_eq_div_pow, hsg]; simp [mem.SEG_REQUEST]
    simp only [hiR, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨i1, hi1⟩
    step with tag_at_spec as ⟨i2, hi2a, hi2b⟩
    have hi2 : i2 = mem.TAG_UID := by
      apply toU8_inj
      rw [hi2a, hi1]
      have := hm0.1
      rw [tag_ofVecs, hseg] at this
      rw [this]; simp [mem.TAG_UID]; rfl
    simp only [hi2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsk := uid_key_at (alloc.vec.Vec.new Std.U8) rq (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) hplat a i1 u hi1 hm0
    rw [segOf_rq hu] at hsk
    step with hsk as ⟨k, n, hK'⟩
    obtain ⟨hq, hq8⟩ := Index.keyAt_bounds hK'
    obtain ⟨o, ho, -⟩ := of_spec (WithActions.find_action_sorted_total hK hq)
    rw [ho]; simp only [bind_ok]
    cases o with
    | none =>
      have hnone : cs.acts.find? (·.uid == u) = none := by
        apply WithActions.acts_find_none
        intro p hp hpu
        have H := SchemaComplete.find_action_sorted_true hK hO hdist hq hp
          (by rw [hpu]; exact hK'.2.symm)
        rw [ho, WP.spec_ok] at H
        obtain ⟨y, hy, -⟩ := H
        cases hy
      have hfe : (Cedarc.Schema.insertActions cs es).find? u = es.find? u := by
        rw [Cedarc.Schema.Thm.insertActions_find?, hnone]
        cases es.find? u <;> rfl
      simp only
      rw [hier_var_matches_complete hplat hix hs hrk hu hl hp hok
        (fun w => by rw [← ancestorsOrEmpty_congr hfe]; exact hanc w)]
      simp
    | some x =>
      obtain ⟨act, hact, hkey⟩ := SchemaCheck.find_action_sorted_ok ho x rfl
      have hxl : x.val < cs.acts.length := by
        have := (List.getElem?_eq_some_iff.mp hact).1; omega
      have hxa : ks.acts.val[x.val]'(by omega) = act := (List.getElem?_eq_some_iff.mp hact).2
      have hR := (List.forall₂_iff_get.mp hK.2.2).2 x.val (by omega) hxl
      simp only [List.get_eq_getElem] at hR
      rw [hxa] at hR
      obtain ⟨-, -, hkv⟩ := SchemaCheck.key_is_ok hkey
      have huu : u = (cs.acts[x.val]).uid := by
        apply SchemaCheck.uid_of_key hut hR.1
        exact hK'.2.symm.trans (hkv.trans hR.2.1.2)
      have hfind : (Cedarc.Schema.insertActions cs es).find? u =
          some (Cedarc.Schema.actionData cs.acts[x.val]) := by
        rw [huu]
        exact Cedarc.Schema.Thm.insertActions_find?_action hcs henv hck
          (WithActions.acts_find_at hdist hxl)
      have hAnc : (Cedarc.Schema.insertActions cs es).ancestorsOrEmpty u =
          Set.make (cs.acts[x.val]).ancestors := by
        simp [Entities.ancestorsOrEmpty, hfind, Cedarc.Schema.actionData]
      have hanc' : ∀ w, w ∈ (cs.acts[x.val]).ancestors ↔ w ∈ us := by
        intro w; rw [← Set.mem_make, ← hAnc]; exact hanc w
      have hA := hR.2.2.1
      have hEx := hE _ (List.getElem_mem hxl)
      have hnd2 := action_ancestors_nodup hcs henv (List.getElem_mem hxl)
      have hperm := (List.perm_ext_iff_of_nodup hnd2 hnd).2 hanc'
      have hlen : act.ancestors.val.length = pins.val.length := by
        have e1 := hA.length_eq
        have e2 := hperm.length_eq
        have e3 : pins.val.length = us.length := hl
        omega
      have hall : ∀ m, m < pins.length → ∃ o kk nn, mem.off pins.val[m]! = Result.ok o ∧
          mem.uid_key rq0 o = Result.ok (kk, nn) ∧
          schema.key_in rq0 kk nn ks.bytes act.ancestors = Result.ok true := by
        intro m hm
        obtain ⟨o, kk, nn, ho', hkn, hKm⟩ := pin_keys hplat hp m (by omega)
        obtain ⟨b, hb, hbm⟩ := of_spec (WithActions.key_in_uids hA hEx hKm)
        refine ⟨o, kk, nn, ho', hkn, ?_⟩
        rw [hb, hbm.2 ((hanc' _).2 (List.getElem_mem (by omega)))]
      simp only
      step as ⟨s0, hs0⟩
      have hs0e : s0 = act := by
        simpa [hxa] using hs0
      subst hs0e
      split
      · unfold actions.pinned_in
        rw [pinned_in_loop_true ks.bytes rq0 pins s0.ancestors hall]
        simp
      · rename_i h
        exfalso; apply h
        apply UScalar.eq_of_val_eq; simp; omega
  obtain ⟨b, hb, rfl⟩ := of_spec hw
  exact hb

/-- `checked_hier_matches` returns 0 when `var_hier_matches` returns `true` on each fixed
    variable (the converse of `checked_hier_matches_zero`). -/
theorem checked_hier_matches_of_true {ks : schema.KSchema} {ix : index.SortedIndex}
    {rq0 rq : alloc.vec.Vec Std.U8} {pin : slice.Pin} {vars : exec.Vars} {fx : slice.SliceFix}
    (h : ∀ v, fixedB fx v = true →
      actions.var_hier_matches ks ix rq0 (pinL pin v) rq (varAddr vars v) = Result.ok true) :
    actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8 := by
  unfold actions.checked_hier_matches
  rcases fx with ⟨fp, fa, fr⟩
  have hP := h .Principal
  have hA := h .Action
  have hR := h .Resource
  simp only [fixedB, pinL, varAddr] at hP hA hR
  cases fp <;> cases fa <;> cases fr <;> simp_all

/-- **The hierarchy check on a checked store is complete**, on any index that satisfies `IxOK`
    and `RunKeys` and holds `es` (`IndexSem`). With the tables `ks` decoded from the compiled
    schema of `cs` and `checkEntities` accepting `insertActions cs es`, if, for each fixed
    variable, the entity of the request has in `insertActions cs es` exactly the pinned
    ancestors (`HierAgrees`), `checked_hier_matches` returns 0. -/
theorem checked_hier_matches_complete (hplat : System.Platform.numBits = 64)
    {p : prog.Program} {effects : alloc.vec.Vec Std.U8} {sp : slice.Sliced}
    {rq0 rq : alloc.vec.Vec Std.U8} {req0 req : Request} {vars0 vars : exec.Vars}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} {fx : slice.SliceFix}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    (hreq : EndToEnd.MainCrateRequest req rq vars)
    {es : Entities} {ix : index.SortedIndex} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)}
    (hixok : Index.IxOK ix) (hsem : Index.IndexSem ix es ds addrs) (hrk : RunKeys ix)
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    (hck : Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true)
    (h : HierAgrees fx Pv req (Cedarc.Schema.insertActions cs es)) :
    actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8 := by
  obtain ⟨-, hPR⟩ := sliceRequest_facts hplat hreq0
  have hR := EndToEnd.request_facts hplat hreq
  obtain ⟨_, _, _, _, _, _, hF⟩ := slice_program_facts hsp
  apply checked_hier_matches_of_true
  intro v hv
  obtain ⟨hl, hp⟩ := hPR v (fixed_ne_context hv)
  cases v
  · exact var_hier_matches_complete hplat hixok hsem hrk hcs henv hK hO hE hck hR.principal hl hp
      (hF.pinok _ hv) (h .Principal req.principal hv rfl)
  · exact var_hier_matches_complete hplat hixok hsem hrk hcs henv hK hO hE hck hR.action hl hp
      (hF.pinok _ hv) (h .Action req.action hv rfl)
  · exact var_hier_matches_complete hplat hixok hsem hrk hcs henv hK hO hE hck hR.resource hl hp
      (hF.pinok _ hv) (h .Resource req.resource hv rfl)
  · simp [fixedB] at hv

/-- **The hierarchy check on a checked store is complete**, on the index `build_index` returned
    for transitively closed entities `es` (the hypotheses of `checked_hier_matches_sound`): if, for
    each fixed variable, the entity of the request has in `insertActions cs es` exactly the
    pinned ancestors (`HierAgrees`), `checked_hier_matches` returns 0. -/
theorem checked_hier_matches_complete_build (hplat : System.Platform.numBits = 64)
    {p : prog.Program} {effects : alloc.vec.Vec Std.U8} {sp : slice.Sliced}
    {rq0 rq : alloc.vec.Vec Std.U8} {req0 req : Request} {vars0 vars : exec.Vars}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} {fx : slice.SliceFix}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    (hreq : EndToEnd.MainCrateRequest req rq vars)
    {es : Entities} {fe : build_index.KEntities} {ix : index.SortedIndex} {ds addrs us}
    (hrel : IndexBuild.KRel fe es ds addrs us) (htr : es.Transitive)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    (hck : Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true)
    (h : HierAgrees fx Pv req (Cedarc.Schema.insertActions cs es)) :
    actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8 := by
  obtain ⟨ixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  exact checked_hier_matches_complete hplat hreq0 hsp hreq ixok hsem
    (build_index_runKeys_of_rel hix hrel) hcs henv hK hO hE hck h

/-- **The hierarchy check on a checked store is complete, on the loaded store.** Let `es` be
    canonical, well-formed and transitively closed entities with well-formed ancestor sets,
    packed into `bf` and indexed into `ix0` (`MainCrateStore`, `build_index`), and let
    `add_parent_actions ks bf ix0` return the index `ix` and the buffer `bf'`, with `ks` the
    tables of `cs`, and `check_entities` return `true` on `bf'` and `ix`. If, for each fixed
    variable, the entity of the request has in `addActions cs es` exactly the pinned ancestors
    (`HierAgrees`), `checked_hier_matches` returns 0 on `ix`. The hypothesis `RunKeys` of
    `checked_hier_matches_complete` holds for `ix` by `add_parent_actions_storeR`. -/
theorem checked_hier_matches_complete_loaded (hplat : System.Platform.numBits = 64)
    {p : prog.Program} {effects : alloc.vec.Vec Std.U8} {sp : slice.Sliced}
    {rq0 rq : alloc.vec.Vec Std.U8} {req0 req : Request} {vars0 vars : exec.Vars}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} {fx : slice.SliceFix}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    (hreq : EndToEnd.MainCrateRequest req rq vars)
    {s : Schema} {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema s = .ok cs)
    {env : TypeEnv} (henv : env ∈ s.environments) {ks : schema.KSchema}
    (hK : SchemaCheck.KSR ks cs) (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {es : Entities} (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Cedar.Data.Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities} {ix0 : index.SortedIndex}
    (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    (h : HierAgrees fx Pv req (Cedarc.Schema.addActions cs es)) :
    actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8 := by
  obtain ⟨es1, -, -, -, -, -, ixok, ⟨ds1, addrs1, hsem⟩, -, -, -, hck, heq⟩ :=
    CheckedEndToEnd.loaded_store hplat hcs henv hK hO hE hcan hwf hanc htr hstore hix0 hadd hce
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hk⟩ :=
    ParentActions.add_parent_actions_storeR hplat hK hO (SchemaCheck.acts_distinct_env hcs henv) hE
      hstore hix0 hwf htr hanc hadd
  rw [← heq] at h
  exact checked_hier_matches_complete hplat hreq0 hsp hreq ixok hsem
    (fun i hi hd j h1 h2 => hk.run i hi hd j h1 h2) hcs henv hK hO hE hck h

/-! ### Checked -/

/-- **End to end, sliced, checked.** `end_to_end_sliced` with, in place of
    `env ∈ sch.environments`, `InstanceOfWellFormedEnvironment req es env`, `Agrees` and
    `HierAgrees`: the compiled schema decoded into `ks`, `check_request` and `check_entities`
    returning `true` (as in `CheckedEndToEnd.end_to_end_checked`), `slice_matches` returning 0 on
    the packed fixed request and the packed request, and, with `pin.hier`,
    `checked_hier_matches` returning 0 on the schema's tables and the store's index
    (`checked_hier_matches_sound`). The theorem does not say in which order the main crate runs
    the checks; it holds when all of them pass. The run is on the checked store (`WithActions`
    over the index, as in `CheckedEndToEnd.end_to_end_checked`), the response Cedar's on
    `insertActions cs es`. -/
theorem end_to_end_sliced_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fx : slice.SliceFix} {rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {req0 : Request}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    {sp : slice.Sliced}
    (hsp : slice.slice_program kps.prog kps.effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    {fp : prog.Program} (hload : LoadSliceProg sp fp) {fuel : Std.Usize}
    (hfuel : fuel.val = kps.prog.ops.length)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    (hmatch : slice.slice_matches rq0 vars0 rq vars fx = Result.ok 0#u8)
    (hmatchH : pin.hier = true →
      actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_f (WithActions.WAI Index.EI) fp fuel kps.links lx sp.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields
        res tres permits forbids erroring ⦃ r =>
          SlicedAuthzPost ps sp.keep req (Cedarc.Schema.insertActions cs es) r ∧ SlicedOrdered ps sp.keep req (Cedarc.Schema.insertActions cs es) r ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := CheckedEndToEnd.checked_facts hplat hsc sv hsv hsdec
    hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  have hagree : Agrees fx req0 req :=
    ok_of_spec (slice_matches_iff hplat (sliceRequest_facts hplat hreq0).1 hR fx) hmatch |>.1 rfl
  have hhier : pin.hier = true → HierAgrees fx Pv req (Cedarc.Schema.insertActions cs es) := by
    intro hh
    obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
    rw [hcs] at hcs'
    cases hcs'
    obtain ⟨ixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
    have hs0 : (0#u32 : Std.U32).val < 4 := by decide
    obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs0 hpk hargs
    have hck := SchemaCheck.check_entities_sound hplat hcs hK ixok hsem hall hin.2.1 hin.2.2 hanc
      hmem hce
    exact checked_hier_matches_sound hplat hreq0 hsp hreq hrel htr hix hcs hmem hK hO hE hck
      (hmatchH hh)
  exact end_to_end_sliced_on hplat hc v hv hdec hreq0 hsp hload hfuel hmem hwf hin' hagree hhier hreq
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩
    (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- **End to end, sliced, checked, from the loaded store.** As `end_to_end_sliced_checked`, on
    the store `add_parent_actions` returns (as in `CheckedEndToEnd.end_to_end_checked_loaded`):
    `check_entities` and `checked_hier_matches` run on the index `ix` it returns, and the
    response is Cedar's on `addActions cs es`. The hierarchy check is proved sound on that index
    by `checked_hier_matches_sound_sem`. -/
theorem end_to_end_sliced_checked_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fx : slice.SliceFix} {rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {req0 : Request}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    {sp : slice.Sliced}
    (hsp : slice.slice_program kps.prog kps.effects rq0 vars0 pin fx = Result.ok (.Ok sp))
    {fp : prog.Program} (hload : LoadSliceProg sp fp) {fuel : Std.Usize}
    (hfuel : fuel.val = kps.prog.ops.length)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    (hmatch : slice.slice_matches rq0 vars0 rq vars fx = Result.ok 0#u8)
    (hmatchH : pin.hier = true →
      actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_f (WithActions.WAI Index.EI) fp fuel kps.links lx sp.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields
        res tres permits forbids erroring ⦃ r =>
          SlicedAuthzPost ps sp.keep req (Cedarc.Schema.addActions cs es) r ∧ SlicedOrdered ps sp.keep req (Cedarc.Schema.addActions cs es) r ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := CheckedEndToEnd.checked_facts_loaded hplat hsc sv hsv
    hsdec hcs hin hanc htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen
  have hagree : Agrees fx req0 req :=
    ok_of_spec (slice_matches_iff hplat (sliceRequest_facts hplat hreq0).1 hR fx) hmatch |>.1 rfl
  have hhier : pin.hier = true → HierAgrees fx Pv req (Cedarc.Schema.addActions cs es) := by
    intro hh
    obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
    rw [hcs] at hcs'
    cases hcs'
    obtain ⟨es1, -, -, -, -, -, ixok, ⟨ds1, addrs1, hsem⟩, -, -, -, hck, heq⟩ :=
      CheckedEndToEnd.loaded_store hplat hcs hmem hK hO hE hin.2.1 hin.2.2 hanc htr hstore hix0 hadd
        hce
    rw [← heq]
    exact checked_hier_matches_sound_sem hplat hreq0 hsp hreq ixok hsem hcs hmem hK hO hE hck
      (hmatchH hh)
  exact end_to_end_sliced_on hplat hc v hv hdec hreq0 hsp hload hfuel hmem hwf hin' hagree hhier hreq
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩
    (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-! ### Template sets: loaded unfiltered -/

/-- `is_authorized` is `is_authorized_f` with the length of the program as the fuel. -/
theorem is_authorized_eq_f {E : Type} (EI : exec.Entities E) (p : prog.Program) (fuel : Std.Usize)
    (hfuel : fuel.val = p.ops.length) (lk : links.KLinks) (lx : links.KLinkIndex)
    (effects st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E) (wk : alloc.vec.Vec Std.U8)
    (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized_f EI p fuel lk lx effects st rq vars ents wk stack refs fields res tres permits
      forbids erroring =
    authz.is_authorized EI p lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring := by
  have : fuel = alloc.vec.Vec.len p.ops := by
    apply UScalar.eq_of_val_eq; rw [hfuel]; simp
  rw [this]; rfl

/-- **End to end, a template set loaded by the sliced path.** A set with templates is loaded
    unfiltered (design §4.5): its program, links and effect bytes are those of
    `EndToEnd.end_to_end_t`, and the sliced set runs `is_authorized_f` with the program's own
    length as the fuel. The response is that of `end_to_end_t`, for every request; the per-request
    check only decides which requests the API accepts. -/
theorem end_to_end_sliced_t (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : EndToEnd.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) {fuel : Std.Usize}
    (hfuel : fuel.val = fp.ops.length) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_f Index.EI fp fuel flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄) := by
  obtain ⟨hk, lps, hl, h⟩ := EndToEnd.end_to_end_t hplat hc v hv hdec hload hlinks hlx hmem hwf hin htr
    hreq hstore hix
  refine ⟨hk, lps, hl, fun wk stack refs fields res tres permits forbids erroring => ?_⟩
  rw [is_authorized_eq_f Index.EI fp fuel hfuel]
  exact h wk stack refs fields res tres permits forbids erroring

end KernelProofs.SliceEnd
