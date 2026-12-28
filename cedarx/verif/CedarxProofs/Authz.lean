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

import CedarxProofs.Decode
import CedarxProofs.ProgRun
import CedarcSpec.Semantics.IRSem
import Cedar.Thm.Data.Set

/-!
# The kernel's authorization computes Cedar's `isAuthorized`

`authz.is_authorized` (`kernel/src/authz.rs`) runs the full program of a policy set with
`exec_prog`, which leaves in result slot `i` a status byte for policy `i`, and then reads the
slots: `1` is a satisfied policy (a permit or a forbid by its effect byte), `0` is not, and
the status of a Cedar error is an erroring policy. `authz.decide` runs the decision program
and reads its one slot. This file relates both to `Cedar.Spec.isAuthorized`. What the
programs compute is the hypothesis of the theorems (`exec_prog` returns Cedar's statuses or
runs out of memory); `ProgRun.exec_prog_correct` and the Lean theorems about the compiler give
it for a compiled policy set (`CorrectOnBytes.lean`).

* `scan_loop_spec`: the loop of `scan` over the slots from `i` appends, in index order, the
  satisfied permits, the satisfied forbids and the erroring policies, and never fails.
* `is_authorized_run`, `RunPost`: `is_authorized` on a set without templates and links, before
  its vectors are read as Cedar's lists; `authzPost_of_run` and `orderedPost_of_run` read them
  (also used for sets with templates, `LinksRun.is_authorized_run_t`).
* `is_authorized_correct`: `is_authorized` returns, every VM failure is `OutOfMemory`, and on
  `Ok allow` the decision, the determining policies and the erroring policies are those of
  `isAuthorized req es ps` (`AuthzPost`). `is_authorized_ordered`: the three vectors, mapped
  to policy ids, are the lists Cedar passes to `Set.make`, in the same order.
* `decide_correct`: `decide` returns Cedar's decision unless it runs out of memory.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm Cedar.Data

namespace CedarxProofs.Authz

/-! ### Cedar's results, index by index -/

/-- The policy at index `k` satisfies Cedar's `satisfied` and has effect `eff`. -/
def satWith (ps : List Policy) (req : Request) (es : Entities) (eff : Effect) (k : Std.U32) :
    Bool :=
  satisfied ps[k.val]! req es && ps[k.val]!.effect == eff

/-- The index `k` with the error of the policy at `k`, if it evaluates to an error. -/
def errOf (ps : List Policy) (req : Request) (es : Entities) (k : Std.U32) :
    Option (Std.U32 × prog.CedarError) :=
  match evaluate ps[k.val]!.toExpr req es with
  | .error e => some (k, ofCedarError e)
  | .ok _ => none

/-- What the loop of `is_authorized` returns. -/
abbrev LoopOut := core.result.Result Bool exec.VmFailure × alloc.vec.Vec Std.U32 ×
  alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × prog.CedarError)

/-- What `is_authorized` returns: the result, the scratch vectors (`wk`, `stack`, `refs`,
    `fields`, `res`, `tres`) and the three result vectors. -/
abbrev AuthzOut := core.result.Result Bool exec.VmFailure ×
  alloc.vec.Vec Std.U8 × alloc.vec.Vec prog.Cell × alloc.vec.Vec Std.U32 ×
  alloc.vec.Vec (Std.U32 × Std.U32) × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
  alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × prog.CedarError)

/-- The postcondition of the loop over the indices `l` with the vectors holding `P`, `F`,
    `Er`: it does not fail, and on `Ok allow` the vectors hold `P`, `F`, `Er` followed by the
    satisfied permits, the satisfied forbids and the errors of `l`, and `allow` is "no forbid
    and some permit". -/
def LoopPost (ps : List Policy) (req : Request) (es : Entities) (l : List Std.U32)
    (P F : List Std.U32) (Er : List (Std.U32 × prog.CedarError)) : LoopOut → Prop
  | (r, P', F', Er') =>
    (∀ f, r ≠ .Err f) ∧
    (∀ allow, r = .Ok allow →
      P'.val = P ++ l.filter (satWith ps req es .permit) ∧
      F'.val = F ++ l.filter (satWith ps req es .forbid) ∧
      Er'.val = Er ++ l.filterMap (errOf ps req es) ∧
      (allow = true ↔ F'.val = [] ∧ P'.val ≠ []))

/-- One more index `k` in front of `l`: the vectors grow by the result of `k`. -/
theorem LoopPost.cons {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    {l : List Std.U32} {P F P1 F1 : List Std.U32} {Er Er1 : List (Std.U32 × prog.CedarError)}
    (hP : P1 = P ++ (if satWith ps req es .permit k then [k] else []))
    (hF : F1 = F ++ (if satWith ps req es .forbid k then [k] else []))
    (hE : Er1 = Er ++ (errOf ps req es k).toList) (x : LoopOut)
    (h : LoopPost ps req es l P1 F1 Er1 x) : LoopPost ps req es (k :: l) P F Er x := by
  obtain ⟨r, P', F', Er'⟩ := x
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun allow hr => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h2 allow hr
  refine ⟨?_, ?_, ?_, e4⟩
  · rw [e1, hP, List.filter_cons]; split <;> simp
  · rw [e2, hF, List.filter_cons]; split <;> simp
  · rw [e3, hE, List.filterMap_cons]; cases errOf ps req es k <;> simp

/-! ### Status bytes -/

/-- The status of policy `k`, as a Rust byte. -/
def StatAt (ps : List Policy) (req : Request) (es : Entities) (res : alloc.vec.Vec Std.U8) : Prop :=
  res.val.map toU8 = ps.map (fun q => IR.stat q.toExpr req es)

theorem statAt_get {ps : List Policy} {req : Request} {es : Entities} {res : alloc.vec.Vec Std.U8}
    (h : StatAt ps req es res) {k : Nat} (hk : k < ps.length) :
    ∃ hk' : k < res.val.length, toU8 res.val[k] = IR.stat ps[k].toExpr req es := by
  have hl : res.val.length = ps.length := by
    have := congrArg List.length h; simpa using this
  refine ⟨by omega, ?_⟩
  have := congrArg (·[k]?) h
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk] at this
  simpa using this

theorem status_error_spec (e : Cedar.Spec.Error) (s : Std.U8) (hs : toU8 s = errStatus e) :
    authz.status_error s = Result.ok (some (ofCedarError e)) := by
  cases e <;> simp only [errStatus] at hs
  all_goals
    first
    | (have : s = 2#u8 := toU8_inj hs)
    | (have : s = 3#u8 := toU8_inj hs)
    | (have : s = 4#u8 := toU8_inj hs)
    | (have : s = 5#u8 := toU8_inj hs)
    | (have : s = 6#u8 := toU8_inj hs)
    | (have : s = 7#u8 := toU8_inj hs)
    subst this; rfl

theorem errStatus_ne (e : Cedar.Spec.Error) : errStatus e ≠ 0 ∧ errStatus e ≠ 1 := by
  cases e <;> simp [errStatus]

/-- The three cases of the status of policy `k`. -/
theorem stat_cases {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    (hk : k.val < ps.length) (s : Std.U8) (hs : toU8 s = IR.stat ps[k.val].toExpr req es) :
    (s = 1#u8 ∧ evaluate ps[k.val]!.toExpr req es = .ok (.prim (.bool true))) ∨
    (s = 0#u8 ∧ ∃ v, evaluate ps[k.val]!.toExpr req es = .ok v ∧ v ≠ .prim (.bool true)) ∨
    (s ≠ 0#u8 ∧ s ≠ 1#u8 ∧ ∃ e, evaluate ps[k.val]!.toExpr req es = .error e ∧
      authz.status_error s = Result.ok (some (ofCedarError e))) := by
  rw [getElem!_pos ps k.val hk]
  unfold IR.stat at hs
  split at hs
  · rename_i h; exact .inl ⟨toU8_inj (by rw [hs]; rfl), h⟩
  · rename_i v hne heq
    exact .inr (.inl ⟨toU8_inj (by rw [hs]; rfl), v, heq, fun e => hne e⟩)
  · rename_i e h
    obtain ⟨h0, h1⟩ := errStatus_ne e
    refine .inr (.inr ⟨fun e0 => h0 ?_, fun e1 => h1 ?_, e, h, status_error_spec e s hs⟩)
    · rw [← hs, e0]; rfl
    · rw [← hs, e1]; rfl

/-! ### The loop of `is_authorized` -/

/-- The indices `i, ..., n - 1` as `U32`s. -/
def idxs (i n : Nat) : List Std.U32 := (List.range' i (n - i)).map (fun k => ⟨BitVec.ofNat 32 k⟩)

theorem idxs_val {i n : Nat} (hn : n ≤ 2^32) : (idxs i n).map (·.val) = List.range' i (n - i) := by
  unfold idxs
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (List.range' i (n - i))]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range'_1] at hk
  show (BitVec.ofNat 32 k).toNat = k
  have h1 : (BitVec.ofNat 32 k).toNat = k % 2 ^ 32 := BitVec.toNat_ofNat _ _
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

theorem idxs_cons {i n : Nat} (h : i < n) : idxs i n = ⟨BitVec.ofNat 32 i⟩ :: idxs (i + 1) n := by
  unfold idxs
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem idxs_nil {i n : Nat} (h : n ≤ i) : idxs i n = [] := by
  unfold idxs; rw [show n - i = 0 by omega]; rfl

theorem cast_u32_eq (i : Std.Usize) (h : i.val < 2^32) :
    (UScalar.cast .U32 i : Std.U32) = ⟨BitVec.ofNat 32 i.val⟩ := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  simp only [UScalar.val]
  rfl

section
variable {ps : List Policy} {req : Request} {es : Entities}

theorem satWith_true {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    (hev : evaluate ps[k.val]!.toExpr req es = .ok (.prim (.bool true))) (eff : Effect) :
    satWith ps req es eff k = (ps[k.val]!.effect == eff) := by
  simp only [satWith, satisfied, hev]; simp

theorem satWith_false {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32} {v : Value}
    (hev : evaluate ps[k.val]!.toExpr req es = .ok v) (hv : v ≠ .prim (.bool true)) (eff : Effect) :
    satWith ps req es eff k = false := by
  simp only [satWith, satisfied, hev, Bool.and_eq_false_imp]
  intro h; exfalso; apply hv; simpa using h

theorem errOf_ok {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32} {v : Value}
    (hev : evaluate ps[k.val]!.toExpr req es = .ok v) : errOf ps req es k = none := by
  simp only [errOf, hev]

theorem errOf_err {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    {e : Cedar.Spec.Error} (hev : evaluate ps[k.val]!.toExpr req es = .error e) :
    errOf ps req es k = some (k, ofCedarError e) := by
  simp only [errOf, hev]

theorem satWith_err {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    {e : Cedar.Spec.Error} (hev : evaluate ps[k.val]!.toExpr req es = .error e) (eff : Effect) :
    satWith ps req es eff k = false := by
  simp only [satWith, satisfied, hev]; simp

/-- A policy whose slot is `0` adds nothing to the loop's vectors. -/
theorem LoopPost.cons_zero {ps : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    {l : List Std.U32} {P F : List Std.U32} {Er : List (Std.U32 × prog.CedarError)}
    {res : alloc.vec.Vec Std.U8} (hres : StatAt ps req es res) (hk : k.val < ps.length)
    (hz : res.val[k.val]! = 0#u8) (x : LoopOut)
    (h : LoopPost ps req es l P F Er x) : LoopPost ps req es (k :: l) P F Er x := by
  obtain ⟨hrl, hst⟩ := statAt_get hres hk
  rw [getElem!_pos res.val k.val hrl] at hz
  rcases stat_cases hk _ hst with ⟨h1, _⟩ | ⟨h0, v, hev, hv⟩ | ⟨h0, h1, _⟩
  · rw [hz] at h1; exact absurd h1 (by decide)
  · refine LoopPost.cons ?_ ?_ ?_ x h
    · rw [satWith_false hev hv]; simp
    · rw [satWith_false hev hv]; simp
    · rw [errOf_ok hev]; simp
  · exact absurd hz h0

theorem u32_val_ofNat (m : Nat) (h : m < 2^32) :
    (⟨BitVec.ofNat 32 m⟩ : Std.U32).val = m := by
  show (BitVec.ofNat 32 m).toNat = m
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- Eight consecutive zero slots add nothing. -/
theorem LoopPost.skip8 {ps : List Policy} {req : Request} {es : Entities} {i n : Nat}
    {P F : List Std.U32} {Er : List (Std.U32 × prog.CedarError)}
    {res : alloc.vec.Vec Std.U8} (hres : StatAt ps req es res) (hn : n = ps.length)
    (hmax : n < 2^32) (hi : i + 8 ≤ n) (hz : ∀ j, j < 8 → res.val[i + j]! = 0#u8)
    (x : LoopOut) (h : LoopPost ps req es (idxs (i + 8) n) P F Er x) :
    LoopPost ps req es (idxs i n) P F Er x := by
  have step1 : ∀ m, m + 1 ≤ n → res.val[m]! = 0#u8 →
      idxs m n = ⟨BitVec.ofNat 32 m⟩ :: idxs (m + 1) n →
      LoopPost ps req es (idxs (m + 1) n) P F Er x → LoopPost ps req es (idxs m n) P F Er x := by
    intro m hm hzm he hl
    rw [he]
    exact LoopPost.cons_zero hres (by rw [u32_val_ofNat m (by omega)]; omega)
      (by rw [u32_val_ofNat m (by omega)]; exact hzm) x hl
  have s : ∀ m, m + 1 ≤ n → res.val[m]! = 0#u8 →
      LoopPost ps req es (idxs (m + 1) n) P F Er x → LoopPost ps req es (idxs m n) P F Er x :=
    fun m hm hzm hl => step1 m hm hzm (idxs_cons (by omega)) hl
  have z := fun j (hj : j < 8) => hz j hj
  have z0 := z 0 (by omega); have z1 := z 1 (by omega); have z2 := z 2 (by omega)
  have z3 := z 3 (by omega); have z4 := z 4 (by omega); have z5 := z 5 (by omega)
  have z6 := z 6 (by omega); have z7 := z 7 (by omega)
  simp only [Nat.add_zero] at z0
  exact s i (by omega) z0 (s (i + 1) (by omega) z1 (s (i + 1 + 1) (by omega) z2
    (s (i + 1 + 1 + 1) (by omega) z3 (s (i + 1 + 1 + 1 + 1) (by omega) z4
    (s (i + 1 + 1 + 1 + 1 + 1) (by omega) z5 (s (i + 1 + 1 + 1 + 1 + 1 + 1) (by omega) z6
    (s (i + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega) z7 h)))))))

theorem zero8_spec (res : alloc.vec.Vec Std.U8) (i n : Std.Usize) (hi : i.val ≤ n.val)
    (hr : n.val ≤ res.length) :
    authz.zero8 res i n ⦃ b => b = true → i.val + 8 ≤ n.val ∧
      ∀ j, j < 8 → res.val[i.val + j]! = 0#u8 ⦄ := by
  unfold authz.zero8
  step as ⟨i1, hi1⟩
  split
  · rename_i hle
    step as ⟨r, hr1, hr2⟩
    intro hb
    have hb0 : r = 0#u64 := by simpa using hb
    have h8 : i.val + 8 ≤ n.val := by scalar_tac
    refine ⟨h8, fun j hj => ?_⟩
    have h8' : i.val + 8 ≤ res.length := by omega
    have e := hr1 h8'
    rw [hb0, readU64_bytes8 res i.val h8'] at e
    have e0 : toU64 (0#u64) = w64 (List.replicate 8 0) := by decide
    have e1 : w64 (bytes8 res i.val) = w64 (List.replicate 8 0) := by rw [← e0]; exact e.symm
    have e2 := w64_inj (by simp [bytes8]) (by simp) e1
    have e3 := congrArg (fun l => l[j]?) e2
    simp only [bytes8, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      List.getElem?_replicate, hj, ↓reduceIte, Option.some.injEq] at e3
    exact toU8_inj' (by rw [e3]; rfl)
  · exact (WP.spec_ok _).mpr (fun h => absurd h (by simp))

theorem scan_loop_spec (effects res : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hn : n.val = ps.length) (hmax : ps.length < 2^32)
    (hres : StatAt ps req es res) (helen : effects.length = ps.length)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit)) :
    ∀ (m : Nat) (i : Std.Usize) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)), n.val - i.val ≤ m → i.val ≤ n.val →
      permits.length + forbids.length + erroring.length ≤ i.val →
      authz.scan_loop effects res permits forbids erroring n i ⦃ out =>
        LoopPost ps req es (idxs i.val n.val) permits.val forbids.val erroring.val out ⦄ := by
  intro m
  have hdone : ∀ (i : Std.Usize) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)), ¬ (i < n) → i.val ≤ n.val →
      authz.scan_loop effects res permits forbids erroring n i ⦃ out =>
        LoopPost ps req es (idxs i.val n.val) permits.val forbids.val erroring.val out ⦄ := by
    intro i permits forbids erroring this hi
    rw [authz.scan_loop]
    simp only [this, ↓reduceIte, idxs_nil (show n.val ≤ i.val by scalar_tac)]
    have hok : ∀ allow : Bool, (allow = true ↔ forbids.val = [] ∧ permits.val ≠ []) →
        LoopPost ps req es [] permits.val forbids.val erroring.val
          (.Ok allow, permits, forbids, erroring) := by
      intro allow h
      refine ⟨fun f h => (by cases h), fun allow' h' => ?_⟩
      simp only [core.result.Result.Ok.injEq] at h'
      subst h'
      simp [h]
    split
    · next hf =>
      have hf' : forbids.val = [] := by
        have : forbids.val.length = 0 := by simp only [alloc.vec.Vec.len] at hf; scalar_tac
        exact List.length_eq_zero_iff.mp this
      refine (WP.spec_ok _).mpr (hok _ ?_)
      have hlen : (alloc.vec.Vec.len permits).val = permits.val.length := rfl
      simp only [hf', true_and, decide_eq_true_eq, gt_iff_lt, ne_eq]
      constructor
      · intro h hp
        have : (alloc.vec.Vec.len permits).val = 0 := by rw [hlen, hp]; rfl
        scalar_tac
      · intro h
        have : permits.val.length ≠ 0 := fun h0 => h (List.length_eq_zero_iff.mp h0)
        scalar_tac
    · next hf =>
      have hf' : forbids.val ≠ [] := by
        intro h0; apply hf; simp only [alloc.vec.Vec.len]
        apply UScalar.eq_of_val_eq; simp [h0]
      exact (WP.spec_ok _).mpr (hok false (by simp [hf']))
  induction m with
  | zero =>
    intro i permits forbids erroring hm hi _
    exact hdone i permits forbids erroring (by scalar_tac) hi
  | succ m ih =>
    intro i permits forbids erroring hm hi hcnt
    by_cases hlt' : i < n
    swap
    · exact hdone i permits forbids erroring hlt' hi
    have hlt : i < n := hlt'
    rw [authz.scan_loop]
    simp only [hlt, ↓reduceIte]
    have hil : i.val < ps.length := by scalar_tac
    have hresl : res.length = ps.length := by
      have := congrArg List.length hres; simpa [alloc.vec.Vec.length] using this
    step with zero8_spec res i n (by scalar_tac) (by scalar_tac) as ⟨b, hb⟩
    split
    · rename_i hbt
      obtain ⟨h8, hz⟩ := hb hbt
      step as ⟨i1, hi1⟩
      apply WP.spec_mono (ih i1 permits forbids erroring (by scalar_tac) (by scalar_tac)
        (by scalar_tac))
      intro out hout
      refine LoopPost.skip8 hres (by omega) (by omega) (by omega) hz out ?_
      rw [← hi1]; exact hout
    let k : Std.U32 := ⟨BitVec.ofNat 32 i.val⟩
    have hkv : k.val = i.val := by
      show (BitVec.ofNat 32 i.val).toNat = i.val
      have h1 : (BitVec.ofNat 32 i.val).toNat = i.val % 2 ^ 32 := BitVec.toNat_ofNat _ _
      rw [h1]; exact Nat.mod_eq_of_lt (by omega)
    have hcast : (UScalar.cast .U32 i : Std.U32) = k := cast_u32_eq i (by omega)
    rw [idxs_cons (show i.val < n.val by omega)]
    obtain ⟨hrl, hst⟩ := statAt_get hres hil
    have hst' : toU8 res.val[i.val] = IR.stat ps[k.val].toExpr req es := by
      simp only [hkv]; exact hst
    have hidx : res.index_usize i = Result.ok res.val[i.val] := by
      simp [alloc.vec.Vec.index_usize, hrl]
    rw [hidx, Std.bind_ok]
    have hkl : k.val < ps.length := by rw [hkv]; exact hil
    have hnext : ∀ (i1 : Std.Usize), i1.val = i.val + 1 → ∀ permits1 forbids1 erroring1,
        permits1.length + forbids1.length + erroring1.length ≤ i.val + 1 →
        authz.scan_loop effects res permits1 forbids1 erroring1 n i1 ⦃ out =>
          LoopPost ps req es (idxs (i.val + 1) n.val) permits1.val forbids1.val erroring1.val out ⦄ := by
      intro i1 hi1 permits1 forbids1 erroring1 hc
      rw [← hi1]
      exact ih i1 permits1 forbids1 erroring1 (by omega) (by omega) (by omega)
    rcases stat_cases hkl _ hst' with ⟨h1, hev⟩ | ⟨h0, v, hev, hv⟩ | ⟨h0, h1, e, hev, hse⟩
    · -- satisfied: a permit or a forbid by the effect byte
      simp only [h1, ↓reduceIte]
      have hie : effects.index_usize i = Result.ok effects.val[i.val]! := by
        have : i.val < effects.val.length := by
          have := helen; simp only [alloc.vec.Vec.length] at this; omega
        simp [alloc.vec.Vec.index_usize, this]
      rw [hie, Std.bind_ok]
      have hpk : ps[k.val]! = ps[i.val] := by rw [getElem!_pos ps k.val hkl]; simp [hkv]
      by_cases hp : effects.val[i.val]! = authz.PERMIT
      · simp only [hp, ↓reduceIte, lift, Std.bind_ok, hcast]
        have hpl : permits.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec as ⟨permits2, hp2⟩
        step as ⟨i2, hi2⟩
        apply WP.spec_mono (hnext i2 (by scalar_tac) permits2 forbids erroring
          (by simp only [alloc.vec.Vec.length, hp2, List.length_append] at hcnt ⊢; simp; omega))
        intro out hout
        have hperm : ps[k.val]!.effect = .permit := by rw [hpk]; exact (heff i.val hil).mp hp
        refine LoopPost.cons ?_ ?_ ?_ out hout
        · rw [hp2, satWith_true hev, hperm]; simp; exact hcast.symm
        · rw [satWith_true hev, hperm]; simp
        · rw [errOf_ok hev]; simp
      · simp only [hp, ↓reduceIte, lift, Std.bind_ok, hcast]
        have hfl : forbids.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec as ⟨forbids2, hf2⟩
        step as ⟨i2, hi2⟩
        apply WP.spec_mono (hnext i2 (by scalar_tac) permits forbids2 erroring
          (by simp only [alloc.vec.Vec.length, hf2, List.length_append] at hcnt ⊢; simp; omega))
        intro out hout
        have hforb : ps[k.val]!.effect = .forbid := by
          rw [hpk]
          have := (heff i.val hil).not.mp hp
          cases h : ps[i.val].effect <;> simp_all
        refine LoopPost.cons ?_ ?_ ?_ out hout
        · rw [satWith_true hev, hforb]; simp
        · rw [hf2, satWith_true hev, hforb]; simp; exact hcast.symm
        · rw [errOf_ok hev]; simp
    · -- not satisfied
      simp only [h0, show ((0#u8 : Std.U8) = 1#u8) = False by decide, ↓reduceIte,
        bne_self_eq_false, Bool.false_eq_true]
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (hnext i2 (by scalar_tac) permits forbids erroring (by omega))
      intro out hout
      refine LoopPost.cons ?_ ?_ ?_ out hout
      · rw [satWith_false hev hv]; simp
      · rw [satWith_false hev hv]; simp
      · rw [errOf_ok hev]; simp
    · -- an error
      have h0' : (res.val[i.val] != 0#u8) = true := by simpa using h0
      simp only [h1, ↓reduceIte, h0', hse, Std.bind_ok, lift, hcast]
      have hel : erroring.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec as ⟨erroring2, he2⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (hnext i2 (by scalar_tac) permits forbids erroring2
        (by simp only [alloc.vec.Vec.length, he2, List.length_append] at hcnt ⊢; simp; omega))
      intro out hout
      refine LoopPost.cons ?_ ?_ ?_ out hout
      · rw [satWith_err hev]; simp
      · rw [satWith_err hev]; simp
      · rw [he2, errOf_err hev]; simp

end

theorem ite_pos' {α : Type _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-! ### From the live policies to all policies -/

section
variable {ps : List Policy} {req : Request} {es : Entities} {live : List Std.U32}

/-- Two lists with the same members make the same set. -/
theorem make_eq_of_mem {xs ys : List PolicyID} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    Set.make xs = Set.make ys :=
  Set.make_make_eqv.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

/-- Every policy of `ps` is the policy at a live index, or evaluates to `false`. -/
theorem live_or_false
    (hdead : ∀ (i : Nat) (h : i < ps.length), (∀ k ∈ live, k.val ≠ i) →
      evaluate ps[i].toExpr req es = .ok (.prim (.bool false)))
    {p : Policy} (hp : p ∈ ps) :
    (∃ k ∈ live, k.val < ps.length ∧ ps[k.val]! = p) ∨
      evaluate p.toExpr req es = .ok (.prim (.bool false)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  by_cases hl : ∃ k ∈ live, k.val = i
  · obtain ⟨k, hk, rfl⟩ := hl
    exact .inl ⟨k, hk, hi, getElem!_pos ps k.val hi⟩
  · exact .inr (hdead i hi (fun k hk he => hl ⟨k, hk, he⟩))

theorem mem_sat_iff (hlive : ∀ k ∈ live, k.val < ps.length)
    (hdead : ∀ (i : Nat) (h : i < ps.length), (∀ k ∈ live, k.val ≠ i) →
      evaluate ps[i].toExpr req es = .ok (.prim (.bool false)))
    (eff : Effect) (x : PolicyID) :
    x ∈ (live.filter (satWith ps req es eff)).map (fun k => ps[k.val]!.id) ↔
      x ∈ ps.filterMap (satisfiedWithEffect eff · req es) := by
  simp only [List.mem_map, List.mem_filter, List.mem_filterMap, satisfiedWithEffect]
  constructor
  · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
    refine ⟨ps[k.val]!, ?_, ?_⟩
    · rw [getElem!_pos ps k.val (hlive k hk)]; exact List.getElem_mem _
    · simp only [satWith, Bool.and_eq_true] at hs
      generalize ps[k.val]! = q at hs ⊢
      simp [hs.1, hs.2]
  · rintro ⟨p, hp, hsome⟩
    have hs : (p.effect == eff && satisfied p req es) = true := by
      by_contra h; simp [h] at hsome
    rcases live_or_false hdead hp with ⟨k, hk, -, rfl⟩ | hf
    · refine ⟨k, ⟨hk, ?_⟩, ?_⟩
      · simp only [satWith, Bool.and_comm]; exact hs
      · rw [ite_pos' hs] at hsome; exact Option.some.inj hsome
    · simp [satisfied, hf] at hs

theorem errOf_some {k : Std.U32} {y : Std.U32 × prog.CedarError}
    (h : errOf ps req es k = some y) :
    y.1 = k ∧ evaluate ps[k.val]!.toExpr req es = .error (toCedarError y.2) := by
  simp only [errOf] at h
  split at h
  · rename_i e0 hev
    cases h
    exact ⟨rfl, by rw [hev, toCedarError_ofCedarError _ (Cedarx.evaluate_error_isAst _ _ _ _ hev)]⟩
  · cases h

theorem mem_err_iff (hlive : ∀ k ∈ live, k.val < ps.length)
    (hdead : ∀ (i : Nat) (h : i < ps.length), (∀ k ∈ live, k.val ≠ i) →
      evaluate ps[i].toExpr req es = .ok (.prim (.bool false)))
    (x : PolicyID) :
    x ∈ (live.filterMap (errOf ps req es)).map (fun y => ps[y.1.val]!.id) ↔
      x ∈ ps.filterMap (errored · req es) := by
  simp only [List.mem_map, List.mem_filterMap, errored]
  constructor
  · rintro ⟨y, ⟨k, hk, he⟩, rfl⟩
    obtain ⟨rfl, hev⟩ := errOf_some he
    refine ⟨ps[y.1.val]!, ?_, ?_⟩
    · rw [getElem!_pos ps y.1.val (hlive _ hk)]; exact List.getElem_mem _
    · have : hasError ps[y.1.val]! req es = true := by simp only [hasError, hev]
      rw [ite_pos' this]
  · rintro ⟨p, hp, hsome⟩
    have hs : hasError p req es = true := by
      by_contra h; simp [h] at hsome
    rcases live_or_false hdead hp with ⟨k, hk, -, rfl⟩ | hf
    · simp only [hasError] at hs
      split at hs
      · cases hs
      · rename_i e0 hev
        refine ⟨(k, ofCedarError e0), ⟨k, hk, ?_⟩, ?_⟩
        · simp only [errOf, hev]
        · have : hasError ps[k.val]! req es = true := by simp only [hasError, hev]
          rw [ite_pos' this] at hsome; exact Option.some.inj hsome
    · simp [hasError, hf] at hs

end

/-- The indices `0, 1, ..., ps.length - 1`: every policy index is one of `l`. -/
theorem all_live {ps : List Policy} {req : Request} {es : Entities} {l : List Std.U32}
    (hl : l.map (·.val) = List.range ps.length) :
    (∀ k ∈ l, k.val < ps.length) ∧
    (∀ (i : Nat) (h : i < ps.length), (∀ k ∈ l, k.val ≠ i) →
      evaluate ps[i].toExpr req es = .ok (.prim (.bool false))) := by
  refine ⟨fun k hk => ?_, fun i hi hne => ?_⟩
  · have : k.val ∈ l.map (·.val) := List.mem_map.mpr ⟨k, hk, rfl⟩
    rw [hl] at this; exact List.mem_range.mp this
  · have : i ∈ l.map (·.val) := by rw [hl]; exact List.mem_range.mpr hi
    obtain ⟨k, hk, he⟩ := List.mem_map.mp this
    exact absurd he (hne k hk)

/-! ### The result lists, in index order -/

/-- Over a sublist of a duplicate-free list, `filterMap` drops only `none`s. -/
theorem filterMap_sublist {α β : Type} {g : α → Option β} {l' l : List α} (hs : List.Sublist l' l)
    (hn : l.Nodup) (hz : ∀ x ∈ l, x ∉ l' → g x = none) : l.filterMap g = l'.filterMap g := by
  induction hs with
  | slnil => rfl
  | @cons l1 l2 a h ih =>
    have ha : a ∉ l1 := fun hm => (List.nodup_cons.mp hn).1 (h.subset hm)
    rw [List.filterMap_cons, hz a List.mem_cons_self ha]
    exact ih (List.nodup_cons.mp hn).2 (fun x hx hx' => hz x (List.mem_cons_of_mem _ hx) hx')
  | @cons_cons l1 l2 a h ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    have ha : a ∉ l2 := (List.nodup_cons.mp hn).1
    rw [ih (List.nodup_cons.mp hn).2 (fun x hx hx' => hz x (List.mem_cons_of_mem _ hx) (by
      rintro (_ | ⟨_, h'⟩)
      · exact ha hx
      · exact hx' h'))]

theorem filterMap_range {β : Type} (ps : List Policy) (f : Policy → Option β) :
    ps.filterMap f = (List.range ps.length).filterMap (fun i => f ps[i]!) := by
  have hmap : (List.range ps.length).map (fun i => ps[i]!) = ps :=
    List.ext_getElem (by simp) (fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_range]
      exact getElem!_pos ps i h2)
  conv_lhs => rw [← hmap]
  rw [List.filterMap_map]
  rfl

/-- If the live indices are strictly increasing and in bounds and every other policy evaluates to
    `false`, a `filterMap` over `ps` that is `none` on such policies is the `filterMap` over the
    live policies. -/
theorem filterMap_live {β : Type} {ps : List Policy} {req : Request} {es : Entities}
    {live : List Std.U32} (f : Policy → Option β)
    (hf : ∀ p, evaluate p.toExpr req es = .ok (.prim (.bool false)) → f p = none)
    (hsorted : live.Pairwise (fun a b => a.val < b.val))
    (hlive : ∀ k ∈ live, k.val < ps.length)
    (hdead : ∀ (i : Nat) (h : i < ps.length), (∀ k ∈ live, k.val ≠ i) →
      evaluate ps[i].toExpr req es = .ok (.prim (.bool false))) :
    ps.filterMap f = live.filterMap (fun k => f ps[k.val]!) := by
  have hL : (live.map (·.val)).Pairwise (· < ·) := List.pairwise_map.mpr hsorted
  have hsub : List.Sublist (live.map (·.val)) (List.range ps.length) :=
    List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset hL.nodup (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (hlive k hk)))
      hL List.pairwise_lt_range
  rw [filterMap_range, filterMap_sublist hsub List.nodup_range, List.filterMap_map]
  · rfl
  · intro i hi hni
    have hi' := List.mem_range.mp hi
    rw [getElem!_pos ps i hi']
    exact hf _ (hdead i hi' (fun k hk he => hni (List.mem_map.mpr ⟨k, hk, he⟩)))

theorem filter_sat_map (ps : List Policy) (req : Request) (es : Entities) (eff : Effect)
    (live : List Std.U32) :
    (live.filter (satWith ps req es eff)).map (fun k => ps[k.val]!.id) =
      live.filterMap (fun k => satisfiedWithEffect eff ps[k.val]! req es) := by
  induction live with
  | nil => rfl
  | cons k l ih =>
    have hz : satisfiedWithEffect eff ps[k.val]! req es =
        if satWith ps req es eff k then some ps[k.val]!.id else none := by
      unfold satisfiedWithEffect satWith; rw [Bool.and_comm]
    rw [List.filter_cons, List.filterMap_cons, hz]
    cases h : satWith ps req es eff k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

theorem filterMap_err_map (ps : List Policy) (req : Request) (es : Entities)
    (live : List Std.U32) :
    (live.filterMap (errOf ps req es)).map (fun y => ps[y.1.val]!.id) =
      live.filterMap (fun k => errored ps[k.val]! req es) := by
  induction live with
  | nil => rfl
  | cons k l ih =>
    have hz : errored ps[k.val]! req es = (errOf ps req es k).map (fun y => ps[y.1.val]!.id) := by
      unfold errOf errored hasError
      generalize evaluate ps[k.val]!.toExpr req es = v
      cases v <;> rfl
    rw [List.filterMap_cons, List.filterMap_cons, hz]
    cases h : errOf ps req es k <;> simp only [Option.map, List.map_cons, ih]

/-! ### `is_authorized` -/

theorem clear_eq {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.clear alloc.alloc.Global v = Result.ok (alloc.vec.Vec.from [] (by simp)) := rfl

/-- The empty vector `clear` returns. -/
abbrev empty (α : Type) : alloc.vec.Vec α := alloc.vec.Vec.from [] (by simp)

/-- The postcondition of `is_authorized` before it is read as Cedar's response: every VM
    failure is `OutOfMemory`, and on `Ok allow` the three vectors are the satisfied permits, the
    satisfied forbids and the erroring policies of `ps`, in index order, and `allow` is "no
    forbid and some permit". -/
def RunPost (ps : List Policy) (req : Request) (es : Entities) : AuthzOut → Prop
  | (r, _, _, _, _, _, _, P, F, Er) =>
    (∀ f, r = .Err f → f = .OutOfMemory) ∧
    (∀ allow, r = .Ok allow →
      P.val = (idxs 0 ps.length).filter (satWith ps req es .permit) ∧
      F.val = (idxs 0 ps.length).filter (satWith ps req es .forbid) ∧
      Er.val = (idxs 0 ps.length).filterMap (errOf ps req es) ∧
      (allow = true ↔ F.val = [] ∧ P.val ≠ []))

/-- The postcondition of `is_authorized`: every VM failure is `OutOfMemory`, and on `Ok allow`,
    with the vectors `permits`, `forbids`, `erroring` that `is_authorized` returns, Cedar's
    response `isAuthorized req es ps` has decision `allow` exactly when `allow`, its
    determining policies are the ids of `permits` if `allow` and of `forbids` otherwise, and
    its erroring policies are the ids of `erroring`. Each entry `(k, e)` of `erroring` carries
    Cedar's error on the policy `k`. -/
def AuthzPost (ps : List Policy) (req : Request) (es : Entities) : AuthzOut → Prop
  | (r, _, _, _, _, _, _, permits, forbids, erroring) =>
    (∀ f, r = .Err f → f = .OutOfMemory) ∧
    (∀ allow, r = .Ok allow →
      (allow = true ↔ (isAuthorized req es ps).decision = .allow) ∧
      (isAuthorized req es ps).determiningPolicies =
        Set.make ((if allow then permits else forbids).val.map (fun k => ps[k.val]!.id)) ∧
      (isAuthorized req es ps).erroringPolicies =
        Set.make (erroring.val.map (fun x => ps[x.1.val]!.id)) ∧
      (∀ x ∈ erroring.val, evaluate ps[x.1.val]!.toExpr req es = .error (toCedarError x.2)))

/-- What a program computes, as the hypothesis of `is_authorized_correct`: `exec_prog`
    with `n` result slots returns the statuses `r`, or runs out of memory.
    `ProgRun.exec_prog_correct` gives it for a compiled policy set. -/
def FullProgOK {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq : alloc.vec.Vec Std.U8)
    (vars : exec.Vars) (ents : E) (n : Std.Usize) (r : Array UInt8) : Prop :=
  ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res : alloc.vec.Vec Std.U8),
    exec.exec_prog EI p n st rq wk stack refs fields vars ents res ⦃ out =>
      (out.1 = .Ok () ∧ ProgRun.ResR out.2.2.2.2.2 r) ∨ out.1 = .Err .OutOfMemory ⦄

/-- `FullProgOK` for `exec_prog_f` with the fuel `F`: the program runs for at most `F` steps.
    `ProgRun.exec_prog_f_correct` gives it for a compiled policy set. -/
def FullProgOK_f {E : Type} (EI : exec.Entities E) (p : prog.Program) (F : Std.Usize)
    (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E) (n : Std.Usize)
    (r : Array UInt8) : Prop :=
  ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res : alloc.vec.Vec Std.U8),
    exec.exec_prog_f EI p F n st rq wk stack refs fields vars ents res ⦃ out =>
      (out.1 = .Ok () ∧ ProgRun.ResR out.2.2.2.2.2 r) ∨ out.1 = .Err .OutOfMemory ⦄

/-- `exec_prog` is `exec_prog_f` with the length of the program as the fuel. -/
theorem FullProgOK_iff_f {E : Type} (EI : exec.Entities E) (p : prog.Program)
    (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E) (n : Std.Usize) (r : Array UInt8) :
    FullProgOK EI p st rq vars ents n r ↔
      FullProgOK_f EI p (alloc.vec.Vec.len p.ops) st rq vars ents n r := by
  unfold FullProgOK FullProgOK_f
  simp only [ProgRun.exec_prog_eq_f]

theorem idxs_range {n : Nat} (hn : n ≤ 2^32) : (idxs 0 n).map (·.val) = List.range n := by
  rw [idxs_val hn, Nat.sub_zero, List.range_eq_range']

/-- `scan` on the statuses of the policies `ps`, from empty vectors. -/
theorem scan_spec {ps : List Policy} {req : Request} {es : Entities}
    (effects res : alloc.vec.Vec Std.U8)
    (hres : StatAt ps req es res) (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError))
    (hp : permits.val = []) (hf : forbids.val = []) (he : erroring.val = []) :
    authz.scan effects res permits forbids erroring ⦃ out =>
      LoopPost ps req es (idxs 0 ps.length) [] [] [] out ⦄ := by
  have hnl : (alloc.vec.Vec.len effects).val = ps.length := by
    simp only [alloc.vec.Vec.len_val]; exact helen
  unfold authz.scan
  have h := scan_loop_spec effects res (alloc.vec.Vec.len effects) hnl hmax hres helen heff _ 0#usize
    permits forbids erroring (Nat.le_refl _) (by simp)
    (by simp [alloc.vec.Vec.length, hp, hf, he])
  rw [hp, hf, he] at h
  simpa [hnl] using h

/-- `scan`, then `RunPost` of the whole output. -/
theorem runPost_of_scan {ps : List Policy} {req : Request} {es : Entities}
    {r : core.result.Result Bool exec.VmFailure} {P F : alloc.vec.Vec Std.U32}
    {Er : alloc.vec.Vec (Std.U32 × prog.CedarError)}
    (h : LoopPost ps req es (idxs 0 ps.length) [] [] [] (r, P, F, Er))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8) :
    RunPost ps req es (r, wk, stack, refs, fields, res, tres, P, F, Er) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun f h => absurd h (h1 f), fun allow h => ?_⟩
  obtain ⟨hP, hF, hE, hallow⟩ := h2 allow h
  exact ⟨by simpa using hP, by simpa using hF, by simpa using hE, hallow⟩

theorem len_cast_max {α : Type} (v : alloc.vec.Vec α) (h : v.length < 2^32) :
    ¬ (alloc.vec.Vec.len v > UScalar.cast .Usize core.num.U32.MAX) := by
  have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [U32.cast_Usize_val_eq]; rfl
  intro h'; have h'' : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val <
    (alloc.vec.Vec.len v).val := h'
  simp only [alloc.vec.Vec.len_val] at h''
  omega

/-- The run of the full program and the loop over its slots, in `is_authorized_f` with the fuel
    `F`, on a set without templates and links. -/
theorem is_authorized_run_f {E : Type} (EI : exec.Entities E) {p : prog.Program} {F : Std.Usize}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hll : lk.links.val = [])
    (effects : alloc.vec.Vec Std.U8)
    (hexec : FullProgOK_f EI p F st rq vars ents (alloc.vec.Vec.len effects)
      (ps.map (fun q => IR.stat q.toExpr req es)).toArray)
    (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized_f EI p F lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ RunPost ps req es ⦄ := by
  have hn := len_cast_max effects (by rw [helen]; exact hmax)
  have hl0 : alloc.vec.Vec.len lk.links = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [hll]
  have ht0 : alloc.vec.Vec.len lk.templates = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [hlt]
  have hz : ¬ (0#usize > alloc.vec.Vec.len effects) := by scalar_tac
  have hsub : alloc.vec.Vec.len effects - 0#usize = Result.ok (alloc.vec.Vec.len effects) := by
    have := Usize.sub_spec (x := alloc.vec.Vec.len effects) (y := 0#usize) (by scalar_tac)
    obtain ⟨z, hz1, hz2⟩ := of_spec this
    rw [hz1]; congr 1; apply UScalar.eq_of_val_eq; scalar_tac
  unfold authz.is_authorized_f
  simp only [clear_eq, Std.bind_ok, lift, hn, ↓reduceIte, hl0, hz, hsub]
  apply WP.spec_bind (hexec wk stack refs fields res)
  rintro ⟨r, wk1, stack1, refs1, fields1, res1⟩ h
  rcases h with ⟨hr, hst⟩ | hoom
  · simp only at hr; subst hr
    have hst' : StatAt ps req es res1 := by
      simp only [ProgRun.ResR] at hst; exact hst
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, ht0, gt_iff_lt,
      lt_self_iff_false, ↓reduceIte]
    obtain ⟨x, hx, hpost⟩ := of_spec (scan_spec effects res1 hst' helen hmax heff (empty _)
      (empty _) (empty _) rfl rfl rfl)
    obtain ⟨r', P, F, Er⟩ := x
    simp only [hx, Std.bind_ok, uncurry_apply_pair]
    rw [WP.spec_ok]
    exact runPost_of_scan hpost _ _ _ _ _ _
  · simp only at hoom; subst hoom
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, RunPost]

/-- `is_authorized` and `is_authorized_f` are the same function when the fuel is the length of the
    program (two separate bodies in the kernel). -/
theorem is_authorized_eq_f {E : Type} (EI : exec.Entities E) (p : prog.Program)
    (lk : links.KLinks) (lx : links.KLinkIndex) (effects : alloc.vec.Vec Std.U8)
    (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E) (wk : alloc.vec.Vec Std.U8)
    (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized EI p lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring =
    authz.is_authorized_f EI p (alloc.vec.Vec.len p.ops) lk lx effects st rq vars ents wk stack refs
      fields res tres permits forbids erroring := by
  unfold authz.is_authorized authz.is_authorized_f
  simp only [ProgRun.exec_prog_eq_f]

/-- The run of the full program and the loop over its slots, in `is_authorized`, on a set
    without templates and links. -/
theorem is_authorized_run {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hll : lk.links.val = [])
    (effects : alloc.vec.Vec Std.U8)
    (hexec : FullProgOK EI p st rq vars ents (alloc.vec.Vec.len effects)
      (ps.map (fun q => IR.stat q.toExpr req es)).toArray)
    (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized EI p lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ RunPost ps req es ⦄ := by
  rw [is_authorized_eq_f]
  exact is_authorized_run_f EI ps lk lx hlt hll effects ((FullProgOK_iff_f ..).1 hexec) helen hmax heff
    wk stack refs fields res tres permits forbids erroring

/-- `RunPost` gives `AuthzPost`. -/
theorem authzPost_of_run {ps : List Policy} {req : Request} {es : Entities} (hmax : ps.length < 2^32)
    (out : AuthzOut) (h : RunPost ps req es out) : AuthzPost ps req es out := by
  have hl := idxs_range (n := ps.length) (by omega)
  obtain ⟨hlive, hdead⟩ := all_live (req := req) (es := es) hl
  obtain ⟨r, _, _, _, _, _, _, P, F, Er⟩ := out
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun allow hr => ?_⟩
  obtain ⟨hP, hF, hE, hallow⟩ := h2 allow hr
  have hPs : satisfiedPolicies .permit ps req es = Set.make (P.val.map (fun k => ps[k.val]!.id)) := by
    unfold satisfiedPolicies; apply make_eq_of_mem; intro x
    rw [hP]; exact (mem_sat_iff hlive hdead .permit x).symm
  have hFs : satisfiedPolicies .forbid ps req es = Set.make (F.val.map (fun k => ps[k.val]!.id)) := by
    unfold satisfiedPolicies; apply make_eq_of_mem; intro x
    rw [hF]; exact (mem_sat_iff hlive hdead .forbid x).symm
  have hEs : errorPolicies ps req es = Set.make (Er.val.map (fun x => ps[x.1.val]!.id)) := by
    unfold errorPolicies; apply make_eq_of_mem; intro x
    rw [hE]; exact (mem_err_iff hlive hdead x).symm
  have hdec : (isAuthorized req es ps).decision = .allow ↔ F.val = [] ∧ P.val ≠ [] := by
    unfold isAuthorized
    simp only [hPs, hFs]
    by_cases hf : F.val = [] <;> by_cases hp : P.val = [] <;> simp [hf, hp]
  refine ⟨hallow.trans hdec.symm, ?_, ?_, ?_⟩
  · unfold isAuthorized
    simp only [hPs, hFs]
    by_cases ha : allow = true
    · have := hallow.mp ha
      simp [ha, this.1, this.2]
    · have : ¬ (F.val = [] ∧ P.val ≠ []) := fun h => ha (hallow.mpr h)
      have ha' : allow = false := by simpa using ha
      by_cases hf : F.val = []
      · have hp : P.val = [] := by simpa [hf] using this
        simp [ha', hf, hp]
      · simp [ha', hf]
  · unfold isAuthorized
    simp only [hEs]
    split <;> rfl
  · intro x hx
    rw [hE] at hx
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hx
    obtain ⟨h1, h2⟩ := errOf_some hk
    rw [h1]; exact h2

/-- The postcondition of `is_authorized_ordered`: the three vectors, mapped to policy ids, are
    Cedar's lists before `Set.make`. -/
def OrderedPost (ps : List Policy) (req : Request) (es : Entities) (r : AuthzOut) : Prop :=
  ∀ allow, r.1 = .Ok allow →
    r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
      ps.filterMap (satisfiedWithEffect .permit · req es) ∧
    r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
      ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
    r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
      ps.filterMap (errored · req es)

/-- Returns the vector of the indices of the permit policies that are satisfied, in the result
    `r` of `authz.is_authorized`. -/
abbrev permitsOf (r : AuthzOut) : alloc.vec.Vec Std.U32 := r.2.2.2.2.2.2.2.1

/-- Returns the vector of the indices of the forbid policies that are satisfied, in the result
    `r` of `authz.is_authorized`. -/
abbrev forbidsOf (r : AuthzOut) : alloc.vec.Vec Std.U32 := r.2.2.2.2.2.2.2.2.1

/-- Returns the vector of the indices of the policies whose evaluation errors, with the error,
    in the result `r` of `authz.is_authorized`. -/
abbrev erroringOf (r : AuthzOut) : alloc.vec.Vec (Std.U32 × prog.CedarError) :=
  r.2.2.2.2.2.2.2.2.2

/-- We say that the result `r` of `authz.is_authorized` is *Cedar's full response* on the
    policies `ps`, the request `req` and the entities `es` if `r` satisfies `AuthzPost ps req es`
    (every VM failure is `OutOfMemory`, and on `Ok allow` the decision, the determining policies
    and the erroring policies are those of `isAuthorized req es ps`) and, on `Ok allow`, the
    vectors `permitsOf r`, `forbidsOf r` and `erroringOf r`, mapped to policy ids, are Cedar's
    lists of the satisfied permits, the satisfied forbids and the erroring policies of `ps`,
    before `Set.make` and in the same order. -/
abbrev FullPost (ps : List Policy) (req : Request) (es : Entities) (r : AuthzOut) : Prop :=
  AuthzPost ps req es r ∧
    ∀ allow, r.1 = .Ok allow →
      (permitsOf r).val.map (fun k => ps[k.val]!.id) =
        ps.filterMap (satisfiedWithEffect .permit · req es) ∧
      (forbidsOf r).val.map (fun k => ps[k.val]!.id) =
        ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
      (erroringOf r).val.map (fun x => ps[x.1.val]!.id) =
        ps.filterMap (errored · req es)

/-- We say that the result `r` of `authz.decide` (its first component is the decision, the
    others are the scratch vectors of type `α`) is *Cedar's decision* on the policies `ps`, the
    request `req` and the entities `es` if every VM failure is `OutOfMemory` and, on `Ok allow`,
    `allow` is `true` exactly when the decision of `isAuthorized req es ps` is `allow`. -/
abbrev DecisionPost {α : Type} (ps : List Policy) (req : Request) (es : Entities)
    (r : core.result.Result Bool exec.VmFailure × α) : Prop :=
  (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
    (∀ allow, r.1 = .Ok allow → (allow = true ↔ (isAuthorized req es ps).decision = .allow))

/-- `RunPost` gives `OrderedPost`. -/
theorem orderedPost_of_run {ps : List Policy} {req : Request} {es : Entities}
    (hmax : ps.length < 2^32) (out : AuthzOut) (h : RunPost ps req es out) :
    OrderedPost ps req es out := by
  have hl := idxs_range (n := ps.length) (by omega)
  obtain ⟨hlive, hdead⟩ := all_live (req := req) (es := es) hl
  have hsorted : (idxs 0 ps.length).Pairwise (fun a b => a.val < b.val) :=
    List.pairwise_map.mp (hl ▸ List.pairwise_lt_range)
  obtain ⟨r, _, _, _, _, _, _, P, F, Er⟩ := out
  intro allow hr
  obtain ⟨hP, hF, hE, -⟩ := h.2 allow hr
  have hsat : ∀ eff p, evaluate p.toExpr req es = .ok (.prim (.bool false)) →
      satisfiedWithEffect eff p req es = none := by
    intro eff p h; simp [satisfiedWithEffect, satisfied, h]
  have herr : ∀ p, evaluate p.toExpr req es = .ok (.prim (.bool false)) →
      errored p req es = none := by
    intro p h; simp [errored, hasError, h]
  refine ⟨?_, ?_, ?_⟩
  · show P.val.map _ = _
    rw [hP, filter_sat_map, filterMap_live _ (hsat .permit) hsorted hlive hdead]
  · show F.val.map _ = _
    rw [hF, filter_sat_map, filterMap_live _ (hsat .forbid) hsorted hlive hdead]
  · show Er.val.map _ = _
    rw [hE, filterMap_err_map, filterMap_live _ herr hsorted hlive hdead]

/-- **`is_authorized` computes Cedar's `isAuthorized`.** On a set without templates and links,
    if the full program `p` computes the statuses of the policies (`FullProgOK`), there is one
    effect byte per policy, `PERMIT` exactly for a permit, and fewer than `2^32` policies, then
    `is_authorized` returns and satisfies `AuthzPost`. -/
theorem is_authorized_correct {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hll : lk.links.val = [])
    (effects : alloc.vec.Vec Std.U8)
    (hexec : FullProgOK EI p st rq vars ents (alloc.vec.Vec.len effects)
      (ps.map (fun q => IR.stat q.toExpr req es)).toArray)
    (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized EI p lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ AuthzPost ps req es ⦄ :=
  WP.spec_mono (is_authorized_run EI ps lk lx hlt hll effects hexec helen hmax heff wk stack refs fields
    res tres permits forbids erroring) (authzPost_of_run hmax)

/-- The vectors `is_authorized` returns are, mapped to policy ids, exactly Cedar's lists before
    `Set.make`: the `filterMap` of `satisfiedWithEffect` and `errored` over `ps`, in the order of
    `ps`. -/
theorem is_authorized_ordered {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hll : lk.links.val = [])
    (effects : alloc.vec.Vec Std.U8)
    (hexec : FullProgOK EI p st rq vars ents (alloc.vec.Vec.len effects)
      (ps.map (fun q => IR.stat q.toExpr req es)).toArray)
    (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized EI p lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ OrderedPost ps req es ⦄ :=
  WP.spec_mono (is_authorized_run EI ps lk lx hlt hll effects hexec helen hmax heff wk stack refs fields
    res tres permits forbids erroring) (orderedPost_of_run hmax)


/-- **`is_authorized_f` computes Cedar's `isAuthorized`.** On a set without templates and links,
    if the full program `p` computes the statuses of the policies in at most `F` steps
    (`FullProgOK_f`), there is one
    effect byte per policy, `PERMIT` exactly for a permit, and fewer than `2^32` policies, then
    `is_authorized_f` returns, for the fuel `F` of the program run, and satisfies `AuthzPost`. -/
theorem is_authorized_correct_f {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {F : Std.Usize}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hll : lk.links.val = [])
    (effects : alloc.vec.Vec Std.U8)
    (hexec : FullProgOK_f EI p F st rq vars ents (alloc.vec.Vec.len effects)
      (ps.map (fun q => IR.stat q.toExpr req es)).toArray)
    (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized_f EI p F lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ AuthzPost ps req es ⦄ :=
  WP.spec_mono (is_authorized_run_f EI ps lk lx hlt hll effects hexec helen hmax heff wk stack refs fields
    res tres permits forbids erroring) (authzPost_of_run hmax)

/-- The vectors `is_authorized` returns are, mapped to policy ids, exactly Cedar's lists before
    `Set.make`: the `filterMap` of `satisfiedWithEffect` and `errored` over `ps`, in the order of
    `ps`. -/
theorem is_authorized_ordered_f {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {F : Std.Usize}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hll : lk.links.val = [])
    (effects : alloc.vec.Vec Std.U8)
    (hexec : FullProgOK_f EI p F st rq vars ents (alloc.vec.Vec.len effects)
      (ps.map (fun q => IR.stat q.toExpr req es)).toArray)
    (helen : effects.length = ps.length) (hmax : ps.length < 2^32)
    (heff : ∀ k (hk : k < ps.length), (effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized_f EI p F lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ OrderedPost ps req es ⦄ :=
  WP.spec_mono (is_authorized_run_f EI ps lk lx hlt hll effects hexec helen hmax heff wk stack refs fields
    res tres permits forbids erroring) (orderedPost_of_run hmax)

/-! ### `decide` -/

/-- The one slot of a run of a decision program, read as a decision. -/
theorem slot_decision {res1 : alloc.vec.Vec Std.U8} {b : Bool}
    (hst : ProgRun.ResR res1 #[if b then 1 else 0]) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) res1 0#usize =
      Result.ok x ∧ (x = 1#u8 ↔ b = true) := by
  simp only [ProgRun.ResR] at hst
  have hl : res1.val.length = 1 := by have := congrArg List.length hst; simpa using this
  obtain ⟨x, hx⟩ : ∃ x, res1.val = [x] := by
    match h : res1.val, hl with
    | [x], _ => exact ⟨x, rfl⟩
  rw [hx] at hst
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hst
  refine ⟨x, ?_, ?_⟩
  · rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, hx]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst
      have : x = 0#u8 := toU8_inj (by rw [hst]; rfl)
      simp [this]
    · simp only [↓reduceIte] at hst
      have : x = 1#u8 := toU8_inj (by rw [hst]; rfl)
      simp [this]

/-- **`decide` computes Cedar's decision.** On a set without templates, if the decision
    program `p` leaves in its one slot `1` exactly when Cedar allows (or runs out of memory),
    `decide` returns, with any index `ix` (which it does not read), every VM failure is `OutOfMemory`, and on `Ok allow`, `allow` is Cedar's
    decision. -/
theorem decide_correct {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (ps : List Policy) (lk : links.KLinks) (ix : links.KLinkIndex) (hlt : lk.templates.val = [])
    (hexec : FullProgOK EI p st rq vars ents 1#usize
      #[if (isAuthorized req es ps).decision = .allow then 1 else 0])
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8) :
    authz.decide EI p lk ix st rq vars ents wk stack refs fields res tres ⦃ r =>
      (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
      (∀ allow, r.1 = .Ok allow →
        (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄ := by
  have ht0 : alloc.vec.Vec.len lk.templates = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [hlt]
  unfold authz.decide
  apply WP.spec_bind (hexec wk stack refs fields res)
  rintro ⟨r, wk1, stack1, refs1, fields1, res1⟩ h
  rcases h with ⟨hr, hst⟩ | hoom
  · simp only at hr; subst hr
    have hst' : ProgRun.ResR res1
        #[if decide ((isAuthorized req es ps).decision = .allow) then 1 else 0] := by
      simpa using hst
    obtain ⟨x, hx, hxe⟩ := slot_decision hst'
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hx, Std.bind_ok,
      ht0, ↓reduceIte]
    rw [WP.spec_ok]
    refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    simpa using hxe
  · simp only at hoom; subst hoom
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end CedarxProofs.Authz
