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
  CedarxSpec.Thm.VM.SimSets — `SimOK` for the set and record opcodes:
  `contains` (`setcon`), `containsAll` (`setall`), `containsAny` (`setany`),
  `mem` (`inuids`), `mkSet n` (`mkset_`) and `mkRecord ks` (`mkrec_`).

  An operand of the wrong shape makes the abstract step fault (the `*_err`
  lemmas). Otherwise the packed result comes from the adequacy lemmas of
  Thm/VM/ValCorrEq.lean (`setMem`, `setSubset`, `anyInSet`), the store query
  `StoreCorr.memUid_eq`, and `anyMemUid_iff` here for `in` on a set of UIDs.

  `mkSet n` and `mkRecord ks` use the builder lemmas of Thm/VM/ValCorrCopy.lean
  (`collectRefsP_vcorr`, `mkSet_vcorr`, `mkRec_vcorr`), which take the `Fits`
  bound on the arena the step produces.

  `popN n` returns the top `n` values in push order; they are the cells
  `sp - n .. sp - 1` (`stackRel_split`).
-/
module

public import CedarxSpec.Thm.VM.SimFrame
import CedarxSpec.Thm.VM.SimScalar
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Exec.Store
import all CedarxSpec.Thm.VM.ValCorr
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrBasic
import all CedarxSpec.Thm.VM.ValCorrCopy
import all CedarxSpec.Thm.VM.ArenaWF
import all CedarxSpec.Thm.VM.StoreCorr

namespace Cedarx.Simulate

open Cedar.Spec
open Cedar.Data
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### Wrong operand shapes -/

private theorem apply₂_contains_err {v₁ v₂ : Value} (es : Entities) (h : ∀ s, v₁ ≠ .set s) :
    apply₂ .contains v₁ v₂ es = .error .typeError := by
  unfold apply₂; split <;> simp_all

private theorem apply₂_containsAll_err {v₁ v₂ : Value} (es : Entities)
    (h : ¬ ∃ s₁ s₂, v₁ = .set s₁ ∧ v₂ = .set s₂) :
    apply₂ .containsAll v₁ v₂ es = .error .typeError := by
  unfold apply₂; split <;> simp_all

private theorem apply₂_containsAny_err {v₁ v₂ : Value} (es : Entities)
    (h : ¬ ∃ s₁ s₂, v₁ = .set s₁ ∧ v₂ = .set s₂) :
    apply₂ .containsAny v₁ v₂ es = .error .typeError := by
  unfold apply₂; split <;> simp_all

private theorem apply₂_mem_err₁ {v₁ v₂ : Value} (es : Entities) (h : ∀ u, v₁ ≠ .prim (.entityUID u)) :
    apply₂ .mem v₁ v₂ es = .error .typeError := by
  unfold apply₂; split <;> simp_all

private theorem apply₂_mem_err₂ {u : EntityUID} {v₂ : Value} (es : Entities)
    (hu : ∀ u', v₂ ≠ .prim (.entityUID u')) (hs : ∀ s, v₂ ≠ .set s) :
    apply₂ .mem (.prim (.entityUID u)) v₂ es = .error .typeError := by
  unfold apply₂; split <;> simp_all

/-! ### Small facts -/

private theorem cell_set {a : Arena} {s : Set Value} {t : UInt8} {p : UInt64}
    (h : CellCorr a (.set s) t p) : t = TAG_SET ∧ VCorr a (.set s) p.toUInt32 := by
  simpa [CellCorr, valTag] using h

private theorem cell_uid {a : Arena} {u : EntityUID} {t : UInt8} {p : UInt64}
    (h : CellCorr a (.prim (.entityUID u)) t p) : t = TAG_UID ∧ VCorr a (.prim (.entityUID u)) p.toUInt32 := by
  simpa [CellCorr, valTag] using h

private theorem fbool_res {b : Bool} {x : FBool} (h : x = FBool.ofBool b) :
    (x == .yes) = b := by
  subst h; cases b <;> rfl

/-! ### Set opcodes without arena growth -/

public theorem sim_containsAll : SimOK .containsAll := by
  sim_intro_env
  simp only [toPInstr, exec1, binary]
  sim_bin
  rcases Classical.em (∃ s₁ s₂, v₁ = .set s₁ ∧ v₂ = .set s₂) with ⟨s₁, s₂, rfl, rfl⟩ | hn
  case inr => rw [apply₂_containsAll_err _ hn, finish_fault]; exact stepRel_fault _
  obtain ⟨-, hv₁⟩ := cell_set h₁
  obtain ⟨-, hv₂⟩ := cell_set h₂
  have heq := setSubset_vcorr_vmFuel hc₂ hc₁ hv₂ hv₁ (Nat.le_refl (arena.size * arena.size + 1))
  simp only [apply₂, finish, erase_prim, stepInstr, Nat.add_sub_cancel, sub_two, heq]
  have hne : FBool.ofBool (s₂.subset s₁) ≠ .outOfFuel := by
    cases (s₂.subset s₁) <;> simp [FBool.ofBool]
  split
  · next h => exact absurd h hne
  · simp only [StepRel, fbool_res rfl]
    exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)

public theorem sim_containsAny : SimOK .containsAny := by
  sim_intro_env
  simp only [toPInstr, exec1, binary]
  sim_bin
  rcases Classical.em (∃ s₁ s₂, v₁ = .set s₁ ∧ v₂ = .set s₂) with ⟨s₁, s₂, rfl, rfl⟩ | hn
  case inr => rw [apply₂_containsAny_err _ hn, finish_fault]; exact stepRel_fault _
  obtain ⟨-, hv₁⟩ := cell_set h₁
  obtain ⟨-, hv₂⟩ := cell_set h₂
  have heq := anyInSet_vcorr_vmFuel hc₁ hc₂ hv₁ hv₂ (Nat.le_refl (arena.size * arena.size + 1))
  simp only [apply₂, finish, erase_prim, stepInstr, Nat.add_sub_cancel, sub_two, heq]
  have hne : FBool.ofBool (s₁.intersects s₂) ≠ .outOfFuel := by
    cases (s₁.intersects s₂) <;> simp [FBool.ofBool]
  split
  · next h => exact absurd h hne
  · simp only [StepRel, fbool_res rfl]
    exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)

/-! ### `contains` -/

public theorem sim_contains : SimOK .contains := by
  sim_intro_env
  simp only [toPInstr, exec1, binary]
  sim_bin
  by_cases hs : ∃ s, v₁ = .set s
  case neg =>
    rw [apply₂_contains_err _ (fun s e => hs ⟨s, e⟩), finish_fault]; exact stepRel_fault _
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨-, hv₁⟩ := cell_set h₁
  simp only [toPInstr, apply₂, finish, erase_prim, stepInstr, Nat.add_sub_cancel, sub_two] at hfit ⊢
  have hext := ensureRef_extends arena (tags.get! (rest.length + 1)) (pays[rest.length + 1]!)
  have hE := ensureRef_vcorr h₂
  generalize ensureRef arena (tags.get! (rest.length + 1)) (pays[rest.length + 1]!) = E
    at hfit hext hE ⊢
  obtain ⟨ar, pe⟩ := E
  simp only at hfit hext hE ⊢
  cases hf : ar.fits
  · simp only [Bool.false_eq_true, ite_false, StepRel]
  simp only [hf, ite_true] at hfit ⊢
  have har : ar.size < UInt32.size := by
    simp only [Arena.size]; split at hfit <;> simpa [Fits] using hfit
  obtain ⟨hve, htag⟩ := hE har
  rw [← htag]
  have heq := setMem_vcorr_vmFuel hc₁ hc₂ (VCorr.extend hext _ _ hv₁) hve
    (Nat.le_refl (ar.size * ar.size + 1))
  rw [heq]
  have hne : FBool.ofBool (s.contains v₂) ≠ .outOfFuel := by
    cases (s.contains v₂) <;> simp [FBool.ofBool]
  split
  · next h => exact absurd h hne
  · simp only [StepRel, fbool_res rfl]
    exact rel_put hts hps (by omega) (hrest.extend hext) (hl.extend hext) (cell_bool _)
      (canonical_prim _)

/-! ### `in` -/

/-- `anyMemUid` from `j` finds an element `k ≥ j` of the set passing `memUid`. -/
private theorem anyMemUid_iff (a : Arena) (store : Store) (st se : String) (rs : Ref) (n : Nat) :
    ∀ j, anyMemUid a store st se rs n j = true ↔
      ∃ k, j ≤ k ∧ k < n ∧
        store.memUid st se (a.readUidType (a.setElem rs k)) (a.readUidEid (a.setElem rs k)) = true := by
  intro j
  induction hk : n - j generalizing j with
  | zero =>
    rw [anyMemUid]
    have hj : j ≥ n := by omega
    simp only [hj, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨k, h1, h2, -⟩; omega
  | succ m ih =>
    rw [anyMemUid]
    have hj : ¬ j ≥ n := by omega
    simp only [hj, ↓reduceDIte]
    split
    · next hm => exact ⟨fun _ => ⟨j, Nat.le_refl _, by omega, hm⟩, fun _ => rfl⟩
    · next hm =>
      rw [ih (j + 1) (by omega)]
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, by omega, h2, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        by_cases hkj : k = j
        · subst hkj; simp_all
        · exact ⟨k, by omega, h2, h3⟩

private theorem asEntityUID_ok {v : Value} {u : EntityUID} (h : v.asEntityUID = .ok u) :
    v = .prim (.entityUID u) := by
  unfold Value.asEntityUID at h; split at h <;> simp_all

/-- When every element of `ws` is a UID, `mapM asEntityUID` lists exactly those
    UIDs. -/
private theorem mapM_asEntityUID : ∀ (ws : List Value) (us : List EntityUID),
    ws.mapM Value.asEntityUID = .ok us →
    (∀ w ∈ ws, ∃ u, w = .prim (.entityUID u)) ∧ (∀ u, u ∈ us ↔ Value.prim (.entityUID u) ∈ ws)
  | [], us, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | w :: ws, us, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · simp at h
    · next u hu =>
      split at h
      · simp at h
      · next us' hus =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hw := asEntityUID_ok hu
        subst hw
        obtain ⟨h1, h2⟩ := mapM_asEntityUID ws us' hus
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨u, rfl⟩
          · exact h1 x hx
        · intro u'
          simp only [List.mem_cons, h2, Value.prim.injEq, Prim.entityUID.injEq]

/-- `inₛ` on a set of UIDs; on any other set it is a `typeError`. -/
private theorem inₛ_cases (u₁ : EntityUID) (ws : List Value) (es : Entities) :
    inₛ u₁ (Set.mk ws) es = .error .typeError ∨
    ((∀ w ∈ ws, ∃ u, w = .prim (.entityUID u)) ∧
      ∃ b : Bool, inₛ u₁ (Set.mk ws) es = .ok (.prim (.bool b)) ∧
        (b = true ↔ ∃ u, Value.prim (.entityUID u) ∈ ws ∧ inₑ u₁ u es = true)) := by
  unfold inₛ Set.mapOrErr
  simp only [Set.elts]
  cases hm : ws.mapM Value.asEntityUID with
  | error e => left; rfl
  | ok us =>
    right
    obtain ⟨h1, h2⟩ := mapM_asEntityUID ws us hm
    refine ⟨h1, (Set.make us).any (inₑ u₁ · es), rfl, ?_⟩
    simp only [Set.any, List.any_eq_true]
    constructor
    · rintro ⟨u, hu, hin⟩
      exact ⟨u, (h2 u).mp ((Set.mem_make u us).mp ((Set.mem_elts_iff_mem_set _ _).mp hu)), hin⟩
    · rintro ⟨u, hu, hin⟩
      exact ⟨u, (Set.mem_elts_iff_mem_set _ _).mpr ((Set.mem_make u us).mpr ((h2 u).mpr hu)), hin⟩

public theorem sim_mem : SimOK .mem := by
  sim_intro_env
  simp only [toPInstr, exec1, binary]
  sim_bin
  by_cases hu : ∃ u, v₁ = .prim (.entityUID u)
  case neg =>
    rw [apply₂_mem_err₁ _ (fun u e => hu ⟨u, e⟩), finish_fault]; exact stepRel_fault _
  obtain ⟨u₁, rfl⟩ := hu
  obtain ⟨-, hv₁⟩ := cell_uid h₁
  simp only [VCorr, UidAt] at hv₁
  obtain ⟨-, -, -, hty₁, heid₁⟩ := hv₁
  simp only [stepInstr, Nat.add_sub_cancel, sub_two, hty₁, heid₁]
  by_cases hu₂ : ∃ u, v₂ = .prim (.entityUID u)
  · obtain ⟨u₂, rfl⟩ := hu₂
    obtain ⟨ht₂, hv₂⟩ := cell_uid h₂
    simp only [VCorr, UidAt] at hv₂
    obtain ⟨-, -, -, hty₂, heid₂⟩ := hv₂
    simp only [ht₂, beq_self_eq_true, ↓reduceIte, hty₂, heid₂, memUid_eq henv.store, apply₂,
      finish, erase_prim, StepRel]
    exact rel_put hts hps (by omega) hrest hl (cell_bool _) (canonical_prim _)
  by_cases hs : ∃ s, v₂ = .set s
  case neg =>
    rw [apply₂_mem_err₂ _ (fun u e => hu₂ ⟨u, e⟩) (fun s e => hs ⟨s, e⟩), finish_fault]
    exact stepRel_fault _
  obtain ⟨⟨ws⟩, rfl⟩ := hs
  obtain ⟨ht₂, hv₂⟩ := cell_set h₂
  have hne : (TAG_SET == TAG_UID) = false := by decide
  simp only [ht₂, hne, Bool.false_eq_true, ↓reduceIte, apply₂]
  rcases inₛ_cases u₁ ws env.es with he | ⟨huids, b, hb, hiff⟩
  · rw [he, finish_fault]; exact stepRel_fault _
  rw [hb]
  simp only [finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl (cell_bool_of_eq (Bool.eq_iff_iff.mpr ?_)) (canonical_prim _)
  rw [hiff, anyMemUid_iff]
  obtain ⟨-, hcnt, hel, hcov⟩ := hv₂.set_inv
  constructor
  · rintro ⟨k, -, hk, hm⟩
    obtain ⟨y, hy, hyv⟩ := hel k hk
    obtain ⟨u, rfl⟩ := huids y hy
    simp only [VCorr, UidAt] at hyv
    obtain ⟨-, -, -, hty, heid⟩ := hyv
    rw [hty, heid, memUid_eq henv.store] at hm
    exact ⟨u, hy, hm⟩
  · rintro ⟨u, hu, hin⟩
    obtain ⟨k, hk, hyv⟩ := hcov _ hu
    simp only [VCorr, UidAt] at hyv
    obtain ⟨-, -, -, hty, heid⟩ := hyv
    exact ⟨k, Nat.zero_le _, hk, by rw [hty, heid, memUid_eq henv.store]; exact hin⟩

/-! ### `mkset_` -/

public theorem sim_mkSet (n : Nat) : SimOK (.mkSet n) := by
  sim_intro_env
  simp only [toPInstr, exec1]
  by_cases hn : n ≤ stk.length
  case neg => simp [popN, hn, stepRel_fault]
  obtain ⟨xs, rest, rfl, rfl⟩ : ∃ xs rest, stk = xs ++ rest ∧ xs.length = n :=
    ⟨stk.take n, stk.drop n, (List.take_append_drop n stk).symm, by simp; omega⟩
  rw [popN_append]
  obtain ⟨hcells, hcs, hrest⟩ := stackRel_split xs rest hst
  simp only [toPInstr, stepInstr, List.length_append, Nat.add_sub_cancel_left] at hfit ⊢
  have hfin := collectRefsP_extends tags pays xs.length arena rest.length []
  have hcol := collectRefsP_vcorr (tags := tags) (pays := pays) xs.reverse arena rest.length [] []
    trivial hcells
  simp only [List.length_reverse, List.reverse_nil, List.nil_append] at hcol
  generalize hC : collectRefsP arena tags pays rest.length xs.length [] = C at hfit hfin hcol ⊢
  obtain ⟨a₁, rs⟩ := C
  simp only at hfit hfin hcol ⊢
  have ha₁ : a₁.size < UInt32.size := by
    simp only [Arena.size]; split at hfit
    · split at hfit <;> simpa [Fits] using hfit
    · split at hfit <;>
        (simp only [Fits] at hfit; exact Nat.lt_of_le_of_lt (pushSet_extends a₁ _).1 hfit)
  have hcs' : ∀ v ∈ xs.reverse, Canonical v := fun v hv => hcs v (List.mem_reverse.mp hv)
  obtain ⟨refs', hd, hpe, hpv, hcan⟩ := mkSet_vcorr (hcol ha₁) hcs' (Nat.le_refl _)
  rw [hd] at hfit ⊢
  cases hf : (a₁.pushSet refs').1.fits
  · simp only [hf, Bool.false_eq_true, ite_false, StepRel]
  simp only [hf, ite_true, Fits] at hfit
  simp only [hf, ite_true, StepRel]
  have he := Extends.trans hfin hpe
  exact rel_put hts hps (by simp at hlen; omega) (hrest.extend he) (hl.extend he)
    (cell_of_vcorr (show TAG_SET ≠ TAG_BOOL by decide) rfl
      (hpv hfit)) hcan

/-! ### `mkrec_` -/

private theorem keepFirst_length : ∀ (seen ks : List String), (keepFirst seen ks).length = ks.length
  | _, [] => rfl
  | seen, k :: ks => by
    simp only [keepFirst]
    split <;> simp [keepFirst_length]

public theorem sim_mkRecord (ks : List Attr) : SimOK (.mkRecord ks) := by
  sim_intro_env
  simp only [toPInstr, exec1]
  by_cases hn : ks.length ≤ stk.length
  case neg => simp [popN, hn, stepRel_fault]
  obtain ⟨xs, rest, rfl, hxl⟩ : ∃ xs rest, stk = xs ++ rest ∧ xs.length = ks.length :=
    ⟨stk.take ks.length, stk.drop ks.length, (List.take_append_drop _ stk).symm, by simp; omega⟩
  rw [← hxl, popN_append]
  obtain ⟨hcells, hcs, hrest⟩ := stackRel_split xs rest hst
  simp only [toPInstr, stepInstr, keepFirst_length, ← hxl, List.length_append,
    Nat.add_sub_cancel_left] at hfit ⊢
  generalize hB : buildRecFieldsP arena tags pays (keepFirst [] ks) rest.length = B at hfit ⊢
  obtain ⟨a₁, fs⟩ := B
  simp only at hfit ⊢
  cases hf : (a₁.pushRec fs).1.fits
  · simp only [Bool.false_eq_true, ite_false, StepRel]
  simp only [hf, ite_true, Fits] at hfit ⊢
  obtain ⟨he, hpv, hcan⟩ := mkRec_vcorr (by simp [hxl]) hcells
    (fun v hv => hcs v (List.mem_reverse.mp hv)) hB hfit
  simp only [StepRel]
  exact rel_put hts hps (by simp at hlen; omega) (hrest.extend he) (hl.extend he)
    (cell_of_vcorr (show TAG_REC ≠ TAG_BOOL by decide) rfl hpv) hcan

end Cedarx.Simulate
