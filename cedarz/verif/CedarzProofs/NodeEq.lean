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

import CedarzProofs.Hash
import KernelProofs.SchemaCheck

/-!
# Comparing nodes

`node_eq` compares two nodes: literals by the values of their cells (`cell_eq`), other nodes by
their constructors, ids, bytes and operators. `node_eq_spec` says it decides whether the two
nodes are the same term, when their children are ids of a canonical arena; `NodeR.inj` says
two nodes other than literals that are the same term are the same node, so they get the same
hash (`node_hash_eq`).
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

theorem vec_ext {α : Type} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b :=
  alloc.vec.Vec.ext a b h

/-- Agreement of two lists from index `i` on, up to the length of the first. -/
def AgreeFrom {α : Type} (a b : List α) (i : Nat) : Prop :=
  ∀ j (hj : j < a.length), i ≤ j → ∃ h : j < b.length, a[j] = b[j]

theorem agree_eq {α : Type} {a b : List α} (hl : a.length = b.length) :
    AgreeFrom a b 0 ↔ a = b := by
  constructor
  · intro h
    apply List.ext_getElem hl
    intro j h1 h2
    obtain ⟨_, e⟩ := h j h1 (Nat.zero_le _)
    exact e
  · rintro rfl j hj _; exact ⟨hj, rfl⟩

/-- The shape of the four comparison loops: the elements from `i` on agree when `cmp` says so
    at each index. -/
theorem agree_step {α : Type} {a b : List α} {i : Nat} (hi : i < a.length) (hb : i < b.length) :
    AgreeFrom a b i ↔ a[i] = b[i] ∧ AgreeFrom a b (i + 1) := by
  constructor
  · intro h
    obtain ⟨_, e⟩ := h i hi (le_refl _)
    exact ⟨e, fun j h2 h1 => h j h2 (by omega)⟩
  · rintro ⟨e, h⟩ j h2 h1
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨hb, e⟩
    · exact h j h2 h1

theorem agree_end {α : Type} {a b : List α} {i : Nat} (hi : a.length ≤ i) : AgreeFrom a b i :=
  fun j h2 h1 => absurd h2 (by omega)

theorem agree_short {α : Type} {a b : List α} {i : Nat} (hi : i < a.length) (hb : b.length ≤ i) :
    ¬ AgreeFrom a b i := by
  intro h; obtain ⟨h', _⟩ := h i hi (le_refl _); omega

/-! ### The loops -/

/-- `vbytes_eq` is equality of the bytes (a `memcmp`, `schema::same_bytes`). -/
theorem vbytes_eq_spec (a b : alloc.vec.Vec Std.U8) :
    term.vbytes_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold term.vbytes_eq
  simp only
  split
  · rename_i hl
    have hl' : a.val.length = b.val.length := by
      have := congrArg (·.val) hl; simpa [alloc.vec.Vec.len_val] using this
    apply WP.spec_mono (SchemaCheck.same_bytes_spec a 0#usize b 0#usize _)
    intro r hr
    rw [hr]
    simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, List.drop_zero, alloc.vec.Vec.len_val,
      alloc.vec.Vec.length]
    constructor
    · rintro ⟨-, -, e⟩
      apply vec_ext
      rw [List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)] at e
      exact e
    · rintro rfl; exact ⟨le_refl _, le_refl _, rfl⟩
  · rename_i hl
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro rfl; exact hl rfl

theorem ids_eq_from_loop_spec (a b : alloc.vec.Vec Std.U32) :
    ∀ (k : Nat) (i : Std.Usize), a.val.length - i.val = k →
      term.ids_eq_from_loop a b i ⦃ r => (r = true ↔ AgreeFrom a.val b.val i.val) ⦄ := by
  have ha : a.val.length ≤ Usize.max := a.property
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [term.ids_eq_from_loop]
    have : ¬ i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok, true_iff]
    exact agree_end (by omega)
  | succ k ih =>
    intro i hk
    rw [term.ids_eq_from_loop]
    have hlt : i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [hlt, ↓reduceIte]
    by_cases hb : i.val < b.val.length
    · have : ¬ i ≥ alloc.vec.Vec.len b := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, index_ok a i (by omega), index_ok b i hb, bind_ok]
      rw [agree_step (by omega) hb]
      split
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro e; simp [e] at hne
      · rename_i heq
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        step as ⟨i1, hi1⟩
        apply WP.spec_mono (ih i1 (by omega))
        intro r hr
        rw [hr, show i1.val = i.val + 1 by omega]
        simp [heq]
    · have : i ≥ alloc.vec.Vec.len b := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
      exact agree_short (by omega) (by omega)

theorem ids_eq_spec (a b : alloc.vec.Vec Std.U32) :
    term.ids_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold term.ids_eq
  simp only
  split
  · rename_i hl
    have hl' : a.val.length = b.val.length := by
      have := congrArg (·.val) hl; simpa [alloc.vec.Vec.len_val] using this
    unfold term.ids_eq_from
    apply WP.spec_mono (ids_eq_from_loop_spec a b _ 0#usize rfl)
    intro r hr
    rw [hr, show (0#usize : Std.Usize).val = 0 by rfl, agree_eq hl']
    exact ⟨vec_ext, fun h => h ▸ rfl⟩
  · rename_i hl
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro rfl; exact hl rfl

theorem pat_elem_eq_spec (a b : prog.PatElem) :
    term.pat_elem_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold term.pat_elem_eq
  cases a <;> cases b <;> simp

theorem pat_eq_from_loop_spec (a b : alloc.vec.Vec prog.PatElem) :
    ∀ (k : Nat) (i : Std.Usize), a.val.length - i.val = k →
      term.pat_eq_from_loop a b i ⦃ r => (r = true ↔ AgreeFrom a.val b.val i.val) ⦄ := by
  have ha : a.val.length ≤ Usize.max := a.property
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [term.pat_eq_from_loop]
    have : ¬ i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok, true_iff]
    exact agree_end (by omega)
  | succ k ih =>
    intro i hk
    rw [term.pat_eq_from_loop]
    have hlt : i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [hlt, ↓reduceIte]
    by_cases hb : i.val < b.val.length
    · have : ¬ i ≥ alloc.vec.Vec.len b := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, index_ok a i (by omega), index_ok b i hb, bind_ok]
      rw [agree_step (by omega) hb]
      step with pat_elem_eq_spec as ⟨c, hc⟩
      split
      · rename_i heq
        step as ⟨i1, hi1⟩
        apply WP.spec_mono (ih i1 (by omega))
        intro r hr
        rw [hr, show i1.val = i.val + 1 by omega]
        simp [hc.mp heq]
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro e; exact absurd (hc.mpr e) hne
    · have : i ≥ alloc.vec.Vec.len b := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
      exact agree_short (by omega) (by omega)

theorem pat_eq_spec (a b : alloc.vec.Vec prog.PatElem) :
    term.pat_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold term.pat_eq
  simp only
  split
  · rename_i hl
    have hl' : a.val.length = b.val.length := by
      have := congrArg (·.val) hl; simpa [alloc.vec.Vec.len_val] using this
    unfold term.pat_eq_from
    apply WP.spec_mono (pat_eq_from_loop_spec a b _ 0#usize rfl)
    intro r hr
    rw [hr, show (0#usize : Std.Usize).val = 0 by rfl, agree_eq hl']
    exact ⟨vec_ext, fun h => h ▸ rfl⟩
  · rename_i hl
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro rfl; exact hl rfl

theorem fields_eq_from_loop_spec (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)) :
    ∀ (k : Nat) (i : Std.Usize), a.val.length - i.val = k →
      term.fields_eq_from_loop a b i ⦃ r => (r = true ↔ AgreeFrom a.val b.val i.val) ⦄ := by
  have ha : a.val.length ≤ Usize.max := a.property
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [term.fields_eq_from_loop]
    have : ¬ i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok, true_iff]
    exact agree_end (by omega)
  | succ k ih =>
    intro i hk
    rw [term.fields_eq_from_loop]
    have hlt : i < alloc.vec.Vec.len a := by rw [lt_len]; omega
    simp only [hlt, ↓reduceIte]
    by_cases hb : i.val < b.val.length
    · have : ¬ i ≥ alloc.vec.Vec.len b := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, index_ok a i (by omega), index_ok b i hb, bind_ok]
      rw [agree_step (by omega) hb]
      generalize hx : a.val[i.val] = x
      generalize hy : b.val[i.val] = y
      obtain ⟨xk, xv⟩ := x
      obtain ⟨yk, yv⟩ := y
      simp only [uncurry_apply_pair]
      split
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro e; simp at e; simp [e.2] at hne
      · rename_i heq
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        step with vbytes_eq_spec as ⟨c, hc⟩
        split
        · rename_i hcv
          step as ⟨i1, hi1⟩
          apply WP.spec_mono (ih i1 (by omega))
          intro r hr
          rw [hr, show i1.val = i.val + 1 by omega]
          simp [hc.mp hcv, heq]
        · rename_i hcv
          simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
          intro e; exact absurd (hc.mpr e) hcv
    · have : i ≥ alloc.vec.Vec.len b := by
        rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
      exact agree_short (by omega) (by omega)

theorem fields_eq_spec (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)) :
    term.fields_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold term.fields_eq
  simp only
  split
  · rename_i hl
    have hl' : a.val.length = b.val.length := by
      have := congrArg (·.val) hl; simpa [alloc.vec.Vec.len_val] using this
    unfold term.fields_eq_from
    apply WP.spec_mono (fields_eq_from_loop_spec a b _ 0#usize rfl)
    intro r hr
    rw [hr, show (0#usize : Std.Usize).val = 0 by rfl, agree_eq hl']
    exact ⟨vec_ext, fun h => h ▸ rfl⟩
  · rename_i hl
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro rfl; exact hl rfl

/-! ### Operators -/

set_option maxHeartbeats 20000000 in
theorem op_eq_spec (a b : term.SOp) : term.op_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp only [term.op_eq, term.op_code, bind_ok] <;>
    first
    | (simp; done)
    | (apply WP.spec_mono (vbytes_eq_spec _ _); intro r hr; rw [hr]; simp)
    | (apply WP.spec_mono (pat_eq_spec _ _); intro r hr; rw [hr]; simp)

/-! ### From terms back to nodes -/

theorem toU8_injective : Function.Injective toU8 := fun _ _ h => toU8_inj h

theorem BytesR.inj {bs bs' : alloc.vec.Vec Std.U8} {s : String} (h : BytesR bs s)
    (h' : BytesR bs' s) : bs = bs' :=
  vec_ext (List.map_injective_iff.mpr toU8_injective (h.trans h'.symm))

theorem BytesR.eq_iff {bs bs' : alloc.vec.Vec Std.U8} {s s' : String} (h : BytesR bs s)
    (h' : BytesR bs' s') : bs = bs' ↔ s = s' :=
  ⟨fun e => BytesR.det (e ▸ h) h', fun e => BytesR.inj h (e ▸ h')⟩

theorem PatCorr.inj {pat pat' : alloc.vec.Vec prog.PatElem} {p : Pattern} (h : Like.PatCorr pat p)
    (h' : Like.PatCorr pat' p) : pat = pat' := by
  simp only [Like.PatCorr] at h h'; exact vec_ext (h.trans h'.symm)

theorem OpR.inj {o o' : term.SOp} {lo : Cedarz.Op} (h : OpR o lo) (h' : OpR o' lo) : o = o' := by
  cases h
  case ipRange n =>
    generalize hlo : Cedarz.Op.ext (.isInRange n.val) = lo at h'
    cases h' <;> simp at hlo
    rename_i m
    rw [UScalar.eq_of_val_eq hlo]
  all_goals cases h' <;> first
    | rfl
    | (rename_i h1 _ h2; rw [BytesR.inj h1 h2])
    | (rename_i h1 _ h2; rw [PatCorr.inj h1 h2])

theorem OpR.eq_iff {o o' : term.SOp} {lo lo' : Cedarz.Op} (h : OpR o lo) (h' : OpR o' lo') :
    o = o' ↔ lo = lo' :=
  ⟨fun e => OpR.det (e ▸ h) h', fun e => OpR.inj h (e ▸ h')⟩

theorem toCedarError_inj {e f : prog.CedarError} (h : toCedarError e = toCedarError f) : e = f := by
  cases e <;> cases f <;> simp_all [toCedarError]

/-- A child relation that is functional and has one id per term. -/
structure Canon (C : Nat → Term → Prop) : Prop where
  det : ∀ j t u, C j t → C j u → t = u
  inj : ∀ j k t, C j t → C k t → j = k

theorem Canon.id_iff {C : Nat → Term → Prop} (hC : Canon C) {j k : Std.U32} {t u : Term}
    (ht : C j.val t) (hu : C k.val u) : j = k ↔ t = u :=
  ⟨fun e => hC.det _ _ _ ht (e ▸ hu), fun e => UScalar.eq_of_val_eq (hC.inj _ _ _ ht (e ▸ hu))⟩

theorem IdsR.eq_iff {C : Nat → Term → Prop} (hC : Canon C) :
    ∀ {ts us : List Std.U32} {lts lus : List Term}, IdsR C ts lts → IdsR C us lus →
      (ts = us ↔ lts = lus)
  | [], [], [], [], _, _ => by simp
  | [], _ :: _, [], _ :: _, _, _ => by simp
  | _ :: _, [], _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    simp only [List.cons.injEq, hC.id_iff h1 h2, IdsR.eq_iff hC t1 t2]

theorem FieldsR.eq_iff {C : Nat → Term → Prop} (hC : Canon C) :
    ∀ {fs gs : List (alloc.vec.Vec Std.U8 × Std.U32)} {lfs lgs : List (String × Term)},
      FieldsR C fs lfs → FieldsR C gs lgs → (fs = gs ↔ lfs = lgs)
  | [], [], [], [], _, _ => by simp
  | [], _ :: _, [], _ :: _, _, _ => by simp
  | _ :: _, [], _ :: _, [], _, _ => by simp
  | (k, j) :: _, (k', j') :: _, (lk, t) :: _, (lk', t') :: _, .cons h1 t1, .cons h2 t2 => by
    simp only [List.cons.injEq, Prod.mk.injEq, BytesR.eq_iff h1.1 h2.1, hC.id_iff h1.2 h2.2,
      FieldsR.eq_iff hC t1 t2]

/-! ### `vhash` on cells -/

theorem vhash_spec (hplat : System.Platform.numBits = 64) (m : term.Mem) (wk : alloc.vec.Vec Std.U8)
    {v : Value} {c : prog.Cell} (hc : Canonical v) (hv : CellO (memOf m wk) v c) :
    term.vhash m wk c ⦃ r => r = H v ⦄ := by
  have ht := hv.tag
  unfold term.vhash
  by_cases hb : valTag v = TAG_BOOL
  · obtain ⟨b, rfl⟩ := valTag_bool hb
    simp only [CellO, CellR] at hv
    have htag : c.tag = mem.TAG_BOOL := by
      apply UScalar.eq_of_val_eq; rw [hv.1]; simp [mem.TAG_BOOL]
    simp only [htag, ↓reduceIte, lift, bind_ok]
    have hp : (c.pay != 0#u64) = b := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;>
        simp [bne, UScalar.eq_equiv, hv.2]
    rw [hp]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step as ⟨r, hr⟩ <;>
      simp [hr, H, tag64]
  have hnb : c.tag ≠ mem.TAG_BOOL := fun e => hb (by rw [← ht, e, toU8_TAG_BOOL])
  by_cases hi : isNum (valTag v) = true
  · have hn : isNum (toU8 c.tag) = true := by rw [ht]; exact hi
    obtain ⟨i, hvi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hi)
    simp only [hnb, ↓reduceIte, is_num_eq, hn, lift, bind_ok]
    step as ⟨r, hr⟩
    rw [hr, H_cellR_num hvi hv.cellR]
  · have hi : isNum (valTag v) = false := by simpa using hi
    have hn : isNum (toU8 c.tag) = false := by rw [ht]; exact hi
    obtain ⟨hp, ho⟩ := hv.ref hb hi
    simp only [hnb, ↓reduceIte, is_num_eq, hn, Bool.false_eq_true, exec.addr_of, bind_ok]
    rw [← toU32_addr hp] at ho
    exact vhash_at_spec m wk hplat v _ hc ho

/-! ### `node_eq` -/

theorem err_code_spec (e f : prog.CedarError) :
    (do let i ← term.err_code e; let i1 ← term.err_code f; ok (decide (i = i1)) : Std.Result Bool)
      ⦃ r => (r = true ↔ toCedarError e = toCedarError f) ⦄ := by
  cases e <;> cases f <;> simp [term.err_code, toCedarError]

theorem u32_iff {x y : Std.U32} : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- `node_eq` decides whether two nodes are the same term, when their children are related by
    a canonical relation. -/
theorem node_eq_spec (hplat : System.Platform.numBits = 64) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) {C : Nat → Term → Prop} (hC : Canon C) {a b : term.Node}
    {t u : Term} (ha : NodeR (memOf m wk) C a t) (hb : NodeR (memOf m wk) C b u) :
    term.node_eq m wk a b ⦃ r => (r = true ↔ t = u) ⦄ := by
  cases ha with
  | lit c v h1 h2 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i d w h3 h4
    apply WP.spec_mono (cell_eq_corr m.st m.rq m.li wk hplat h2 h4 h1 h3)
    intro r hr; rw [hr]; simp
  | hole x =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i y
    simp [u32_iff]
  | uidh x ty T h1 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i y ty' T' h2
    by_cases e : x = y
    · subst e
      simp only [↓reduceIte]
      apply WP.spec_mono (vbytes_eq_spec ty ty')
      intro r hr
      rw [hr, BytesR.eq_iff h1 h2]
      simp only [Term.uidh.injEq, true_and]
      exact ⟨fun h => encName_inj h, fun h => h ▸ rfl⟩
    · simp only [e, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
      simp only [Term.uidh.injEq, not_and]
      intro h; exact absurd (u32_iff.mpr h) e
  | orec x fs lfs h1 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i y gs lgs h2
    by_cases e : x = y
    · subst e
      simp only [↓reduceIte]
      apply WP.spec_mono (fields_eq_spec fs gs)
      intro r hr
      rw [hr]
      simp only [Term.orec.injEq, true_and]
      constructor
      · intro h; subst h; exact (FieldsR.eq_iff hC h1 h2).mp rfl
      · intro h; exact vec_ext ((FieldsR.eq_iff hC h1 h2).mpr h)
    · simp only [e, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
      simp only [Term.orec.injEq, not_and]
      intro h; exact absurd (u32_iff.mpr h) e
  | record fs lfs h1 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i gs lgs h2
    apply WP.spec_mono (fields_eq_spec fs gs)
    intro r hr
    rw [hr]
    simp only [Term.record.injEq]
    constructor
    · intro h; subst h; exact (FieldsR.eq_iff hC h1 h2).mp rfl
    · intro h; exact vec_ext ((FieldsR.eq_iff hC h1 h2).mpr h)
  | set ts lts h1 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i us lus h2
    apply WP.spec_mono (ids_eq_spec ts us)
    intro r hr
    rw [hr]
    simp only [Term.set.injEq]
    constructor
    · intro h; subst h; exact (IdsR.eq_iff hC h1 h2).mp rfl
    · intro h; exact vec_ext ((IdsR.eq_iff hC h1 h2).mpr h)
  | app o lo ts lts h1 h2 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i p lp us lus h3 h4
    step with op_eq_spec o p as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      have eo := hb1.mp hb1t; subst eo
      apply WP.spec_mono (ids_eq_spec ts us)
      intro r hr
      rw [hr]
      simp only [Term.app.injEq, OpR.det h1 h3, true_and]
      constructor
      · intro h; subst h; exact (IdsR.eq_iff hC h2 h4).mp rfl
      · intro h; exact vec_ext ((IdsR.eq_iff hC h2 h4).mpr h)
    · rename_i hb1f
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, Term.app.injEq, not_and]
      intro h; exact absurd (hb1.mpr ((OpR.eq_iff h1 h3).mpr h)) hb1f
  | fails o lo ts lts e h1 h2 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i p lp us lus f h3 h4
    step with op_eq_spec o p as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      have eo := hb1.mp hb1t; subst eo
      step with ids_eq_spec ts us as ⟨b2, hb2⟩
      split
      · rename_i hb2t
        have et := hb2.mp hb2t; subst et
        apply WP.spec_mono (err_code_spec e f)
        intro r hr
        rw [hr]
        simp only [Term.fails.injEq, OpR.det h1 h3, IdsR.det hC.det h2 h4, true_and]
      · rename_i hb2f
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, Term.fails.injEq, not_and]
        intro _ h; exact absurd (hb2.mpr (vec_ext ((IdsR.eq_iff hC h2 h4).mpr h))) hb2f
    · rename_i hb1f
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, Term.fails.injEq, not_and]
      intro h; exact absurd (hb1.mpr ((OpR.eq_iff h1 h3).mpr h)) hb1f
  | ite a1 b1 c1 ta tb tc h1 h2 h3 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i a2 b2 c2 ta' tb' tc' h4 h5 h6
    simp only [Term.ite.injEq, ← hC.id_iff h1 h4, ← hC.id_iff h2 h5, ← hC.id_iff h3 h6]
    by_cases e1 : a1 = a2 <;> by_cases e2 : b1 = b2 <;> simp [e1, e2]
  | not a1 ta h1 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i a2 ta' h2
    simp [Term.not.injEq, ← hC.id_iff h1 h2]
  | and a1 b1 ta tb h1 h2 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i a2 b2 ta' tb' h3 h4
    simp only [Term.and.injEq, ← hC.id_iff h1 h3, ← hC.id_iff h2 h4]
    by_cases e1 : a1 = a2 <;> simp [e1]
  | or a1 b1 ta tb h1 h2 =>
    cases hb <;> simp only [term.node_eq] <;> try (simp; done)
    rename_i a2 b2 ta' tb' h3 h4
    simp only [Term.or.injEq, ← hC.id_iff h1 h3, ← hC.id_iff h2 h4]
    by_cases e1 : a1 = a2 <;> simp [e1]

/-! ### `node_hash` -/

/-- Two nodes that are the same term have the same hash: literals by the value (`H`), others
    because they are the same node. -/
theorem node_hash_eq' (hplat : System.Platform.numBits = 64) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) {C : Nat → Term → Prop} (hC : Canon C) {a b : term.Node}
    {t u : Term} (ha : NodeR (memOf m wk) C a t) (hb : NodeR (memOf m wk) C b u) (htu : t = u) :
    term.node_hash m wk a = term.node_hash m wk b := by
  cases ha <;> cases hb <;> (try simp only [reduceCtorEq] at htu)
  case lit.lit c v h1 h2 d w h3 h4 =>
    simp only [Term.lit.injEq] at htu; subst htu
    simp only [term.node_hash]
    rw [(spec_valOf (vhash_spec hplat m wk h2 h1)).1, (spec_valOf (vhash_spec hplat m wk h4 h3)).1,
      (spec_valOf (vhash_spec hplat m wk h2 h1)).2, (spec_valOf (vhash_spec hplat m wk h4 h3)).2]
  case hole.hole x y =>
    simp only [Term.hole.injEq] at htu; rw [UScalar.eq_of_val_eq htu]
  case uidh.uidh x ty T h1 y ty' T' h2 =>
    simp only [Term.uidh.injEq] at htu; obtain ⟨e1, rfl⟩ := htu
    rw [UScalar.eq_of_val_eq e1, BytesR.inj h1 h2]
  case orec.orec x fs lfs h1 y gs lgs h2 =>
    simp only [Term.orec.injEq] at htu; obtain ⟨e1, rfl⟩ := htu
    rw [UScalar.eq_of_val_eq e1, vec_ext ((FieldsR.eq_iff hC h1 h2).mpr rfl)]
  case record.record fs lfs h1 gs lgs h2 =>
    simp only [Term.record.injEq] at htu; subst htu
    rw [vec_ext ((FieldsR.eq_iff hC h1 h2).mpr rfl)]
  case set.set ts lts h1 us lus h2 =>
    simp only [Term.set.injEq] at htu; subst htu
    rw [vec_ext ((IdsR.eq_iff hC h1 h2).mpr rfl)]
  case app.app o lo ts lts h1 h2 p lp us lus h3 h4 =>
    simp only [Term.app.injEq] at htu; obtain ⟨rfl, rfl⟩ := htu
    rw [OpR.inj h1 h3, vec_ext ((IdsR.eq_iff hC h2 h4).mpr rfl)]
  case fails.fails o lo ts lts e h1 h2 p lp us lus f h3 h4 =>
    simp only [Term.fails.injEq] at htu; obtain ⟨rfl, rfl, he⟩ := htu
    rw [OpR.inj h1 h3, vec_ext ((IdsR.eq_iff hC h2 h4).mpr rfl), toCedarError_inj he]
  case ite.ite a1 b1 c1 ta tb tc h1 h2 h3 a2 b2 c2 ta' tb' tc' h4 h5 h6 =>
    simp only [Term.ite.injEq] at htu; obtain ⟨rfl, rfl, rfl⟩ := htu
    rw [(hC.id_iff h1 h4).mpr rfl, (hC.id_iff h2 h5).mpr rfl, (hC.id_iff h3 h6).mpr rfl]
  case not.not a1 ta h1 a2 ta' h2 =>
    simp only [Term.not.injEq] at htu; subst htu
    rw [(hC.id_iff h1 h2).mpr rfl]
  case and.and a1 b1 ta tb h1 h2 a2 b2 ta' tb' h3 h4 =>
    simp only [Term.and.injEq] at htu; obtain ⟨rfl, rfl⟩ := htu
    rw [(hC.id_iff h1 h3).mpr rfl, (hC.id_iff h2 h4).mpr rfl]
  case or.or a1 b1 ta tb h1 h2 a2 b2 ta' tb' h3 h4 =>
    simp only [Term.or.injEq] at htu; obtain ⟨rfl, rfl⟩ := htu
    rw [(hC.id_iff h1 h3).mpr rfl, (hC.id_iff h2 h4).mpr rfl]

theorem node_hash_eq (hplat : System.Platform.numBits = 64) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) {C : Nat → Term → Prop} (hC : Canon C) {a b : term.Node}
    {t : Term} (ha : NodeR (memOf m wk) C a t) (hb : NodeR (memOf m wk) C b t) :
    term.node_hash m wk a = term.node_hash m wk b :=
  node_hash_eq' hplat m wk hC ha hb rfl

end CedarzProofs
