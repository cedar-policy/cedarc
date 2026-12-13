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
  CedarxSpec.Thm.VM.ValCorrEq — the VM's composite-value helpers
  compute Cedar's answers on refs related by `VCorr` (Thm/VM/ValCorr.lean).

  * `refEq_vcorr`: on refs holding canonical values `v`, `w`, `refEq` returns
    `FBool.ofBool (v == w)` for every fuel `≥ need v + need w`;
    `need_add_le_vmFuel` shows the VM's `a.size * a.size + 1` is such a fuel
    (`refEq_vcorr_vmFuel`).
  * `cellEq_vcorr` for stack cells related by `CellCorr`.
  * `setMem_vcorr` (`Set.contains`), `setSubset_vcorr` (`Set.subset`),
    `anyInSet_vcorr` (`Set.intersects`), `recFind_vcorr` (`Map.find?`) and
    `recFind_isSome_vcorr` (`Map.contains`).

  `Canonical` (Thm/VM/ValCorrBasic.lean: every nested set and record is
  `WellFormed`) is what turns "same members and same count" into `==`; members
  are matched up with `VCorr.unique`. The IP case uses `IpOps.ipFields_inj`.

  The fuel bound: `refEq` spends one unit per call and per loop iteration, so on
  sets/records it needs `2n + 2` plus the cost of the costliest pair of children.
  `need` adds width plus one per nesting level along the costliest path.
  `VCorr` only says element refs are below their container, which gives
  `4 * need v ≤ (r + 1) * a.size + 4` (`VCorr.need_le`), and so
  `need v + need w ≤ a.size * a.size + 1`.
-/
module

public import CedarxSpec.Thm.VM.ValCorrBasic
public import CedarxSpec.Exec.VM
public import Cedar.Thm.Data.Set
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.LT
import all CedarxSpec.Thm.VM.ValCorr
import all CedarxSpec.Thm.VM.ValCorrBasic
import all CedarxSpec.Exec.VM
import all CedarxSpec.Exec.Arena
import CedarxSpec.Thm.VM.NameEnc
import CedarxSpec.Thm.VM.IpOps

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-! ### The fuel measure -/

mutual
/-- Fuel measure for `refEq`: a composite costs its width plus one plus the
    largest cost of a child. `refEq` on `(v, w)` needs at most
    `need v + need w`. -/
public def need : Value → Nat
  | .set (.mk vs)     => vs.length + 1 + needMax vs
  | .record (.mk kvs) => kvs.length + 1 + needMaxF kvs
  | _ => 1

public def needMax : List Value → Nat
  | [] => 0
  | v :: vs => max (need v) (needMax vs)

public def needMaxF : List (Attr × Value) → Nat
  | [] => 0
  | (_, v) :: kvs => max (need v) (needMaxF kvs)
end

/-! ### Elementary facts -/

theorem need_pos (v : Value) : 1 ≤ need v := by
  rcases v with _ | ⟨vs⟩ | ⟨kvs⟩ | _ <;> simp [need] <;> omega

theorem le_needMax {x : Value} : ∀ {vs : List Value}, x ∈ vs → need x ≤ needMax vs
  | v :: vs, h => by
    simp only [needMax]
    rcases List.mem_cons.mp h with h | h
    · subst h; omega
    · have := le_needMax h; omega

theorem le_needMaxF {k : Attr} {x : Value} : ∀ {kvs : List (Attr × Value)},
    (k, x) ∈ kvs → need x ≤ needMaxF kvs
  | (k', v) :: kvs, h => by
    simp only [needMaxF]
    rcases List.mem_cons.mp h with h | h
    · cases h; omega
    · have := le_needMaxF h; omega

theorem needMax_le {K : Nat} : ∀ {vs : List Value}, (∀ x ∈ vs, need x ≤ K) → needMax vs ≤ K
  | [], _ => by simp [needMax]
  | v :: vs, h => by
    simp only [needMax]
    have h1 := h v List.mem_cons_self
    have h2 := needMax_le (vs := vs) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem needMaxF_le {K : Nat} : ∀ {kvs : List (Attr × Value)},
    (∀ kv ∈ kvs, need kv.2 ≤ K) → needMaxF kvs ≤ K
  | [], _ => by simp [needMaxF]
  | (k, v) :: kvs, h => by
    simp only [needMaxF]
    have h1 := h (k, v) List.mem_cons_self
    have h2 := needMaxF_le (kvs := kvs) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only at h1
    omega

theorem mem_setElems {a : Arena} {r e : Ref} :
    e ∈ a.setElems r ↔ ∃ i, i < a.setCount r ∧ a.setElem r i = e := by
  simp [Arena.setElems]

theorem mem_recFields {a : Arena} {r : Ref} {f : Ref × Ref} :
    f ∈ a.recFields r ↔ ∃ i, i < a.recCount r ∧ a.recField r i = f := by
  simp [Arena.recFields]

/-! ### `recFind` -/

theorem recFind_none {a : Arena} {r : Ref} {n : Nat} {key : String} :
    ∀ k i, n - i = k → recFind a r n key i = none →
      ∀ j, i ≤ j → j < n → a.readStr (a.recField r j).1 ≠ key := by
  intro k
  induction k with
  | zero => intro i hk _ j h1 h2; omega
  | succ k ih =>
    intro i hk h j h1 h2
    rw [recFind.eq_1] at h
    have hi : ¬ i ≥ n := by omega
    simp only [hi, dite_false] at h
    by_cases hkey : a.readStr (a.recField r i).1 = key
    · simp [hkey] at h
    · simp [hkey] at h
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; exact hkey
      · exact ih (i+1) (by omega) h j (by omega) h2

theorem recFind_some {a : Arena} {r : Ref} {n : Nat} {key : String} {vr : Ref} :
    ∀ k i, n - i = k → recFind a r n key i = some vr →
      ∃ j, i ≤ j ∧ j < n ∧ a.readStr (a.recField r j).1 = key ∧ (a.recField r j).2 = vr := by
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [recFind.eq_1] at h
    simp [show i ≥ n by omega] at h
  | succ k ih =>
    intro i hk h
    rw [recFind.eq_1] at h
    have hi : ¬ i ≥ n := by omega
    simp only [hi, dite_false] at h
    by_cases hkey : a.readStr (a.recField r i).1 = key
    · simp [hkey] at h
      exact ⟨i, Nat.le_refl _, by omega, hkey, h⟩
    · simp [hkey] at h
      obtain ⟨j, h1, h2, h3, h4⟩ := ih (i+1) (by omega) h
      exact ⟨j, by omega, h2, h3, h4⟩

/-! ### Loop lemmas: the index loops of `setMem`, `setSubset`, `recSubset`,
     `anyInSet`, given the answer of each iteration's body. -/

theorem setMem_loop {a : Arena} {re : Ref} {te : UInt8} {r₂ : Ref} {n₂ : Nat} {P : Nat → Prop}
    {B : Nat} (hB : 1 ≤ B)
    (H : ∀ j, j < n₂ → ∀ g, B ≤ g → ∃ b,
      refEq g a te re (a.tag (a.setElem r₂ j)) (a.setElem r₂ j) = .ofBool b ∧ (b = true ↔ P j)) :
    ∀ k j g, n₂ - j = k → B + k ≤ g →
      ∃ b, setMem g a re te r₂ n₂ j = .ofBool b ∧ (b = true ↔ ∃ j', j ≤ j' ∧ j' < n₂ ∧ P j') := by
  intro k
  induction k with
  | zero =>
    intro j g hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨false, ?_, ?_⟩
    · rw [setMem.eq_2]; simp [show j ≥ n₂ by omega, FBool.ofBool]
    · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro j' h1 h2; omega
  | succ k ih =>
    intro j g hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hj : j < n₂ := by omega
    obtain ⟨b, hb, hbP⟩ := H j hj g (by omega)
    cases b with
    | true =>
      refine ⟨true, ?_, ?_⟩
      · rw [setMem.eq_2]; simp [show ¬ (j ≥ n₂) by omega, hb, FBool.ofBool]
      · simp only [true_iff]; exact ⟨j, Nat.le_refl _, hj, hbP.mp rfl⟩
    | false =>
      obtain ⟨b', hb', hiff⟩ := ih (j+1) g (by omega) (by omega)
      refine ⟨b', ?_, ?_⟩
      · rw [setMem.eq_2]; simp [show ¬ (j ≥ n₂) by omega, hb, FBool.ofBool, hb']
      · rw [hiff]; constructor
        · rintro ⟨j', h1, h2, h3⟩; exact ⟨j', by omega, h2, h3⟩
        · rintro ⟨j', h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · subst h; exact absurd (hbP.mpr h3) (by simp)
          · exact ⟨j', by omega, h2, h3⟩

theorem setSubset_loop {a : Arena} {r₁ : Ref} {n₁ : Nat} {r₂ : Ref} {n₂ : Nat} {Q : Nat → Prop}
    {B : Nat} (hB : 1 ≤ B)
    (H : ∀ i, i < n₁ → ∀ g, B ≤ g → ∃ b,
      setMem g a (a.setElem r₁ i) (a.tag (a.setElem r₁ i)) r₂ n₂ 0 = .ofBool b ∧ (b = true ↔ Q i)) :
    ∀ k i g, n₁ - i = k → B + k ≤ g →
      ∃ b, setSubset g a r₁ n₁ r₂ n₂ i = .ofBool b ∧ (b = true ↔ ∀ i', i ≤ i' → i' < n₁ → Q i') := by
  intro k
  induction k with
  | zero =>
    intro i g hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨true, ?_, ?_⟩
    · rw [setSubset.eq_2]; simp [show i ≥ n₁ by omega, FBool.ofBool]
    · simp only [true_iff]; intro i' h1 h2; omega
  | succ k ih =>
    intro i g hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hi : i < n₁ := by omega
    obtain ⟨b, hb, hbQ⟩ := H i hi g (by omega)
    cases b with
    | false =>
      refine ⟨false, ?_, ?_⟩
      · rw [setSubset.eq_2]; simp [show ¬ (i ≥ n₁) by omega, hb, FBool.ofBool]
      · simp only [Bool.false_eq_true, false_iff]
        intro hall; exact absurd (hbQ.mpr (hall i (Nat.le_refl _) hi)) (by simp)
    | true =>
      obtain ⟨b', hb', hiff⟩ := ih (i+1) g (by omega) (by omega)
      refine ⟨b', ?_, ?_⟩
      · rw [setSubset.eq_2]; simp [show ¬ (i ≥ n₁) by omega, hb, FBool.ofBool, hb']
      · rw [hiff]; constructor
        · intro hall i' h1 h2
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · subst h; exact hbQ.mp rfl
          · exact hall i' (by omega) h2
        · intro hall i' h1 h2; exact hall i' (by omega) h2

theorem recSubset_loop {a : Arena} {r₁ : Ref} {n₁ : Nat} {r₂ : Ref} {n₂ : Nat} {Q : Nat → Prop}
    {B : Nat} (hB : 1 ≤ B)
    (H : ∀ i, i < n₁ →
      (recFind a r₂ n₂ (a.readStr (a.recField r₁ i).1) 0 = none ∧ ¬ Q i) ∨
      (∃ v₂, recFind a r₂ n₂ (a.readStr (a.recField r₁ i).1) 0 = some v₂ ∧
        ∀ g, B ≤ g → ∃ b, refEq g a (a.tag (a.recField r₁ i).2) (a.recField r₁ i).2 (a.tag v₂) v₂
          = .ofBool b ∧ (b = true ↔ Q i))) :
    ∀ k i g, n₁ - i = k → B + k ≤ g →
      ∃ b, recSubset g a r₁ n₁ r₂ n₂ i = .ofBool b ∧ (b = true ↔ ∀ i', i ≤ i' → i' < n₁ → Q i') := by
  intro k
  induction k with
  | zero =>
    intro i g hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨true, ?_, ?_⟩
    · rw [recSubset.eq_2]; simp [show i ≥ n₁ by omega, FBool.ofBool]
    · simp only [true_iff]; intro i' h1 h2; omega
  | succ k ih =>
    intro i g hk hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hi : i < n₁ := by omega
    have hfalse : ¬ Q i → ¬ ∀ i', i ≤ i' → i' < n₁ → Q i' :=
      fun hq hall => hq (hall i (Nat.le_refl _) hi)
    rcases H i hi with ⟨hnone, hq⟩ | ⟨v₂, hsome, hv⟩
    · refine ⟨false, ?_, ?_⟩
      · rw [recSubset.eq_2]; simp [show ¬ (i ≥ n₁) by omega, hnone, FBool.ofBool]
      · simp only [Bool.false_eq_true, false_iff]; exact hfalse hq
    · obtain ⟨b, hb, hbQ⟩ := hv g (by omega)
      cases b with
      | false =>
        refine ⟨false, ?_, ?_⟩
        · rw [recSubset.eq_2]; simp [show ¬ (i ≥ n₁) by omega, hsome, hb, FBool.ofBool]
        · simp only [Bool.false_eq_true, false_iff]; exact hfalse (fun hq => by simpa using hbQ.mpr hq)
      | true =>
        obtain ⟨b', hb', hiff⟩ := ih (i+1) g (by omega) (by omega)
        refine ⟨b', ?_, ?_⟩
        · rw [recSubset.eq_2]; simp [show ¬ (i ≥ n₁) by omega, hsome, hb, FBool.ofBool, hb']
        · rw [hiff]; constructor
          · intro hall i' h1 h2
            rcases Nat.eq_or_lt_of_le h1 with h | h
            · subst h; exact hbQ.mp rfl
            · exact hall i' (by omega) h2
          · intro hall i' h1 h2; exact hall i' (by omega) h2

theorem anyInSet_loop {fuel : Nat} {a : Arena} {rb : Ref} {nb : Nat} {ra : Ref} {na : Nat}
    {P : Nat → Prop}
    (H : ∀ j, j < nb → ∃ b,
      setMem fuel a (a.setElem rb j) (a.tag (a.setElem rb j)) ra na 0 = .ofBool b ∧ (b = true ↔ P j)) :
    ∀ k j, nb - j = k →
      ∃ b, anyInSet fuel a rb nb ra na j = .ofBool b ∧ (b = true ↔ ∃ j', j ≤ j' ∧ j' < nb ∧ P j') := by
  intro k
  induction k with
  | zero =>
    intro j hk
    refine ⟨false, ?_, ?_⟩
    · rw [anyInSet.eq_1]; simp [show j ≥ nb by omega, FBool.ofBool]
    · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro j' h1 h2; omega
  | succ k ih =>
    intro j hk
    have hj : j < nb := by omega
    obtain ⟨b, hb, hbP⟩ := H j hj
    cases b with
    | true =>
      refine ⟨true, ?_, ?_⟩
      · rw [anyInSet.eq_1]; simp [show ¬ (j ≥ nb) by omega, hb, FBool.ofBool]
      · simp only [true_iff]; exact ⟨j, Nat.le_refl _, hj, hbP.mp rfl⟩
    | false =>
      obtain ⟨b', hb', hiff⟩ := ih (j+1) (by omega)
      refine ⟨b', ?_, ?_⟩
      · rw [anyInSet.eq_1]; simp [show ¬ (j ≥ nb) by omega, hb, FBool.ofBool, hb']
      · rw [hiff]; constructor
        · rintro ⟨j', h1, h2, h3⟩; exact ⟨j', by omega, h2, h3⟩
        · rintro ⟨j', h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · subst h; exact absurd (hbP.mpr h3) (by simp)
          · exact ⟨j', by omega, h2, h3⟩

/-! ### Unpacking `VCorr` for sets and records -/

theorem StrAt.eq {a : Arena} {r : Ref} {s s' : String} (h : StrAt a r s) (h' : StrAt a r s') :
    s = s' := h.2.symm.trans h'.2

theorem VCorr.set_inv {a : Arena} {ws : List Value} {r : Ref} (h : VCorr a (.set (.mk ws)) r) :
    a.tag r = TAG_SET ∧ a.setCount r = ws.length ∧
    (∀ j, j < a.setCount r → ∃ y ∈ ws, VCorr a y (a.setElem r j)) ∧
    (∀ y ∈ ws, ∃ j, j < a.setCount r ∧ VCorr a y (a.setElem r j)) := by
  simp only [VCorr] at h
  obtain ⟨ht, -, hc, -, hall, hin⟩ := h
  refine ⟨ht, hc, ?_, ?_⟩
  · intro j hj
    exact InVals_iff.mp (hin _ (mem_setElems.mpr ⟨j, hj, rfl⟩))
  · intro y hy
    obtain ⟨e, he, hye⟩ := AllIn_iff.mp hall y hy
    obtain ⟨j, hj, rfl⟩ := mem_setElems.mp he
    exact ⟨j, hj, hye⟩

theorem VCorr.rec_inv {a : Arena} {kvs : List (Attr × Value)} {r : Ref}
    (h : VCorr a (.record (.mk kvs)) r) :
    a.tag r = TAG_REC ∧ a.recCount r = kvs.length ∧
    (∀ j, j < a.recCount r → ∃ kv ∈ kvs,
      StrAt a (a.recField r j).1 kv.1 ∧ VCorr a kv.2 (a.recField r j).2) ∧
    (∀ kv ∈ kvs, ∃ j, j < a.recCount r ∧
      StrAt a (a.recField r j).1 kv.1 ∧ VCorr a kv.2 (a.recField r j).2) := by
  simp only [VCorr] at h
  obtain ⟨ht, -, hc, -, hall, hin⟩ := h
  refine ⟨ht, hc, ?_, ?_⟩
  · intro j hj
    exact InFields_iff.mp (hin _ (mem_recFields.mpr ⟨j, hj, rfl⟩))
  · intro kv hkv
    obtain ⟨f, hf, h1, h2⟩ := FieldsIn_iff.mp hall kv hkv
    obtain ⟨j, hj, rfl⟩ := mem_recFields.mp hf
    exact ⟨j, hj, h1, h2⟩

theorem ofBool_inj {b c : Bool} (h : FBool.ofBool b = FBool.ofBool c) : b = c := by
  cases b <;> cases c <;> simp_all [FBool.ofBool]

/-- `refEq` is adequate for the value `x` held at `re`, against every
    canonical value held anywhere, given enough fuel. -/
def RefEqOk (a : Arena) (x : Value) (re : Ref) : Prop :=
  ∀ y r' g, Canonical y → VCorr a y r' → need x + need y ≤ g →
    refEq g a (a.tag re) re (a.tag r') r' = .ofBool (x == y)

/-- `setMem` decides membership of the value held at `re` in the set at `r₂`. -/
theorem setMem_spec {a : Arena} {x : Value} {re : Ref} {ws : List Value} {r₂ : Ref}
    (hx : RefEqOk a x re) (hw : VCorr a (.set (.mk ws)) r₂) (hcw : CanonicalList ws)
    {g : Nat} (hg : need x + ws.length + needMax ws ≤ g) :
    ∃ b, setMem g a re (a.tag re) r₂ (a.setCount r₂) 0 = .ofBool b ∧ (b = true ↔ x ∈ ws) := by
  obtain ⟨-, hc, hel, hcov⟩ := hw.set_inv
  have hcw' := CanonicalList_iff.mp hcw
  have hB : 1 ≤ need x + needMax ws := by have := need_pos x; omega
  have H : ∀ j, j < a.setCount r₂ → ∀ g', need x + needMax ws ≤ g' → ∃ b,
      refEq g' a (a.tag re) re (a.tag (a.setElem r₂ j)) (a.setElem r₂ j) = .ofBool b ∧
      (b = true ↔ (x ∈ ws ∧ VCorr a x (a.setElem r₂ j))) := by
    intro j hj g' hg'
    obtain ⟨y, hy, hyv⟩ := hel j hj
    refine ⟨x == y, hx y _ g' (hcw' y hy) hyv (by have := le_needMax hy; omega), ?_⟩
    constructor
    · intro h; have := beq_iff_eq.mp h; subst this; exact ⟨hy, hyv⟩
    · rintro ⟨hxw, hxv⟩
      have e1 := hx y _ g' (hcw' y hy) hyv (by have := le_needMax hy; omega)
      have e2 := hx x _ g' (hcw' x hxw) hxv (by have := le_needMax hxw; omega)
      rw [e1] at e2; rw [ofBool_inj e2]; simp
  obtain ⟨b, hb, hiff⟩ := setMem_loop hB H _ 0 g rfl (by omega)
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · rintro ⟨j, -, -, h, -⟩; exact h
  · intro h
    obtain ⟨j, hj, hv⟩ := hcov x h
    exact ⟨j, Nat.zero_le _, hj, h, hv⟩

/-- `setSubset` decides inclusion of the set at `r₁` in the set at `r₂`. -/
theorem setSubset_spec {a : Arena} {vs ws : List Value} {r₁ r₂ : Ref}
    (hv : VCorr a (.set (.mk vs)) r₁) (hw : VCorr a (.set (.mk ws)) r₂)
    (hcv : CanonicalList vs) (hcw : CanonicalList ws)
    (HR : ∀ x ∈ vs, ∀ e, VCorr a x e → RefEqOk a x e)
    {g : Nat} (hg : vs.length + ws.length + needMax vs + needMax ws + 1 ≤ g) :
    ∃ b, setSubset g a r₁ (a.setCount r₁) r₂ (a.setCount r₂) 0 = .ofBool b ∧
      (b = true ↔ ∀ x ∈ vs, x ∈ ws) := by
  obtain ⟨-, hc₁, hel₁, hcov₁⟩ := hv.set_inv
  have hcv' := CanonicalList_iff.mp hcv
  have H : ∀ i, i < a.setCount r₁ → ∀ g', needMax vs + ws.length + needMax ws + 1 ≤ g' → ∃ b,
      setMem g' a (a.setElem r₁ i) (a.tag (a.setElem r₁ i)) r₂ (a.setCount r₂) 0 = .ofBool b ∧
      (b = true ↔ ∃ x ∈ vs, VCorr a x (a.setElem r₁ i) ∧ x ∈ ws) := by
    intro i hi g' hg'
    obtain ⟨x, hx, hxv⟩ := hel₁ i hi
    obtain ⟨b, hb, hiff⟩ := setMem_spec (HR x hx _ hxv) hw hcw (g := g')
      (by have := le_needMax hx; omega)
    refine ⟨b, hb, hiff.trans ⟨fun h => ⟨x, hx, hxv, h⟩, ?_⟩⟩
    rintro ⟨x', hx', hx'v, hx'w⟩
    have := VCorr.unique hxv hx'v (hcv' x hx) (hcv' x' hx')
    subst this; exact hx'w
  obtain ⟨b, hb, hiff⟩ := setSubset_loop (by omega) H _ 0 g rfl (by omega)
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · intro hall x hx
    obtain ⟨i, hi, hxv⟩ := hcov₁ x hx
    obtain ⟨x', hx', hx'v, hx'w⟩ := hall i (Nat.zero_le _) hi
    have := VCorr.unique hxv hx'v (hcv' x hx) (hcv' x' hx')
    subst this; exact hx'w
  · intro hall i _ hi
    obtain ⟨x, hx, hxv⟩ := hel₁ i hi
    exact ⟨x, hx, hxv, hall x hx⟩

/-- `recFind` on a record holding `kvs`. -/
theorem recFind_spec {a : Arena} {kvs : List (Attr × Value)} {r : Ref} {key : String}
    (h : VCorr a (.record (.mk kvs)) r) :
    (recFind a r (a.recCount r) key 0 = none → ∀ v, (key, v) ∉ kvs) ∧
    (∀ vr, recFind a r (a.recCount r) key 0 = some vr → ∃ v, (key, v) ∈ kvs ∧ VCorr a v vr) := by
  obtain ⟨-, -, hel, hcov⟩ := h.rec_inv
  constructor
  · intro hn v hv
    obtain ⟨j, hj, hk, -⟩ := hcov (key, v) hv
    exact recFind_none _ 0 rfl hn j (Nat.zero_le _) hj hk.2
  · intro vr hs
    obtain ⟨j, -, hj, hk, hvr⟩ := recFind_some _ 0 rfl hs
    obtain ⟨kv, hkv, hk', hv'⟩ := hel j hj
    have : kv.1 = key := hk'.2.symm.trans hk
    refine ⟨kv.2, ?_, hvr ▸ hv'⟩
    rw [← this]; exact hkv

/-- `recSubset` decides inclusion of the fields of the record at `r₁` in those
    of the (well-formed) record at `r₂`. -/
theorem recSubset_spec {a : Arena} {kvs₁ kvs₂ : List (Attr × Value)} {r₁ r₂ : Ref}
    (hv : VCorr a (.record (.mk kvs₁)) r₁) (hw : VCorr a (.record (.mk kvs₂)) r₂)
    (hwf₂ : (Map.mk kvs₂).WellFormed)
    (hcv : CanonicalFields kvs₁) (hcw : CanonicalFields kvs₂)
    (HR : ∀ kv ∈ kvs₁, ∀ e, VCorr a kv.2 e → RefEqOk a kv.2 e)
    {g : Nat} (hg : kvs₁.length + needMaxF kvs₁ + needMaxF kvs₂ + 1 ≤ g) :
    ∃ b, recSubset g a r₁ (a.recCount r₁) r₂ (a.recCount r₂) 0 = .ofBool b ∧
      (b = true ↔ ∀ kv ∈ kvs₁, kv ∈ kvs₂) := by
  obtain ⟨-, hc₁, hel₁, hcov₁⟩ := hv.rec_inv
  obtain ⟨-, -, hel₂, hcov₂⟩ := hw.rec_inv
  have hcv' := CanonicalFields_iff.mp hcv
  have hcw' := CanonicalFields_iff.mp hcw
  have huniq : ∀ k x y, (k, x) ∈ kvs₂ → (k, y) ∈ kvs₂ → x = y := by
    intro k x y hx hy
    exact Map.key_maps_to_one_value k x y (Map.mk kvs₂) hwf₂
      (by simpa using hx) (by simpa using hy)
  let Q : Nat → Prop := fun i => ∃ kv ∈ kvs₁, kv ∈ kvs₂ ∧
    StrAt a (a.recField r₁ i).1 kv.1 ∧ VCorr a kv.2 (a.recField r₁ i).2
  have H : ∀ i, i < a.recCount r₁ →
      (recFind a r₂ (a.recCount r₂) (a.readStr (a.recField r₁ i).1) 0 = none ∧ ¬ Q i) ∨
      (∃ v₂, recFind a r₂ (a.recCount r₂) (a.readStr (a.recField r₁ i).1) 0 = some v₂ ∧
        ∀ g', needMaxF kvs₁ + needMaxF kvs₂ + 1 ≤ g' → ∃ b,
          refEq g' a (a.tag (a.recField r₁ i).2) (a.recField r₁ i).2 (a.tag v₂) v₂
            = .ofBool b ∧ (b = true ↔ Q i)) := by
    intro i hi
    obtain ⟨⟨k, x⟩, hkx, hk, hxv⟩ := hel₁ i hi
    simp only at hk hxv
    have hks : a.readStr (a.recField r₁ i).1 = k := hk.2
    rw [hks]
    have ⟨hnone, hsome⟩ := recFind_spec (key := k) hw
    cases hf : recFind a r₂ (a.recCount r₂) k 0 with
    | none =>
      left
      refine ⟨rfl, ?_⟩
      rintro ⟨⟨k', x'⟩, -, hk'w, hk', -⟩
      have : k' = k := hk'.eq hk
      subst this
      exact hnone hf x' hk'w
    | some v₂ =>
      right
      refine ⟨v₂, rfl, ?_⟩
      intro g' hg'
      obtain ⟨y, hyw, hyv⟩ := hsome v₂ hf
      refine ⟨x == y, HR (k, x) hkx _ hxv y v₂ g' (hcw' _ hyw) hyv
        (by have := le_needMaxF hkx; have := le_needMaxF hyw; simp only; omega), ?_⟩
      constructor
      · intro h; have := beq_iff_eq.mp h; subst this; exact ⟨(k, x), hkx, hyw, hk, hxv⟩
      · rintro ⟨⟨k', x'⟩, hk'v, hk'w, hk', hx'v⟩
        simp only at hk' hx'v
        have : k' = k := hk'.eq hk
        subst this
        have h1 : x' = y := huniq k' x' y hk'w hyw
        have h2 : x = x' := VCorr.unique hxv hx'v (hcv' _ hkx) (hcv' _ hk'v)
        simp [h1, h2]
  obtain ⟨b, hb, hiff⟩ := recSubset_loop (Q := Q) (by omega) H _ 0 g rfl (by omega)
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · intro hall ⟨k, z⟩ hkz
    obtain ⟨i, hi, hk, hzv⟩ := hcov₁ (k, z) hkz
    obtain ⟨⟨k', x⟩, hk'v, hk'w, hk', hxv⟩ := hall i (Nat.zero_le _) hi
    simp only at hk hzv hk' hxv
    have : k' = k := hk'.eq hk
    subst this
    have := VCorr.unique hzv hxv (hcv' _ hkz) (hcv' _ hk'v)
    subst this; exact hk'w
  · intro hall i _ hi
    obtain ⟨kv, hkv, hk, hv⟩ := hel₁ i hi
    exact ⟨kv, hkv, hall kv hkv, hk, hv⟩

/-! ### List facts: pigeonhole -/

public theorem subset_of_nodup_length {α} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → ys.length ≤ xs.length →
      ∀ y ∈ ys, y ∈ xs
  | [], ys, _, _, hl => by
    intro y hy
    cases ys with
    | nil => simp at hy
    | cons => simp at hl
  | x :: xs, ys, hn, hs, hl => by
    intro y hy
    have hxn := List.nodup_cons.mp hn
    have hx : x ∈ ys := hs x List.mem_cons_self
    have hsub : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun e => hxn.1 (e ▸ hz)
      exact (List.mem_erase_of_ne hzx).mpr (hs z (List.mem_cons_of_mem _ hz))
    have hl' : (ys.erase x).length ≤ xs.length := by
      rw [List.length_erase_of_mem hx]; simp at hl; omega
    by_cases hyx : y = x
    · subst hyx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (subset_of_nodup_length hxn.2 hsub hl' y ((List.mem_erase_of_ne hyx).mpr hy))

theorem set_eq_of_subset {vs ws : List Value} (h₁ : (Set.mk vs).WellFormed)
    (h₂ : (Set.mk ws).WellFormed) (hl : vs.length = ws.length) :
    (∀ x ∈ vs, x ∈ ws) ↔ Set.mk vs = Set.mk ws := by
  constructor
  · intro hs
    have hn : vs.Nodup := nodup_of_sortedBy ((Set.wf_iff_sorted _).mp h₁)
    have hs' := subset_of_nodup_length hn hs (by omega)
    exact (Set.eq_means_eqv h₁ h₂).mpr ⟨fun x hx => hs x hx, fun x hx => hs' x hx⟩
  · intro h; cases h; exact fun _ hx => hx

theorem map_eq_of_subset {kvs₁ kvs₂ : List (Attr × Value)} (h₁ : (Map.mk kvs₁).WellFormed)
    (h₂ : (Map.mk kvs₂).WellFormed) (hl : kvs₁.length = kvs₂.length) :
    (∀ kv ∈ kvs₁, kv ∈ kvs₂) ↔ Map.mk kvs₁ = Map.mk kvs₂ := by
  constructor
  · intro hs
    have hsrt := Map.wf_iff_sorted.mp h₁
    simp only [Map.toList_mk_id] at hsrt
    have hn : kvs₁.Nodup := nodup_of_sortedBy hsrt
    have hs' := subset_of_nodup_length hn hs (by omega)
    refine (Map.eq_iff_toList_equiv h₁ h₂).mp ?_
    simp only [Map.toList_mk_id]
    exact ⟨fun x hx => hs x hx, fun x hx => hs' x hx⟩
  · intro h; cases h; exact fun _ hx => hx

/-! ### Adequacy of `refEq` -/

theorem tagOf_ne {v w : Value} (h : valTag v ≠ valTag w) : (v == w) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro e; subst e; exact h rfl

theorem ofBool_congr {b c : Bool} (h : b = true ↔ c = true) : FBool.ofBool b = FBool.ofBool c := by
  have : b = c := by cases b <;> cases c <;> simp_all
  rw [this]

theorem refEq_ok_aux (a : Arena) :
    ∀ n (v : Value), sizeOf v < n → Canonical v → ∀ r, VCorr a v r → RefEqOk a v r := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hs hcv r hv w r' g hcw hw hg
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by have := need_pos v; omega⟩
  rw [refEq.eq_2, hv.tag, hw.tag]
  by_cases htag : valTag v = valTag w
  case neg =>
    have : (valTag v != valTag w) = true := by simpa using htag
    simp only [this, ite_true, tagOf_ne htag]; rfl
  rcases v with ⟨p₁⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs₁⟩⟩ | ⟨x₁⟩ <;>
    rcases w with ⟨p₂⟩ | ⟨⟨ws⟩⟩ | ⟨⟨kvs₂⟩⟩ | ⟨x₂⟩
  all_goals (try cases p₁)
  all_goals (try cases p₂)
  all_goals (try cases x₁)
  all_goals (try cases x₂)
  all_goals try (simp [VCorr] at hv; done)
  all_goals try (simp [VCorr] at hw; done)
  all_goals try (simp [valTag, TAG_BOOL, TAG_INT, TAG_STR, TAG_UID, TAG_SET, TAG_REC, TAG_IP, TAG_DEC, TAG_DT, TAG_DUR] at htag; done)
  case pos.prim.prim.bool.bool =>
    rename_i b₁ b₂
    simp only [VCorr] at hv hw
    simp [valTag, hv.2.2, hw.2.2]
    apply ofBool_congr; simp
  case pos.prim.prim.int.int =>
    rename_i i₁ i₂
    simp only [VCorr] at hv hw
    simp [valTag, hv.2.2, hw.2.2]
    apply ofBool_congr; simp
  case pos.ext.ext.decimal.decimal =>
    rename_i i₁ i₂
    simp only [VCorr] at hv hw
    simp [valTag, hv.2.2, hw.2.2]
    apply ofBool_congr; simp
  case pos.ext.ext.datetime.datetime =>
    rename_i i₁ i₂
    obtain ⟨i₁⟩ := i₁; obtain ⟨i₂⟩ := i₂
    simp only [VCorr] at hv hw
    simp [valTag, hv.2.2, hw.2.2]
    apply ofBool_congr; simp
  case pos.ext.ext.duration.duration =>
    rename_i i₁ i₂
    obtain ⟨i₁⟩ := i₁; obtain ⟨i₂⟩ := i₂
    simp only [VCorr] at hv hw
    simp [valTag, hv.2.2, hw.2.2]
    apply ofBool_congr; simp
  case pos.prim.prim.string.string =>
    rename_i s₁ s₂
    simp only [VCorr, StrAt] at hv hw
    simp [valTag, hv.2.2, hw.2.2]
    apply ofBool_congr; simp
  case pos.prim.prim.entityUID.entityUID =>
    rename_i u₁ u₂
    simp only [VCorr, UidAt] at hv hw
    simp [valTag, hv.2.2.2.1, hw.2.2.2.1, hv.2.2.2.2, hw.2.2.2.2]
    apply ofBool_congr
    simp only [Bool.and_eq_true, beq_iff_eq, encName_eq_iff]
    cases u₁; cases u₂; simp
  case pos.ext.ext.ipaddr.ipaddr =>
    rename_i ip₁ ip₂
    simp only [VCorr] at hv hw
    obtain ⟨-, -, hf₁⟩ := hv
    obtain ⟨-, -, hf₂⟩ := hw
    simp [valTag]
    apply ofBool_congr
    simp only [Bool.and_eq_true, beq_iff_eq, Value.ext.injEq, Ext.ipaddr.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      apply IpOps.ipFields_inj
      rw [← hf₁, ← hf₂, h1, h2, h3, h4]
    · intro h; subst h
      rw [← hf₂] at hf₁
      simp only [Prod.mk.injEq] at hf₁
      exact ⟨⟨⟨hf₁.1, hf₁.2.1⟩, hf₁.2.2.1⟩, hf₁.2.2.2⟩
  case pos.set.set =>
    obtain ⟨-, hc₁, -, -⟩ := hv.set_inv
    obtain ⟨-, hc₂, -, -⟩ := hw.set_inv
    simp only [Canonical] at hcv hcw
    obtain ⟨hwf₁, hcl₁⟩ := hcv
    obtain ⟨hwf₂, hcl₂⟩ := hcw
    simp only [need] at hg
    simp only [Value.set.sizeOf_spec, Set.mk.sizeOf_spec] at hs
    by_cases hl : vs.length = ws.length
    · have hne : (a.setCount r != a.setCount r') = false := by simp [hc₁, hc₂, hl]
      simp only [valTag, hne]
      have HR : ∀ x ∈ vs, ∀ e, VCorr a x e → RefEqOk a x e := fun x hx e hxe =>
        ih x (by have := List.sizeOf_lt_of_mem hx; omega)
          (CanonicalList_iff.mp hcl₁ x hx) e hxe
      obtain ⟨b, hb, hiff⟩ := setSubset_spec hv hw hcl₁ hcl₂ HR (g := g) (by omega)
      simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, bne_self_eq_false, ite_true]
      simp (config := { decide := true }) only [ite_false]
      rw [hb]
      apply ofBool_congr
      rw [hiff, set_eq_of_subset hwf₁ hwf₂ hl]
      simp
    · have hne : (a.setCount r != a.setCount r') = true := by simp [hc₁, hc₂, hl]
      have hvw : (Value.set (Set.mk vs) == Value.set (Set.mk ws)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Value.set.injEq, Set.mk.injEq]
        intro h; exact hl (h ▸ rfl)
      simp [valTag, hne, hvw, FBool.ofBool, TAG_BOOL, TAG_STR, TAG_UID, TAG_SET]
  case pos.record.record =>
    obtain ⟨-, hc₁, -, -⟩ := hv.rec_inv
    obtain ⟨-, hc₂, -, -⟩ := hw.rec_inv
    simp only [Canonical] at hcv hcw
    obtain ⟨hwf₁, hcl₁⟩ := hcv
    obtain ⟨hwf₂, hcl₂⟩ := hcw
    simp only [need] at hg
    simp only [Value.record.sizeOf_spec, Map.mk.sizeOf_spec] at hs
    by_cases hl : kvs₁.length = kvs₂.length
    · have hne : (a.recCount r != a.recCount r') = false := by simp [hc₁, hc₂, hl]
      simp only [valTag, hne]
      have HR : ∀ kv ∈ kvs₁, ∀ e, VCorr a kv.2 e → RefEqOk a kv.2 e := fun kv hkv e hxe =>
        ih kv.2 (by
            have := List.sizeOf_lt_of_mem hkv
            rcases kv with ⟨k, x⟩
            simp only [Prod.mk.sizeOf_spec] at this ⊢; omega)
          (CanonicalFields_iff.mp hcl₁ kv hkv) e hxe
      obtain ⟨b, hb, hiff⟩ := recSubset_spec hv hw hwf₂ hcl₁ hcl₂ HR (g := g) (by omega)
      simp (config := { decide := true }) only [ite_false, ite_true]
      rw [hb]
      apply ofBool_congr
      rw [hiff, map_eq_of_subset hwf₁ hwf₂ hl]
      simp
    · have hne : (a.recCount r != a.recCount r') = true := by simp [hc₁, hc₂, hl]
      have hvw : (Value.record (Map.mk kvs₁) == Value.record (Map.mk kvs₂)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Value.record.injEq, Map.mk.injEq]
        intro h; exact hl (h ▸ rfl)
      simp [valTag, hne, hvw, FBool.ofBool, TAG_BOOL, TAG_STR, TAG_UID, TAG_SET, TAG_REC]

/-- Adequacy of `refEq` with the abstract fuel bound `need v + need w`. -/
public theorem refEq_vcorr {a : Arena} {v w : Value} {r₁ r₂ : Ref} {fuel : Nat}
    (hcv : Canonical v) (hcw : Canonical w) (h₁ : VCorr a v r₁) (h₂ : VCorr a w r₂)
    (hf : need v + need w ≤ fuel) :
    refEq fuel a (a.tag r₁) r₁ (a.tag r₂) r₂ = .ofBool (v == w) :=
  refEq_ok_aux a (sizeOf v + 1) v (by omega) hcv r₁ h₁ w r₂ fuel hcw h₂ hf

theorem refEq_ok {a : Arena} {x : Value} {e : Ref} (hcx : Canonical x) (hx : VCorr a x e) : RefEqOk a x e :=
  refEq_ok_aux a (sizeOf x + 1) x (by omega) hcx e hx

/-! ### The VM's fuel `a.size * a.size + 1` suffices -/

theorem needMax_cases : ∀ (vs : List Value), needMax vs = 0 ∨ ∃ x ∈ vs, needMax vs = need x
  | [] => .inl rfl
  | v :: vs => by
    simp only [needMax]
    rcases needMax_cases vs with h | ⟨x, hx, h⟩
    · right; exact ⟨v, List.mem_cons_self, by omega⟩
    · right
      by_cases hle : need v ≤ needMax vs
      · exact ⟨x, List.mem_cons_of_mem _ hx, by omega⟩
      · exact ⟨v, List.mem_cons_self, by omega⟩

theorem needMaxF_cases : ∀ (kvs : List (Attr × Value)),
    needMaxF kvs = 0 ∨ ∃ kv ∈ kvs, needMaxF kvs = need kv.2
  | [] => .inl rfl
  | (k, v) :: kvs => by
    simp only [needMaxF]
    rcases needMaxF_cases kvs with h | ⟨x, hx, h⟩
    · right; exact ⟨(k, v), List.mem_cons_self, by simp only; omega⟩
    · right
      by_cases hle : need v ≤ needMaxF kvs
      · exact ⟨x, List.mem_cons_of_mem _ hx, by omega⟩
      · exact ⟨(k, v), List.mem_cons_self, by simp only; omega⟩

theorem need_bound_aux (a : Arena) :
    ∀ n (v : Value), sizeOf v < n → ∀ r, VCorr a v r →
      4 * need v ≤ (r.toNat + 1) * a.size + 4 := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ih =>
  intro v hs r hv
  rcases v with ⟨p⟩ | ⟨⟨vs⟩⟩ | ⟨⟨kvs⟩⟩ | ⟨x⟩
  · cases p <;> simp [need]
  · simp only [VCorr] at hv
    obtain ⟨-, hb, hc, hlt, hall, -⟩ := hv
    simp only [Value.set.sizeOf_spec, Set.mk.sizeOf_spec] at hs
    have hm : 4 * needMax vs ≤ r.toNat * a.size + 4 := by
      rcases needMax_cases vs with h | ⟨x, hx, h⟩
      · omega
      · obtain ⟨e, he, hxe⟩ := AllIn_iff.mp hall x hx
        have hel : e.toNat + 1 ≤ r.toNat := by
          have := hlt e he; simp [UInt32.lt_iff_toNat_lt] at this; omega
        have := ih x (by have := List.sizeOf_lt_of_mem hx; omega) e hxe
        have := Nat.mul_le_mul_right a.size hel
        omega
    simp only [need]
    have : (r.toNat + 1) * a.size = r.toNat * a.size + a.size := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · simp only [VCorr] at hv
    obtain ⟨-, hb, hc, hlt, hall, -⟩ := hv
    simp only [Value.record.sizeOf_spec, Map.mk.sizeOf_spec] at hs
    have hm : 4 * needMaxF kvs ≤ r.toNat * a.size + 4 := by
      rcases needMaxF_cases kvs with h | ⟨kv, hkv, h⟩
      · omega
      · obtain ⟨f, hf, -, hxf⟩ := FieldsIn_iff.mp hall kv hkv
        have hel : f.2.toNat + 1 ≤ r.toNat := by
          have := (hlt f hf).2; simp [UInt32.lt_iff_toNat_lt] at this; omega
        have := ih kv.2 (by
            have := List.sizeOf_lt_of_mem hkv
            rcases kv with ⟨k, x⟩
            simp only [Prod.mk.sizeOf_spec] at this ⊢; omega) f.2 hxf
        have := Nat.mul_le_mul_right a.size hel
        omega
    simp only [need]
    have : (r.toNat + 1) * a.size = r.toNat * a.size + a.size := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · simp [need]

/-- The bound in arena terms: `4 * need v ≤ (r + 1) * a.size + 4`. -/
public theorem VCorr.need_le {a : Arena} {v : Value} {r : Ref} (h : VCorr a v r) :
    4 * need v ≤ (r.toNat + 1) * a.size + 4 :=
  need_bound_aux a (sizeOf v + 1) v (by omega) r h

/-- The fuel the VM passes, `a.size * a.size + 1`, covers `need v + need w`. -/
public theorem need_add_le_vmFuel {a : Arena} {v w : Value} {r₁ r₂ : Ref}
    (h₁ : VCorr a v r₁) (h₂ : VCorr a w r₂) : need v + need w ≤ a.size * a.size + 1 := by
  have b₁ := h₁.need_le
  have b₂ := h₂.need_le
  have s₁ := h₁.size
  have s₂ := h₂.size
  have m₁ := Nat.mul_le_mul_right a.size (show r₁.toNat + 1 ≤ a.size by omega)
  have m₂ := Nat.mul_le_mul_right a.size (show r₂.toNat + 1 ≤ a.size by omega)
  have m₃ := Nat.mul_le_mul (show 2 ≤ a.size by omega) (show 2 ≤ a.size by omega)
  omega

/-- Adequacy of `refEq` at every fuel from the VM's choice `a.size * a.size + 1` on. -/
public theorem refEq_vcorr_vmFuel {a : Arena} {v w : Value} {r₁ r₂ : Ref} {fuel : Nat}
    (hcv : Canonical v) (hcw : Canonical w) (h₁ : VCorr a v r₁) (h₂ : VCorr a w r₂)
    (hf : a.size * a.size + 1 ≤ fuel) :
    refEq fuel a (a.tag r₁) r₁ (a.tag r₂) r₂ = .ofBool (v == w) :=
  refEq_vcorr hcv hcw h₁ h₂ (Nat.le_trans (need_add_le_vmFuel h₁ h₂) hf)

/-! ### `cellEq` on stack cells -/

/-- The `Int64` of a number: an integer, a decimal, a datetime or a
    duration. -/
public def numOf : Value → Option Int64
  | .prim (.int i)      => some i
  | .ext (.decimal d)   => some d
  | .ext (.datetime d)  => some d.val
  | .ext (.duration d)  => some d.val
  | _                   => none

/-- `pushNum` of a number's tag and `Int64` holds the number. -/
public theorem pushNum_numOf (a : Arena) {v : Value} {i : Int64} (hi : numOf v = some i)
    (hsz : a.data.size + 9 < UInt32.size) :
    VCorr (a.pushNum (valTag v) i).1 v (a.pushNum (valTag v) i).2 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [VCorr, valTag]; exact pushNum_at a _ _ hsz)

/-- A stack cell `(t, p)` holds `v`, with the value's tag as the cell tag:
    booleans and numbers inline (the payload is the value), every other value
    as an arena ref in the low 32 bits of the payload. -/
public def CellCorr (a : Arena) : Value → UInt8 → UInt64 → Prop
  | .prim (.bool b), t, p => t = TAG_BOOL ∧ p = (if b then 1 else 0)
  | .prim (.int i),  t, p => t = TAG_INT ∧ p = i.toUInt64
  | .ext (.decimal d), t, p => t = TAG_DEC ∧ p = d.toUInt64
  | .ext (.datetime d), t, p => t = TAG_DT ∧ p = d.val.toUInt64
  | .ext (.duration d), t, p => t = TAG_DUR ∧ p = d.val.toUInt64
  | v, t, p => t = valTag v ∧ VCorr a v p.toUInt32

theorem tagOf_bool {v : Value} (h : valTag v = TAG_BOOL) : ∃ b, v = .prim (.bool b) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p <;> simp_all [valTag, TAG_BOOL, TAG_INT, TAG_STR, TAG_UID]
  · simp [valTag, TAG_BOOL, TAG_SET] at h
  · simp [valTag, TAG_BOOL, TAG_REC] at h
  · cases x <;> simp [valTag, TAG_BOOL, TAG_IP, TAG_DEC, TAG_DT, TAG_DUR] at h

/-- The values with a number tag are the numbers. -/
public theorem isNum_valTag {v : Value} : isNum (valTag v) = true ↔ (numOf v).isSome := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p <;> simp [valTag, numOf]
  · simp [valTag, numOf]
  · simp [valTag, numOf]
  · cases x <;> simp [valTag, numOf]

/-- Two numbers of the same tag are equal when their `Int64`s are. -/
public theorem numOf_beq {v w : Value} {i j : Int64} (ht : valTag v = valTag w)
    (hv : numOf v = some i) (hw : numOf w = some j) : (v == w) = (i == j) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩ <;> rcases w with ⟨q⟩ | _ | _ | ⟨y⟩
  all_goals (try cases p) <;> (try cases q) <;> (try cases x) <;> (try cases y)
  all_goals simp [numOf] at hv hw
  all_goals (try (simp [valTag, TAG_INT, TAG_DEC, TAG_DT, TAG_DUR] at ht; done))
  all_goals (subst hv hw)
  all_goals (apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Value.prim.injEq, Prim.int.injEq,
    Value.ext.injEq, Ext.decimal.injEq, Ext.datetime.injEq, Ext.duration.injEq])
  · rename_i d₁ d₂; cases d₁; cases d₂; simp
  · rename_i d₁ d₂; cases d₁; cases d₂; simp

theorem CellCorr.tag {a : Arena} {v : Value} {t : UInt8} {p : UInt64} (h : CellCorr a v t p) :
    t = valTag v := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  · cases q <;> simp [CellCorr] at h <;> simp [valTag, h.1]
  · simp [CellCorr] at h; exact h.1
  · simp [CellCorr] at h; exact h.1
  · cases x <;> simp [CellCorr] at h <;> simp [valTag, h.1]

/-- A number cell holds the number's `Int64` inline. -/
public theorem CellCorr.num {a : Arena} {v : Value} {t : UInt8} {p : UInt64} {i : Int64}
    (h : CellCorr a v t p) (hi : numOf v = some i) : p = i.toUInt64 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [CellCorr] at h; exact h.2)

/-- A ref holding a number reads back its `Int64`. -/
public theorem VCorr.num {a : Arena} {v : Value} {r : Ref} {i : Int64}
    (h : VCorr a v r) (hi : numOf v = some i) : a.readInt r = i := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp only [VCorr] at h; exact h.2.2)

/-- A number as a cell: its tag and its `Int64`. -/
public theorem cell_of_num {a : Arena} {v : Value} {i : Int64} (hi : numOf v = some i) :
    CellCorr a v (valTag v) i.toUInt64 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at hi
  all_goals (subst hi; simp [CellCorr, valTag])

theorem CellCorr.vcorr {a : Arena} {v : Value} {t : UInt8} {p : UInt64} (h : CellCorr a v t p)
    (hb : valTag v ≠ TAG_BOOL) (hi : isNum (valTag v) = false) : VCorr a v p.toUInt32 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  · cases q <;> simp [valTag] at hb hi <;> simp [CellCorr] at h <;> exact h.2
  · simp [CellCorr] at h; exact h.2
  · simp [CellCorr] at h; exact h.2
  · cases x <;> simp [valTag] at hi
    simp [CellCorr] at h; exact h.2

/-- Adequacy of `cellEq` at the VM's fuel. -/
public theorem cellEq_vcorr {a : Arena} {v w : Value} {t₁ t₂ : UInt8} {p₁ p₂ : UInt64} {fuel : Nat}
    (hcv : Canonical v) (hcw : Canonical w)
    (h₁ : CellCorr a v t₁ p₁) (h₂ : CellCorr a w t₂ p₂) (hf : a.size * a.size + 1 ≤ fuel) :
    cellEq fuel a t₁ p₁ t₂ p₂ = .ofBool (v == w) := by
  have ht₁ := h₁.tag
  have ht₂ := h₂.tag
  by_cases htag : valTag v = valTag w
  case neg =>
    have : (t₁ != t₂) = true := by simpa [ht₁, ht₂] using htag
    simp [cellEq, this, tagOf_ne htag, FBool.ofBool]
  by_cases hb : valTag v = TAG_BOOL
  · obtain ⟨b₁, rfl⟩ := tagOf_bool hb
    obtain ⟨b₂, rfl⟩ := tagOf_bool (htag ▸ hb)
    simp only [CellCorr] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    cases b₁ <;> cases b₂ <;> simp [cellEq, FBool.ofBool]
  have hne : (t₁ != t₂) = false := by simp [ht₁, ht₂, htag]
  have hb' : (t₁ == TAG_BOOL) = false := by simp [ht₁, hb]
  cases hn : isNum (valTag v)
  case true =>
    obtain ⟨i₁, hi₁⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    obtain ⟨i₂, hi₂⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp (htag ▸ hn))
    have hn' : isNum t₁ = true := by rw [ht₁]; exact hn
    simp only [cellEq, hne, hb', hn', Bool.false_eq_true, ite_false, ite_true,
      h₁.num hi₁, h₂.num hi₂, numOf_beq htag hi₁ hi₂]
    apply ofBool_congr
    simp only [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt64.toInt64 h; simpa using this
    · intro h; rw [h]
  have hv := h₁.vcorr hb hn
  have hw := h₂.vcorr (htag ▸ hb) (htag ▸ hn)
  have e₁ : t₁ = a.tag p₁.toUInt32 := by rw [ht₁, hv.tag]
  have e₂ : t₂ = a.tag p₂.toUInt32 := by rw [ht₂, hw.tag]
  have hn' : isNum t₁ = false := by rw [ht₁]; exact hn
  simp only [cellEq, hne, hb', hn', Bool.false_eq_true, ite_false]
  rw [e₁, e₂]
  exact refEq_vcorr_vmFuel hcv hcw hv hw hf

/-! ### Set operators: `contains`, `containsAll`, `containsAny` -/

theorem mem_mk_iff {x : Value} {ws : List Value} : x ∈ Set.mk ws ↔ x ∈ ws :=
  (Set.mem_set_iff_mem_mk x ws).symm

/-- `setMem` is Cedar's `Set.contains` (the `contains` operator). -/
public theorem setMem_vcorr {a : Arena} {s : Set Value} {x : Value} {rs re : Ref} {fuel : Nat}
    (hcs : Canonical (.set s)) (hcx : Canonical x)
    (hs : VCorr a (.set s) rs) (hx : VCorr a x re) (hf : need x + need (.set s) ≤ fuel) :
    setMem fuel a re (a.tag re) rs (a.setCount rs) 0 = .ofBool (s.contains x) := by
  rcases s with ⟨ws⟩
  simp only [Canonical] at hcs
  simp only [need] at hf
  obtain ⟨b, hb, hiff⟩ := setMem_spec (refEq_ok hcx hx) hs hcs.2 (g := fuel) (by omega)
  rw [hb]
  apply ofBool_congr
  rw [hiff, Set.contains_prop_bool_equiv, mem_mk_iff]

/-- `setMem` at the VM's fuel for `setcon`. -/
public theorem setMem_vcorr_vmFuel {a : Arena} {s : Set Value} {x : Value} {rs re : Ref} {fuel : Nat}
    (hcs : Canonical (.set s)) (hcx : Canonical x)
    (hs : VCorr a (.set s) rs) (hx : VCorr a x re) (hf : a.size * a.size + 1 ≤ fuel) :
    setMem fuel a re (a.tag re) rs (a.setCount rs) 0 = .ofBool (s.contains x) :=
  setMem_vcorr hcs hcx hs hx (Nat.le_trans (need_add_le_vmFuel hx hs) hf)

/-- `setSubset r₁ … r₂` is Cedar's `s₁.subset s₂`. For `containsAll` the VM
    passes the top of the stack (Cedar's second operand `vs₂`) as `r₁`, and
    `apply₂ .containsAll (.set vs₁) (.set vs₂) = .ok (vs₂.subset vs₁)`. -/
public theorem setSubset_vcorr {a : Arena} {s₁ s₂ : Set Value} {r₁ r₂ : Ref} {fuel : Nat}
    (hc₁ : Canonical (.set s₁)) (hc₂ : Canonical (.set s₂))
    (h₁ : VCorr a (.set s₁) r₁) (h₂ : VCorr a (.set s₂) r₂)
    (hf : need (.set s₁) + need (.set s₂) ≤ fuel) :
    setSubset fuel a r₁ (a.setCount r₁) r₂ (a.setCount r₂) 0 = .ofBool (s₁.subset s₂) := by
  rcases s₁ with ⟨vs⟩
  rcases s₂ with ⟨ws⟩
  simp only [Canonical] at hc₁ hc₂
  simp only [need] at hf
  have HR : ∀ x ∈ vs, ∀ e, VCorr a x e → RefEqOk a x e := fun x hx _ hxe =>
    refEq_ok (CanonicalList_iff.mp hc₁.2 x hx) hxe
  obtain ⟨b, hb, hiff⟩ := setSubset_spec h₁ h₂ hc₁.2 hc₂.2 HR (g := fuel) (by omega)
  rw [hb]
  apply ofBool_congr
  rw [hiff]
  show _ ↔ Set.mk vs ⊆ Set.mk ws
  rw [Set.subset_def]
  simp only [mem_mk_iff]

public theorem setSubset_vcorr_vmFuel {a : Arena} {s₁ s₂ : Set Value} {r₁ r₂ : Ref} {fuel : Nat}
    (hc₁ : Canonical (.set s₁)) (hc₂ : Canonical (.set s₂))
    (h₁ : VCorr a (.set s₁) r₁) (h₂ : VCorr a (.set s₂) r₂)
    (hf : a.size * a.size + 1 ≤ fuel) :
    setSubset fuel a r₁ (a.setCount r₁) r₂ (a.setCount r₂) 0 = .ofBool (s₁.subset s₂) :=
  setSubset_vcorr hc₁ hc₂ h₁ h₂ (Nat.le_trans (need_add_le_vmFuel h₁ h₂) hf)

/-- `anyInSet rb … ra` is Cedar's `sa.intersects sb`. For `containsAny` the VM
    passes Cedar's first operand `vs₁` as `ra` and the second `vs₂` as `rb`, and
    `apply₂ .containsAny (.set vs₁) (.set vs₂) = .ok (vs₁.intersects vs₂)`. -/
public theorem anyInSet_vcorr {a : Arena} {sa sb : Set Value} {ra rb : Ref} {fuel : Nat}
    (hca : Canonical (.set sa)) (hcb : Canonical (.set sb))
    (ha : VCorr a (.set sa) ra) (hb : VCorr a (.set sb) rb)
    (hf : need (.set sb) + need (.set sa) ≤ fuel) :
    anyInSet fuel a rb (a.setCount rb) ra (a.setCount ra) 0 = .ofBool (sa.intersects sb) := by
  rcases sa with ⟨us⟩
  rcases sb with ⟨vs⟩
  simp only [Canonical] at hca hcb
  simp only [need] at hf
  obtain ⟨-, -, hel, hcov⟩ := hb.set_inv
  have hcv := CanonicalList_iff.mp hcb.2
  have H : ∀ j, j < a.setCount rb → ∃ b,
      setMem fuel a (a.setElem rb j) (a.tag (a.setElem rb j)) ra (a.setCount ra) 0 = .ofBool b ∧
      (b = true ↔ ∃ x ∈ vs, VCorr a x (a.setElem rb j) ∧ x ∈ us) := by
    intro j hj
    obtain ⟨x, hx, hxv⟩ := hel j hj
    obtain ⟨b, hb, hiff⟩ := setMem_spec (refEq_ok (hcv x hx) hxv) ha hca.2 (g := fuel)
      (by have := le_needMax hx; omega)
    refine ⟨b, hb, hiff.trans ⟨fun h => ⟨x, hx, hxv, h⟩, ?_⟩⟩
    rintro ⟨x', hx', hx'v, hx'u⟩
    have := VCorr.unique hxv hx'v (hcv x hx) (hcv x' hx')
    subst this; exact hx'u
  obtain ⟨b, hb, hiff⟩ := anyInSet_loop H _ 0 rfl
  rw [hb]
  apply ofBool_congr
  rw [hiff, Set.intersects_iff_exists]
  simp only [mem_mk_iff]
  constructor
  · rintro ⟨j, -, -, x, hx, -, hxu⟩; exact ⟨x, hxu, hx⟩
  · rintro ⟨x, hxu, hx⟩
    obtain ⟨j, hj, hxv⟩ := hcov x hx
    exact ⟨j, Nat.zero_le _, hj, x, hx, hxv, hxu⟩

public theorem anyInSet_vcorr_vmFuel {a : Arena} {sa sb : Set Value} {ra rb : Ref} {fuel : Nat}
    (hca : Canonical (.set sa)) (hcb : Canonical (.set sb))
    (ha : VCorr a (.set sa) ra) (hb : VCorr a (.set sb) rb)
    (hf : a.size * a.size + 1 ≤ fuel) :
    anyInSet fuel a rb (a.setCount rb) ra (a.setCount ra) 0 = .ofBool (sa.intersects sb) :=
  anyInSet_vcorr hca hcb ha hb (Nat.le_trans (need_add_le_vmFuel hb ha) hf)

/-! ### Records: `recFind` is `Map.find?` -/

/-- On a well-formed record, `recFind` from index 0 finds exactly the keys of
    `Map.find?`, and the ref it returns holds the bound value. No fuel and no
    canonicity of the values are needed. -/
public theorem recFind_vcorr {a : Arena} {m : Map Attr Value} {r : Ref} {k : Attr}
    (hwf : m.WellFormed) (h : VCorr a (.record m) r) :
    (recFind a r (a.recCount r) k 0 = none ↔ m.find? k = none) ∧
    (∀ vr, recFind a r (a.recCount r) k 0 = some vr → ∃ v, m.find? k = some v ∧ VCorr a v vr) := by
  rcases m with ⟨kvs⟩
  have ⟨hnone, hsome⟩ := recFind_spec (key := k) h
  have hsome' : ∀ vr, recFind a r (a.recCount r) k 0 = some vr →
      ∃ v, (Map.mk kvs).find? k = some v ∧ VCorr a v vr := by
    intro vr hr
    obtain ⟨v, hv, hvr⟩ := hsome vr hr
    exact ⟨v, (Map.in_list_iff_find?_some hwf).mp (by simpa using hv), hvr⟩
  refine ⟨?_, hsome'⟩
  cases hr : recFind a r (a.recCount r) k 0 with
  | none =>
    simp only [true_iff]
    exact Map.all_absent_find?_none (fun v hv => hnone hr v (by simpa using hv))
  | some vr =>
    obtain ⟨v, hv, -⟩ := hsome' vr hr
    simp [hv]

/-- `hasAttr` on a record: `recFind` succeeds iff `Map.contains`. -/
public theorem recFind_isSome_vcorr {a : Arena} {m : Map Attr Value} {r : Ref} {k : Attr}
    (hwf : m.WellFormed) (h : VCorr a (.record m) r) :
    (recFind a r (a.recCount r) k 0).isSome = m.contains k := by
  have ⟨hn, hs⟩ := recFind_vcorr (k := k) hwf h
  apply Bool.eq_iff_iff.mpr
  rw [Map.contains_iff_some_find?]
  cases hr : recFind a r (a.recCount r) k 0 with
  | none =>
    have := hn.mp hr
    simp [this]
  | some vr =>
    obtain ⟨v, hv, -⟩ := hs vr hr
    simp [hv]

end Cedarx.Packed
