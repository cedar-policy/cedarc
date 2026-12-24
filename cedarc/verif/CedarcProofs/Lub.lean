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

import CedarcProofs.Types

/-! # `lub` is `lub?` -/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

theorem lub_bool_ok (x y : cedarc_kernel.types.BoolType) {r} (h : cedarc_kernel.lub.lub_bool x y = ok r) :
    absBT r = lubBool (absBT x) (absBT y) := by
  unfold cedarc_kernel.lub.lub_bool at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have := bt_eq_ok _ _ hb
  split at h1
  · rw [clone_bt_ok _ _ h1]; cases x <;> cases y <;> simp_all [lubBool, absBT]
  · simp only [Result.ok.injEq] at h1; subst h1
    cases x <;> cases y <;> simp_all [lubBool, absBT]

theorem lub_eq_case {a b : cedarc_kernel.types.CedarType} {a' b' : CedarType} (ha : RTy a a') (hb : RTy b b')
    {r} (h : cedarc_kernel.lub.lub_eq a b = ok r) (hl : lub? a' b' = if a' = b' then some a' else none) :
    ROptTy r (lub? a' b') := by
  unfold cedarc_kernel.lub.lub_eq at h
  obtain ⟨c, hc, h1⟩ := bind_eq_ok h
  have := cty_eq_rel' ha hb hc
  rw [hl]
  split at h1
  · obtain ⟨t, ht, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_cty_ok' _ _ ht]
    subst this; simp_all [ROptTy]
  · simp only [Result.ok.injEq] at h1; subst h1 this; simp_all [ROptTy]

theorem lubQual_eq {r1 r2 : Bool} {t1 t2 : cedarc_kernel.types.CedarType} {q1 q2 : QualifiedType}
    (h1 : RQual r1 t1 q1) (h2 : RQual r2 t2 q2) :
    lubQualifiedType q1 q2 =
      if r1 = r2 then (lub? (qty q1) (qty q2)).map (if r1 then .required else .optional) else none := by
  cases r1 <;> cases r2 <;> cases q1 <;> cases q2 <;> simp [RQual] at h1 h2 <;>
    simp [lubQualifiedType, qty] <;> cases lub? _ _ <;> rfl

theorem lubRecordType_nil : lubRecordType [] [] = some [] := by simp [lubRecordType]

theorem lubRecordType_cons (k1 k2 : Attr) (v1 v2 : QualifiedType) (r1 r2) :
    lubRecordType ((k1, v1) :: r1) ((k2, v2) :: r2) =
      (if k1 != k2 then none else do
        let ty ← lubQualifiedType v1 v2
        let tys ← lubRecordType r1 r2
        some ((k1, ty) :: tys)) := by
  simp [lubRecordType]

theorem lub_fields_loop_rel (x y : alloc.vec.Vec cedarc_kernel.types.Field) (l1 l2 : List (Attr × QualifiedType))
    (ha : List.Forall₂ RFieldP x.val l1) (hb : List.Forall₂ RFieldP y.val l2)
    (hl : x.val.length = y.val.length)
    (ih : ∀ j (hj : j < x.val.length) (b : cedarc_kernel.types.CedarType) (a' b' : CedarType),
      RTy x.val[j].ty a' → RTy b b' → ∀ r, cedarc_kernel.lub.lub x.val[j].ty b = ok r → ROptTy r (lub? a' b')) :
    ∀ out (i : Usize) o, cedarc_kernel.lub.lub_fields_loop x y out i = ok o →
      (o = none ∧ lubRecordType (l1.drop i.val) (l2.drop i.val) = none) ∨
      (∃ v L, o = some v ∧ lubRecordType (l1.drop i.val) (l2.drop i.val) = some L ∧
        ∃ ys, v.val = out.val ++ ys ∧ List.Forall₂ RFieldP ys L) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  intro out i o h
  induction hm : x.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.lub.lub_fields_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h; subst h
      right
      refine ⟨out, [], rfl, ?_, [], by simp, List.Forall₂.nil⟩
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), lubRecordType_nil]
  | succ m ihm =>
    rw [cedarc_kernel.lub.lub_fields_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨fa, hfa, h1⟩ := bind_eq_ok h
      obtain ⟨fb, hfb, h2⟩ := bind_eq_ok h1
      obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok hfa
      obtain ⟨hlt', rfl⟩ := index_eq_ok hfb
      have ea := ha.get hi (by omega)
      have eb := hb.get hlt' (by omega)
      simp only [List.get_eq_getElem] at ea eb
      have e1 := bytes_eq_rel ea.1 eb.1 hb1
      have hq := lubQual_eq ea.2 eb.2
      rw [List.drop_eq_getElem_cons (by omega : i.val < l1.length),
        List.drop_eq_getElem_cons (by omega : i.val < l2.length)]
      generalize l1[i.val] = p1 at ea e1 hq ⊢
      generalize l2[i.val] = p2 at eb e1 hq ⊢
      obtain ⟨k1, q1⟩ := p1
      obtain ⟨k2, q2⟩ := p2
      rw [lubRecordType_cons]
      try simp only at e1 hq ea eb
      subst e1
      split at h3
      · rename_i hk
        have hk' : k1 = k2 := by simpa using hk
        simp only [hk', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        split at h3
        · rename_i hreq
          simp only [Result.ok.injEq] at h3; subst h3
          left; refine ⟨rfl, ?_⟩
          rw [hq]; simp [show ¬ (x.val[i.val].required = y.val[i.val].required) by simpa using hreq]
        · rename_i hreq
          have hreq' : x.val[i.val].required = y.val[i.val].required := by simpa using hreq
          obtain ⟨o', ho', h4⟩ := bind_eq_ok h3
          have e2 := ih i.val hi _ _ _ (RQual_iff.mp ea.2).1 (RQual_iff.mp eb.2).1 o' ho'
          rw [hq]; simp only [hreq', ↓reduceIte]
          cases o' with
          | none =>
            simp only [Result.ok.injEq] at h4; subst h4
            cases hlub : lub? (qty q1) (qty q2) <;> simp_all [ROptTy]
          | some t =>
            cases hlub : lub? (qty q1) (qty q2) with
            | none => simp_all [ROptTy]
            | some t' =>
              rw [hlub] at e2; simp only [ROptTy] at e2
              dsimp only at h4
              obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
              obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
              obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
              rw [clone_bytes_ok _ _ hv] at ho1
              have hi1' := add1_eq_ok hi1
              rcases ihm out1 i1 h7 (by omega) with ⟨ho, hn⟩ | ⟨v', L, ho, hL, ys, hv', hf⟩
              · left; refine ⟨ho, ?_⟩
                rw [hi1'] at hn
                simp [hn]
              · right
                rw [hi1'] at hL
                refine ⟨v', (k2, (if y.val[i.val].required = true then Qualified.required else
                  Qualified.optional) t') :: L, ho, by simp [hL],
                  cedarc_kernel.types.Field.mk x.val[i.val].attr x.val[i.val].required t :: ys,
                  by rw [hv', push_eq_ok ho1]; simp, ?_⟩
                refine List.Forall₂.cons ⟨by simpa [hk'] using ea.1, ?_⟩ hf
                show RQual x.val[i.val].required t _
                rw [hreq']
                cases y.val[i.val].required <;> simpa [RQual] using e2
      · rename_i hk
        simp only [Result.ok.injEq] at h3; subst h3
        left; refine ⟨rfl, ?_⟩
        have hk' : ¬ k1 = k2 := by simpa using hk
        simp [hk']
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem lub_rel : ∀ (n : Nat) (a : cedarc_kernel.types.CedarType), tsz a < n →
    ∀ (b : cedarc_kernel.types.CedarType) (a' b' : CedarType), RTy a a' → RTy b b' →
    ∀ r, cedarc_kernel.lub.lub a b = ok r → ROptTy r (lub? a' b')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, a, hn, b, a', b', ha, hb, r, h => by
    have ha0 := ha
    have hb0 := hb
    rw [cedarc_kernel.lub.lub.eq_def] at h
    cases a <;> cases a' <;> simp only [RTy] at ha <;> cases b <;> dsimp only at h <;>
      cases b' <;> simp only [RTy] at hb
    all_goals try (exact lub_eq_case ha0 hb0 h (by simp [lub?]))
    · rename_i x x' y y'
      obtain ⟨bt, hbt, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [lub?, ROptTy, RTy]
      rw [lub_bool_ok _ _ hbt, ha, hb]
    · rename_i x x' y y'
      obtain ⟨o, ho, h1⟩ := bind_eq_ok h
      have := lub_rel n x (by simp only [tsz] at hn; omega) y x' y' ha hb o ho
      simp only [lub?]
      cases o <;> dsimp only at h1 <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;>
        cases hl : lub? x' y' <;> simp_all [ROptTy, RTy]
    · rename_i x m y m'
      simp only [deref_bind, rc_new_bind] at h
      obtain ⟨o, ho, h1⟩ := bind_eq_ok h
      rw [RFields_iff] at ha hb
      have hla := ha.length_eq
      have hlb := hb.length_eq
      have hlub : lub? (.record m) (.record m') =
          (lubRecordType m.toList m'.toList).map (fun l => .record (Map.mk l)) := by
        cases m; cases m'; simp [lub?, Map.toList]; cases lubRecordType _ _ <;> rfl
      rw [hlub]
      rw [cedarc_kernel.lub.lub_fields.eq_1] at ho
      split at ho
      · rename_i hne
        simp only [Result.ok.injEq] at ho; subst ho
        simp only [Result.ok.injEq] at h1; subst h1
        rw [usize_ne_len] at hne
        have : lubRecordType m.toList m'.toList = none := by
          clear ha hb hlub
          generalize m.toList = l1 at *
          generalize m'.toList = l2 at *
          have : l1.length ≠ l2.length := by omega
          clear hla hlb hne
          induction l1 generalizing l2 with
          | nil => cases l2 <;> simp_all [lubRecordType]
          | cons p l1 ih =>
            cases l2 with
            | nil => simp [lubRecordType]
            | cons q l2 =>
              obtain ⟨k1, v1⟩ := p; obtain ⟨k2, v2⟩ := q
              rw [lubRecordType_cons]
              split
              · rfl
              · simp [ih l2 (by simpa using this)]
        simp [this, ROptTy]
      · rename_i hne
        have hl : x.val.length = y.val.length := by
          by_contra hc; exact hne ((usize_ne_len x y).mpr hc)
        have := lub_fields_loop_rel x y _ _ ha hb hl (fun j hj b a' b' h1 h2 r h3 =>
          lub_rel n _ (by have := tsz_get x j hj; omega) b a' b' h1 h2 r h3) _ _ o ho
        rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_zero] at this
        rcases this with ⟨rfl, hn⟩ | ⟨v, L, rfl, hL, ys, hv, hf⟩
        · dsimp only at h1
          simp only [Result.ok.injEq] at h1; subst h1; simp [hn, ROptTy]
        · dsimp only at h1
          simp only [Result.ok.injEq] at h1; subst h1
          simp only [hL, Option.map_some, ROptTy, RTy]
          rw [RFields_iff]
          simpa [Map.toList, hv] using hf

theorem lub_rel' {a b : cedarc_kernel.types.CedarType} {a' b' : CedarType} (ha : RTy a a') (hb : RTy b b')
    {r} (h : cedarc_kernel.lub.lub a b = ok r) : ROptTy r (lub? a' b') :=
  lub_rel (tsz a + 1) a (by omega) b a' b' ha hb r h

end CedarcProofs
