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

import CedarcProofs.Eq

/-!
# Types: equality, `lub?`, lookups

`cty_eq` decides equality of `CedarType`, `lub` is `lub?`, and the lookups (`find_field`,
`find_ets`, `valid_uid`, `acts_contain`) are `Map.find?`, `isValidEntityUID` and
`Map.contains` on the lists the maps hold.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

def RFieldP (f : cedarc_kernel.types.Field) (p : Attr × QualifiedType) : Prop :=
  RStr f.attr p.1 ∧ RQual f.required f.ty p.2

theorem RFields_iff : ∀ (l : List cedarc_kernel.types.Field) (l' : List (Attr × QualifiedType)),
    RFields l l' ↔ List.Forall₂ RFieldP l l'
  | [], [] => by simp [RFields]
  | [], _ :: _ => by simp [RFields]
  | _ :: _, [] => by simp [RFields]
  | .mk a r t :: fs, (a', q) :: kvs => by
    simp only [RFields, List.forall₂_cons, RFieldP, cedarc_kernel.types.Field.attr._simpLemma_,
      cedarc_kernel.types.Field.required._simpLemma_, cedarc_kernel.types.Field.ty._simpLemma_, RFields_iff fs kvs,
      and_assoc]

/-- The type in a qualified type. -/
def qty : QualifiedType → CedarType
  | .optional t | .required t => t

theorem RQual_iff {r : Bool} {t : cedarc_kernel.types.CedarType} {q : QualifiedType} :
    RQual r t q ↔ RTy t (qty q) ∧ q = (if r then .required (qty q) else .optional (qty q)) := by
  cases r <;> cases q <;> simp [RQual, qty]

theorem qual_eq {r1 r2 : Bool} {t1 t2 : cedarc_kernel.types.CedarType} {q1 q2 : QualifiedType}
    (h1 : RQual r1 t1 q1) (h2 : RQual r2 t2 q2) : q1 = q2 ↔ r1 = r2 ∧ qty q1 = qty q2 := by
  rw [RQual_iff] at h1 h2
  rw [h1.2, h2.2]
  cases r1 <;> cases r2 <;> simp [qty]

theorem bt_eq_ok (a b : cedarc_kernel.types.BoolType) {r : Bool} (h : cedarc_kernel.eq.bt_eq a b = ok r) :
    r = decide (absBT a = absBT b) := by
  unfold cedarc_kernel.eq.bt_eq at h
  cases a <;> cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absBT]

theorem ext_eq_ok (a b : cedarc_kernel.types.ExtType) {r : Bool} (h : cedarc_kernel.eq.ext_eq a b = ok r) :
    r = decide (absExt a = absExt b) := by
  unfold cedarc_kernel.eq.ext_eq at h
  cases a <;> cases b <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absExt]

theorem record_eq_iff (m1 m2 : RecordType) :
    CedarType.record m1 = CedarType.record m2 ↔ m1.toList = m2.toList := by
  cases m1; cases m2; simp [Map.toList]

theorem pair_eq_iff {α β} (a b : α × β) : a = b ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  cases a; cases b; simp

theorem cty_eq_rel : ∀ (n : Nat) (a : cedarc_kernel.types.CedarType), tsz a < n →
    ∀ (b : cedarc_kernel.types.CedarType) (a' b' : CedarType), RTy a a' → RTy b b' →
    ∀ r, cedarc_kernel.eq.cty_eq a b = ok r → r = decide (a' = b')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, a, hn, b, a', b', ha, hb, r, h => by
    rw [cedarc_kernel.eq.cty_eq.eq_def] at h
    cases a <;> cases a' <;> simp only [RTy] at ha <;> cases b <;> dsimp only at h <;>
      cases b' <;> simp only [RTy] at hb <;> (try simp only [Result.ok.injEq] at h)
    all_goals try (subst h; first
      | exact (decide_eq_false (by intro e; cases e)).symm
      | exact (decide_eq_true rfl).symm)
    · rw [bt_eq_ok _ _ h, ha, hb]; simp
    · rw [name_eq_rel ha hb h]; simp
    · rename_i x x' y y'
      rw [cty_eq_rel n x (by simp only [tsz] at hn; omega) y x' y' ha hb r h]; simp
    · rename_i x m y m'
      rw [RFields_iff] at ha hb
      have hla := ha.length_eq
      have hlb := hb.length_eq
      simp only [deref_bind] at h
      rw [cedarc_kernel.eq.fields_eq.eq_1] at h
      split at h
      · rename_i hne
        simp only [Result.ok.injEq] at h; subst h
        rw [usize_ne_len] at hne
        simp only [false_eq_decide_iff, record_eq_iff]; intro e; rw [e] at hla; exact hne (by omega)
      · rename_i hne
        have hl : x.val.length = y.val.length := by
          by_contra hc; exact hne ((usize_ne_len x y).mpr hc)
        have := all_loop x.val.length (fun j => m.toList[j]? = m'.toList[j]?)
          (cedarc_kernel.eq.fields_eq_loop x y) (by
            intro i r h
            rw [cedarc_kernel.eq.fields_eq_loop.eq_1] at h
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
              have hq := qual_eq ea.2 eb.2
              rw [List.getElem?_eq_getElem (by omega : i.val < m.toList.length),
                List.getElem?_eq_getElem (by omega : i.val < m'.toList.length),
                Option.some.injEq, pair_eq_iff, hq]
              refine Or.inl ⟨hi, ?_⟩
              subst e1
              split at h3
              · rename_i hb2
                split at h3
                · rename_i hreq
                  obtain ⟨b2, hb2', h4⟩ := bind_eq_ok h3
                  have hsz := tsz_get x i.val hi
                  have e2 := cty_eq_rel n _ (by omega) _ _ _ (RQual_iff.mp ea.2).1
                    (RQual_iff.mp eb.2).1 b2 hb2'
                  subst e2
                  split at h4
                  · rename_i hb3
                    obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
                    exact Or.inr ⟨⟨by simpa using hb2, hreq, by simpa using hb3⟩, i1, add1_eq_ok hi1, h5⟩
                  · rename_i hb3
                    simp only [Result.ok.injEq] at h4; subst h4
                    exact Or.inl ⟨fun ⟨_, _, h⟩ => hb3 (by simpa using h), rfl⟩
                · rename_i hreq
                  simp only [Result.ok.injEq] at h3; subst h3
                  exact Or.inl ⟨fun ⟨_, h, _⟩ => hreq h, rfl⟩
              · rename_i hb2
                simp only [Result.ok.injEq] at h3; subst h3
                exact Or.inl ⟨fun ⟨h, _, _⟩ => hb2 (by simpa using h), rfl⟩
            · rename_i hi; rw [usize_lt_len] at hi
              simp only [Result.ok.injEq] at h
              exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
        have : r = true ↔ m.toList = m'.toList := by
          rw [this, list_eq_iff m.toList m'.toList]; simp [← hla, ← hlb, hl]
        cases r <;> simp_all [record_eq_iff]
    · rw [ext_eq_ok _ _ h, ha, hb]; simp

theorem cty_eq_rel' {a b : cedarc_kernel.types.CedarType} {a' b' : CedarType} (ha : RTy a a') (hb : RTy b b')
    {r : Bool} (h : cedarc_kernel.eq.cty_eq a b = ok r) : r = decide (a' = b') :=
  cty_eq_rel (tsz a + 1) a (by omega) b a' b' ha hb r h

end CedarcProofs
