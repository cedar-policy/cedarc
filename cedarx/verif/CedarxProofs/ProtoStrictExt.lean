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

import CedarxProofs.ProtoStrictValue

/-!
# Extension calls in the strict decoder

`is_word` and `ext_fn` (`kernel/src/proto.rs`): the name of an extension function must be one of
`decimal`, `ip`, `datetime`, `duration` and `offset`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace CedarxProofs.ProtoStrict

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName

theorem is_word_loop_iff (b : Slice Std.U8) (o n : Std.Usize) (a : Array Std.U8 8#usize)
    (hn : n.val ≤ 8) (hb : o.val + n.val ≤ b.length) :
    ∀ (m : Nat) (i : Std.Usize), n.val - i.val ≤ m → i.val ≤ n.val →
      proto.is_word_loop b o n a i ⦃ r =>
        (r = true ↔ ∀ j, i.val ≤ j → j < n.val → b.val[o.val + j]! = a.val[j]!) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro i hm hi
    unfold proto.is_word_loop
    have hlt : ¬ i < n := by scalar_tac
    simp only [hlt, ↓reduceIte, WP.spec_ok, true_iff]
    intro j h1 h2; omega
  | succ m ih =>
    intro i hm hi
    have hal : a.val.length = 8 := a.property
    unfold proto.is_word_loop
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < n.val := hlt
      have hbl : b.length = b.val.length := rfl
      step*
      · have e1 : b.val[o.val + i.val]! = i2 := by
          rw [getElem!_pos b.val (o.val + i.val) (by scalar_tac), i2_post]; congr 1; scalar_tac
        have e2 : a.val[i.val]! = i3 := by
          rw [getElem!_pos a.val i.val (by scalar_tac), i3_post]
        constructor
        · simp
        · intro hall
          have := hall i.val le_rfl hlt'
          rw [e1, e2] at this
          simp [this] at *
      · have e1 : b.val[o.val + i.val]! = i2 := by
          rw [getElem!_pos b.val (o.val + i.val) (by scalar_tac), i2_post]; congr 1; scalar_tac
        have e2 : a.val[i.val]! = i3 := by
          rw [getElem!_pos a.val i.val (by scalar_tac), i3_post]
        have heq : i2 = i3 := UScalar.eq_of_val_eq (by simpa using ‹¬(i2 != i3) = true›)
        rw [r_post]
        constructor
        · intro hall j hj1 hj2
          by_cases hj : j = i.val
          · subst hj; rw [e1, e2, heq]
          · exact hall j (by scalar_tac) hj2
        · intro hall j hj1 hj2
          exact hall j (by scalar_tac) hj2
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : ¬ i.val < n.val := hlt
      simp only [true_iff]
      intro j h1 h2; omega

theorem is_word_iff (v : alloc.vec.Vec Std.U8) (k : Std.Usize) (a : Array Std.U8 8#usize)
    (hk : k.val ≤ 8) :
    proto.is_word (alloc.vec.Vec.deref v) 0#usize (alloc.vec.Vec.len v) (k, a) ⦃ r =>
      (r = true ↔ v.val.map toU8 = (a.val.take k.val).map toU8) ⦄ := by
  have hal : a.val.length = 8 := a.property
  have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hlv : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  unfold proto.is_word
  simp only [uncurry_apply_pair]
  by_cases h1 : (alloc.vec.Vec.len v != k) = true
  · simp only [h1, ↓reduceIte, WP.spec_ok]
    have hne : v.val.length ≠ k.val := by
      intro hh; apply (bne_iff_ne.mp h1); apply UScalar.eq_of_val_eq; rw [hlv, hh]
    constructor
    · simp
    · intro hh
      have := congrArg List.length hh
      simp only [List.length_map, List.length_take] at this
      omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have heq : v.val.length = k.val := by
      have h1' := h1
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1'
      rw [← hlv, h1']
    have h2 : ¬ alloc.vec.Vec.len v > 8#usize := by scalar_tac
    simp only [h2, ↓reduceIte]
    have hb : (0#usize : Std.Usize).val + (alloc.vec.Vec.len v).val ≤ (alloc.vec.Vec.deref v).length := by
      simp [alloc.vec.Vec.deref, Slice.length, hlv]
    refine WP.spec_mono (is_word_loop_iff (alloc.vec.Vec.deref v) 0#usize (alloc.vec.Vec.len v) a
      (by scalar_tac) hb (alloc.vec.Vec.len v).val 0#usize (by simp) (by simp)) ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall
      apply List.ext_getElem
      · simp [heq]; omega
      · intro j h1 h2'
        have := hall j (by simp) (by simp [hlv]; simp at h1; omega)
        rw [hdv] at this
        simp only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add] at this
        simp only [List.length_map] at h1
        rw [getElem!_pos v.val j h1, getElem!_pos a.val j (by omega)] at this
        simp only [List.getElem_map, List.getElem_take, this]
    · intro hh j hj1 hj2
      have hj2' : j < v.val.length := by simp [hlv] at hj2; exact hj2
      rw [hdv]
      simp only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add]
      rw [getElem!_pos v.val j hj2', getElem!_pos a.val j (by omega)]
      have := congrArg (fun l => l[j]?) hh
      simp only [List.getElem?_map, List.getElem?_take] at this
      have hjk : j < k.val := by omega
      rw [ite_eq_left hjk, List.getElem?_eq_getElem hj2', List.getElem?_eq_getElem (by omega : j < a.val.length)] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact toU8_inj this

def wDecimal : List UInt8 := [100, 101, 99, 105, 109, 97, 108]
def wIp : List UInt8 := [105, 112]
def wDatetime : List UInt8 := [100, 97, 116, 101, 116, 105, 109, 101]
def wDuration : List UInt8 := [100, 117, 114, 97, 116, 105, 111, 110]
def wOffset : List UInt8 := [111, 102, 102, 115, 101, 116]

/-- The code of the extension function that a name stands for (`FN_DECIMAL` to `FN_OFFSET`). -/
def extFn (d : ByteArray) (s e : Nat) : Option Nat :=
  match nameInto d s e with
  | none => none
  | some nm =>
    if nm = wDecimal then some 1
    else if nm = wIp then some 2
    else if nm = wDatetime then some 3
    else if nm = wDuration then some 4
    else if nm = wOffset then some 5
    else none

theorem words_check :
    (((Array.make 8#usize [100#u8, 101#u8, 99#u8, 105#u8, 109#u8, 97#u8, 108#u8, 0#u8] :
        Array Std.U8 8#usize).val.take 7).map toU8 = wDecimal) ∧
    (((Array.make 8#usize [105#u8, 112#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] :
        Array Std.U8 8#usize).val.take 2).map toU8 = wIp) ∧
    (((Array.make 8#usize [100#u8, 97#u8, 116#u8, 101#u8, 116#u8, 105#u8, 109#u8, 101#u8] :
        Array Std.U8 8#usize).val.take 8).map toU8 = wDatetime) ∧
    (((Array.make 8#usize [100#u8, 117#u8, 114#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8] :
        Array Std.U8 8#usize).val.take 8).map toU8 = wDuration) ∧
    (((Array.make 8#usize [111#u8, 102#u8, 102#u8, 115#u8, 101#u8, 116#u8, 0#u8, 0#u8] :
        Array Std.U8 8#usize).val.take 6).map toU8 = wOffset) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem usize_lits : (2#usize : Std.Usize).val = 2 ∧ (6#usize : Std.Usize).val = 6 ∧
    (7#usize : Std.Usize).val = 7 ∧ (8#usize : Std.Usize).val = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac

theorem ext_fn_complete (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (hsz : 2 * b.length + 2 ≤ Usize.max) {c : Nat}
    (h : extFn (sBytes b) s.val e.val = some c) :
    proto.ext_fn b s e ⦃ res => ∃ f, res = .Ok f ∧ f.val = c ⦄ := by
  unfold extFn at h
  rcases hn : nameInto (sBytes b) s.val e.val with _ | nm
  · simp [hn] at h
  · simp only [hn] at h
    unfold proto.ext_fn
    apply WP.spec_bind (name_into_complete b s e he hse (alloc.vec.Vec.new Std.U8)
      (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new]; omega) hn)
    rintro ⟨r, nm'⟩ ⟨out', heq, hmap, hlen⟩
    obtain ⟨rfl, rfl⟩ : r = .Ok () ∧ nm' = out' := by
      simp only [Prod.mk.injEq] at heq; exact heq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    have hmap' : nm'.val.map toU8 = nm := by simpa [alloc.vec.Vec.new] using hmap
    have hl8 : nm.length ≤ 8 := by
      by_cases a1 : nm = wDecimal
      · rw [a1]; decide
      by_cases a2 : nm = wIp
      · rw [a2]; decide
      by_cases a3 : nm = wDatetime
      · rw [a3]; decide
      by_cases a4 : nm = wDuration
      · rw [a4]; decide
      by_cases a5 : nm = wOffset
      · rw [a5]; decide
      simp [a1, a2, a3, a4, a5] at h
    have hlv : (alloc.vec.Vec.len nm').val = nm.length := by
      have := congrArg List.length hmap'
      simp only [List.length_map] at this
      simp [alloc.vec.Vec.len, this]
    have hn8 : ¬ alloc.vec.Vec.len nm' > 8#usize := by
      intro hh
      have := (UScalar.lt_equiv _ _).mp hh
      have e8 : (8#usize).val = 8 := rfl
      omega
    simp only [hn8, ↓reduceIte]
    obtain ⟨wd, wi, wt, wu, wo⟩ := words_check
    obtain ⟨u2, u6, u7, u8⟩ := usize_lits
    have isw : ∀ (k : Std.Usize) (a : Array Std.U8 8#usize), k.val ≤ 8 →
      proto.is_word (alloc.vec.Vec.deref nm') 0#usize (alloc.vec.Vec.len nm') (k, a) ⦃ r =>
        (r = true ↔ nm = (a.val.take k.val).map toU8) ⦄ := fun k a hk =>
      WP.spec_mono (is_word_iff nm' k a hk) (fun r hr => by rw [hr, hmap'])
    apply WP.spec_bind (isw 7#usize (Array.make 8#usize [100#u8, 101#u8, 99#u8, 105#u8, 109#u8, 97#u8, 108#u8, 0#u8]) (by omega))
    intro b0 hb0
    simp only [u7] at hb0
    rw [wd] at hb0
    by_cases h0 : nm = wDecimal
    · have e : b0 = true := hb0.mpr h0
      simp only [e, ↓reduceIte]
      show (ok (core.result.Result.Ok proto.FN_DECIMAL) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [ite_eq_left h0] at h
      simp only [Option.some.injEq] at h
      rw [← h]; simp [proto.FN_DECIMAL]
    · have e : ¬ b0 = true := fun hh => h0 (hb0.mp hh)
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (isw 2#usize (Array.make 8#usize [105#u8, 112#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) (by omega))
      intro b1 hb1
      simp only [u2] at hb1
      rw [wi] at hb1
      by_cases h1 : nm = wIp
      · have e : b1 = true := hb1.mpr h1
        simp only [e, ↓reduceIte]
        show (ok (core.result.Result.Ok proto.FN_IP) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        refine ⟨_, rfl, ?_⟩
        rw [ite_eq_right h0, ite_eq_left h1] at h
        simp only [Option.some.injEq] at h
        rw [← h]; simp [proto.FN_IP]
      · have e : ¬ b1 = true := fun hh => h1 (hb1.mp hh)
        simp only [e, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (isw 8#usize (Array.make 8#usize [100#u8, 97#u8, 116#u8, 101#u8, 116#u8, 105#u8, 109#u8, 101#u8]) (by omega))
        intro b2 hb2
        simp only [u8] at hb2
        rw [wt] at hb2
        by_cases h2 : nm = wDatetime
        · have e : b2 = true := hb2.mpr h2
          simp only [e, ↓reduceIte]
          show (ok (core.result.Result.Ok proto.FN_DATETIME) : Result _) ⦃ _ ⦄
          rw [WP.spec_ok]
          refine ⟨_, rfl, ?_⟩
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at h
          simp only [Option.some.injEq] at h
          rw [← h]; simp [proto.FN_DATETIME]
        · have e : ¬ b2 = true := fun hh => h2 (hb2.mp hh)
          simp only [e, Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (isw 8#usize (Array.make 8#usize [100#u8, 117#u8, 114#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8]) (by omega))
          intro b3 hb3
          simp only [u8] at hb3
          rw [wu] at hb3
          by_cases h3 : nm = wDuration
          · have e : b3 = true := hb3.mpr h3
            simp only [e, ↓reduceIte]
            show (ok (core.result.Result.Ok proto.FN_DURATION) : Result _) ⦃ _ ⦄
            rw [WP.spec_ok]
            refine ⟨_, rfl, ?_⟩
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h
            simp only [Option.some.injEq] at h
            rw [← h]; simp [proto.FN_DURATION]
          · have e : ¬ b3 = true := fun hh => h3 (hb3.mp hh)
            simp only [e, Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_bind (isw 6#usize (Array.make 8#usize [111#u8, 102#u8, 102#u8, 115#u8, 101#u8, 116#u8, 0#u8, 0#u8]) (by omega))
            intro b4 hb4
            simp only [u6] at hb4
            rw [wo] at hb4
            by_cases h4 : nm = wOffset
            · have e : b4 = true := hb4.mpr h4
              simp only [e, ↓reduceIte]
              show (ok (core.result.Result.Ok proto.FN_OFFSET) : Result _) ⦃ _ ⦄
              rw [WP.spec_ok]
              refine ⟨_, rfl, ?_⟩
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at h
              simp only [Option.some.injEq] at h
              rw [← h]; simp [proto.FN_OFFSET]
            · have e : ¬ b4 = true := fun hh => h4 (hb4.mp hh)
              simp only [e, Bool.false_eq_true, ↓reduceIte]
              exfalso
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h
              simp at h

end CedarxProofs.ProtoStrict
