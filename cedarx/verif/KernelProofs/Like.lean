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

import Kernel
import KernelProofs.Readers
import KernelProofs.Mem
import Cedar.Spec.Wildcard

open Cedarx

/-!
# `like` in the Rust VM

`ext.wildcard s o n pat` (`kernel/src/ext.rs`) decides Cedar's `wildcardMatch t p` when the bytes
`s[o..o+n]` are the UTF-8 encoding of `t` and `pat` is `p` (`PatCorr`).

The proof has three layers.

* `M t p` is a structural matcher on `List Char`. `wildcardMatch_eq_M` shows Cedar's memoized
  `wildcardMatchIdx` computes it, through an invariant on the cache.
* `gstep` is the Rust `wild_step` on suffixes of the text and the pattern: `G.ts` is the text
  from `ti`, `G.ps` the pattern from `pi`, and `G.star` the pattern after the last `*` and the
  text from `st`. `R g` is what the remaining run should answer; `gstep_inl` shows a step keeps
  it (under `GInv`), `gstep_inr` that a final step returns it. This is the argument that
  backtracking to the last `*` only is complete.
* `utf8_at_spec` decodes one character of a UTF-8 encoding; `wild_step_spec` shows the Aeneas
  `wild_step` simulates `gstep`; `wildcard_spec` closes the loop.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedar.Spec

namespace KernelProofs.Like

/-! ### A structural matcher -/

/-- `like` on a list of characters, by structural recursion. -/
def M : List Char → Pattern → Bool
  | [], [] => true
  | _ :: _, [] => false
  | [], .star :: p => M [] p
  | [], .justChar _ :: _ => false
  | c :: t, .star :: p => M (c :: t) p || M t (.star :: p)
  | c :: t, .justChar d :: p => c == d && M t p
termination_by t p => (t.length, p.length)

theorem M_star_iff (q : Pattern) : ∀ (w : List Char),
    M w (.star :: q) = true ↔ ∃ k, M (w.drop k) q = true
  | [] => by simp [M]
  | c :: t => by
    rw [M, Bool.or_eq_true, M_star_iff q t]
    constructor
    · rintro (h | ⟨k, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨k + 1, h⟩
    · rintro ⟨k, h⟩
      cases k with
      | zero => exact Or.inl h
      | succ k => exact Or.inr ⟨k, h⟩

/-- A pattern of characters only. -/
def lits (w : List Char) : Pattern := w.map .justChar

theorem M_lits : ∀ (w : List Char) (x : List Char) (Y : Pattern),
    M x (lits w ++ Y) = true → ∃ x', x = w ++ x' ∧ M x' Y = true
  | [], x, Y, h => ⟨x, rfl, h⟩
  | c :: w, [], Y, h => by simp [lits, M] at h
  | c :: w, d :: x, Y, h => by
    simp only [lits, List.map_cons, List.cons_append, M, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨x', rfl, h'⟩ := M_lits w x Y h
    exact ⟨x', rfl, h'⟩

/-- If `* q` matches a suffix of `w`, it matches `w`. -/
theorem M_star_drop {q : Pattern} {w : List Char} {k : Nat}
    (h : M (w.drop k) (.star :: q) = true) : M w (.star :: q) = true := by
  rw [M_star_iff] at h ⊢
  obtain ⟨k', h⟩ := h
  exact ⟨k + k', by rwa [List.drop_drop] at h⟩

/-! ### The greedy algorithm on suffixes -/

/-- The state of `wild_step`: the text from `ti`, the pattern from `pi`, and, after a `*`, the
pattern after the last `*` and the text from `st`. -/
structure G where
  ts : List Char
  ps : Pattern
  star : Option (Pattern × List Char)

/-- Let the last `*` match one more character, or fail. -/
def back : Option (Pattern × List Char) → G ⊕ Bool
  | some (q, _ :: s) => .inl ⟨s, q, some (q, s)⟩
  | _ => .inr false

/-- One step of `wild_step`: continue with a new state, or answer. -/
def gstep : G → G ⊕ Bool
  | ⟨ts, .star :: ps, _⟩ => .inl ⟨ts, ps, some (ps, ts)⟩
  | ⟨d :: ts, .justChar c :: ps, st⟩ => if d = c then .inl ⟨ts, ps, st⟩ else back st
  | ⟨[], .justChar _ :: _, st⟩ => back st
  | ⟨[], [], _⟩ => .inr true
  | ⟨_ :: _, [], st⟩ => back st

/-- What the remaining run answers: the current suffixes match, or the last `*` matches more. -/
def R : G → Bool
  | ⟨ts, ps, none⟩ => M ts ps
  | ⟨ts, ps, some (_, [])⟩ => M ts ps
  | ⟨ts, ps, some (q, _ :: s)⟩ => M ts ps || M s (.star :: q)

/-- Since the last `*`, the pattern has matched characters only. -/
def GInv : G → Prop
  | ⟨_, _, none⟩ => True
  | ⟨ts, ps, some (q, s)⟩ => ∃ w, q = lits w ++ ps ∧ s = w ++ ts

/-- The termination measure: the text from `st` (or `ti` before a `*`) and the remaining work. -/
def meas1 : G → Nat
  | ⟨ts, _, none⟩ => ts.length
  | ⟨_, _, some (_, s)⟩ => s.length

def meas2 (g : G) : Nat := g.ps.length + g.ts.length

theorem R_star_some (q : Pattern) (s : List Char) :
    R ⟨s, q, some (q, s)⟩ = M s (.star :: q) := by
  cases s with
  | nil => simp [R, M]
  | cons c s => simp [R, M]

/-- `R` of a state whose suffixes do not match. -/
theorem R_of_M_false {ts ps st} (h : M ts ps = false) :
    R ⟨ts, ps, st⟩ = (match st with
      | some (q, _ :: s) => M s (.star :: q)
      | _ => false) := by
  rcases st with _ | ⟨q, _ | ⟨c, s⟩⟩ <;> simp [R, h]

theorem back_spec {ts ps st} (h : M ts ps = false) :
    (∀ g', back st = .inl g' → GInv g' ∧ R g' = R ⟨ts, ps, st⟩) ∧
    (∀ b, back st = .inr b → R ⟨ts, ps, st⟩ = b) := by
  rw [R_of_M_false h]
  rcases st with _ | ⟨q, _ | ⟨c, s⟩⟩
  · simp [back]
  · simp [back]
  · refine ⟨?_, ?_⟩
    · intro g' hg; simp only [back, Sum.inl.injEq] at hg; subst hg
      exact ⟨⟨[], by simp [lits], by simp⟩, R_star_some q s⟩
    · intro b hb; simp [back] at hb

/-- A step that continues keeps `GInv` and `R`. -/
theorem gstep_inl {g g' : G} (hi : GInv g) (h : gstep g = .inl g') : GInv g' ∧ R g' = R g := by
  rcases g with ⟨ts, ps, st⟩
  match ps, ts, st, hi, h with
  | .star :: ps, ts, st, hi, h =>
    simp only [gstep, Sum.inl.injEq] at h; subst h
    refine ⟨⟨[], by simp [lits], by simp⟩, ?_⟩
    rw [R_star_some]
    rcases st with _ | ⟨q, _ | ⟨c, s⟩⟩
    · simp [R]
    · simp [R]
    · -- the old `*`: anything it matches, the new `*` matches
      simp only [R]
      obtain ⟨w, rfl, hs⟩ := hi
      cases hM : M s (.star :: (lits w ++ .star :: ps))
      · simp
      · simp only [Bool.or_true]
        rw [M_star_iff] at hM
        obtain ⟨k, hk⟩ := hM
        obtain ⟨x', hx, hx'⟩ := M_lits w _ _ hk
        have h1 : s.drop k = (w ++ ts).drop (k + 1) := by rw [← hs]; rfl
        have h2 := congrArg (List.drop w.length) (hx.symm.trans h1)
        rw [List.drop_left, List.drop_drop, List.drop_append] at h2
        simp only [List.drop_eq_nil_of_le (show w.length ≤ k + 1 + w.length by omega),
          List.nil_append, Nat.add_sub_cancel] at h2
        subst h2
        exact M_star_drop hx'
  | .justChar c :: ps, d :: ts, st, hi, h =>
    simp only [gstep] at h
    by_cases hdc : d = c
    · subst hdc
      simp only [ite_true, Sum.inl.injEq] at h; subst h
      refine ⟨?_, ?_⟩
      · rcases st with _ | ⟨q, s⟩
        · trivial
        · obtain ⟨w, rfl, rfl⟩ := hi
          exact ⟨w ++ [d], by simp [lits], by simp⟩
      · rcases st with _ | ⟨q, _ | ⟨e, s⟩⟩ <;> simp [R, M]
    · simp only [hdc, ite_false] at h
      exact (back_spec (by simp [M, hdc])).1 _ h
  | .justChar c :: ps, [], st, hi, h =>
    simp only [gstep] at h
    exact (back_spec (by simp [M])).1 _ h
  | [], [], st, hi, h => simp [gstep] at h
  | [], d :: ts, st, hi, h =>
    simp only [gstep] at h
    exact (back_spec (by simp [M])).1 _ h

/-- A step that answers returns `R`. -/
theorem gstep_inr {g : G} {b : Bool} (h : gstep g = .inr b) : R g = b := by
  rcases g with ⟨ts, ps, st⟩
  match ps, ts, st, h with
  | .star :: ps, ts, st, h => simp [gstep] at h
  | .justChar c :: ps, d :: ts, st, h =>
    simp only [gstep] at h
    by_cases hdc : d = c
    · simp [hdc] at h
    · simp only [hdc, ite_false] at h
      exact (back_spec (by simp [M, hdc])).2 _ h
  | .justChar c :: ps, [], st, h =>
    simp only [gstep] at h
    exact (back_spec (by simp [M])).2 _ h
  | [], [], st, h =>
    simp only [gstep, Sum.inr.injEq] at h; subst h
    rcases st with _ | ⟨q, _ | ⟨e, s⟩⟩ <;> simp [R, M]
  | [], d :: ts, st, h =>
    simp only [gstep] at h
    exact (back_spec (by simp [M])).2 _ h

/-- A step that continues decreases `(meas1, meas2)` lexicographically. -/
theorem gstep_meas {g g' : G} (hi : GInv g) (h : gstep g = .inl g') :
    meas1 g' < meas1 g ∨ (meas1 g' = meas1 g ∧ meas2 g' < meas2 g) := by
  rcases g with ⟨ts, ps, st⟩
  have hback : ∀ {st : Option (Pattern × List Char)} {g'}, back st = .inl g' →
      meas1 g' < meas1 ⟨ts, ps, st⟩ := by
    intro st g' h
    rcases st with _ | ⟨q, _ | ⟨e, s⟩⟩ <;> simp [back] at h
    subst h; simp [meas1]
  match ps, ts, st, hi, h with
  | .star :: ps, ts, st, hi, h =>
    simp only [gstep, Sum.inl.injEq] at h; subst h
    rcases st with _ | ⟨q, s⟩
    · right; simp [meas1, meas2]
    · obtain ⟨w, rfl, rfl⟩ := hi
      by_cases hw : w = []
      · subst hw; right; simp [meas1, meas2]
      · left; simp [meas1]; exact List.length_pos_iff.mpr hw
  | .justChar c :: ps, d :: ts, st, hi, h =>
    simp only [gstep] at h
    by_cases hdc : d = c
    · simp only [hdc, ite_true, Sum.inl.injEq] at h; subst h
      rcases st with _ | ⟨q, s⟩
      · left; simp [meas1]
      · right; simp [meas1, meas2]; omega
    · simp only [hdc, ite_false] at h
      left; exact hback h
  | .justChar c :: ps, [], st, hi, h => simp only [gstep] at h; left; exact hback h
  | [], [], st, hi, h => simp [gstep] at h
  | [], d :: ts, st, hi, h => simp only [gstep] at h; left; exact hback h

/-! ### Cedar's `wildcardMatch` computes `M`

`wildcardMatchIdx`, `wildcard` and `charMatch` are private to `Cedar.Spec.Wildcard`; these
elaborators name them. -/

private def wmiN : Lean.Name := (Lean.Name.mkNum `_private.Cedar.Spec.Wildcard 0) ++ `Cedar.Spec.wildcardMatchIdx
open Lean Elab Meta in
elab "wmi%" : term => return mkConst wmiN
open Lean Elab Meta in
elab "wmi_eq%" : term => do
  let some n ← getUnfoldEqnFor? wmiN | throwError "no eqn"
  return mkConst n
open Lean Elab Meta in
elab "wc%" : term => return mkConst ((Lean.Name.mkNum `_private.Cedar.Spec.Wildcard 0) ++ `Cedar.Spec.wildcard)
open Lean Elab Meta in
elab "cm%" : term => return mkConst ((Lean.Name.mkNum `_private.Cedar.Spec.Wildcard 0) ++ `Cedar.Spec.charMatch)

/-- Every cached result is `M` on the suffixes. -/
def CInv (t : List Char) (p : Pattern) (c : Std.HashMap (Nat × Nat) Bool) : Prop :=
  ∀ i j b, c.get? (i, j) = some b → b = M (t.drop i) (p.drop j)

theorem CInv.insert {t p c} (hc : CInv t p c) (i j : Nat) :
    CInv t p (c.insert (i, j) (M (t.drop i) (p.drop j))) := by
  intro i' j' b h
  rw [Std.HashMap.get?_insert] at h
  split at h
  · rename_i he; simp only [beq_iff_eq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he; simp at h; exact h.symm
  · exact hc _ _ _ h

theorem run_bind_id {σ α β : Type} (x : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem wmi_spec (t : List Char) (p : Pattern) : ∀ (n i j : Nat) h1 h2 c,
    (t.length - i) + (p.length - j) = n → CInv t p c →
    ∃ c', (((wmi%) t p i j h1 h2 : StateM _ Bool).run c) = (M (t.drop i) (p.drop j), c') ∧
      CInv t p c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j h1 h2 c hn hc
  rw [wmi_eq%]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hg : c.get? (i, j) with
  | some b => exact ⟨c, by simp [hc _ _ _ hg]; rfl, hc⟩
  | none =>
  simp only
  have run_mg : ∀ (r : Bool) (c' : Std.HashMap (Nat × Nat) Bool),
      (modifyGet (fun cache => (r, cache.insert (i, j) r)) : StateM _ Bool).run c' = (r, c'.insert (i, j) r) := fun _ _ => rfl
  by_cases hj : j = p.length
  · subst hj
    simp only [_root_.dite_true]
    have hv : decide (i = t.length) = M (t.drop i) (p.drop p.length) := by
      simp only [List.drop_length]
      cases h : t.drop i with
      | nil => simp at h; simp [M]; omega
      | cons _ _ => simp [M]; intro he; subst he; simp at h
    rw [hv, run_mg]; exact ⟨_, rfl, hc.insert _ _⟩
  · simp only [hj, _root_.dite_false]
    have hpj : p.drop j = p[j] :: p.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    by_cases hi : i = t.length
    · rw [dite_eq_left hi, StateT.run_bind]
      obtain ⟨c1, e1, hc1⟩ := ih _ (by omega) i (j + 1) h1 (by omega) c rfl hc
      rw [e1]
      dsimp only [Bind.bind, Id.run]
      suffices hv : ((wc%) (p.get ⟨j, by omega⟩) && M (t.drop i) (p.drop (j + 1))) =
          M (t.drop i) (p.drop j) by
        rw [hv, run_mg]; exact ⟨_, rfl, hc1.insert _ _⟩
      have hti : t.drop i = [] := by simp; omega
      rw [hti, hpj, List.get_eq_getElem]
      cases p[j] <;> (rw [M]; rfl)
    · rw [dite_eq_right hi]
      have hti : t.drop i = t[i] :: t.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
      cases hpe : p[j] with
      | star =>
        have hw : (wc%) (p.get ⟨j, by omega⟩) = true := by rw [List.get_eq_getElem, hpe]; rfl
        rw [ite_eq_left hw, run_bind_id]
        obtain ⟨c1, e1, hc1⟩ := ih _ (by omega) i (j + 1) h1 (by omega) c rfl hc
        rw [e1]; dsimp only; rw [run_bind_id]
        obtain ⟨c2, e2, hc2⟩ := ih _ (by omega) (i + 1) j (by omega) h2 c1 rfl hc1
        rw [e2]
        suffices hv : (M (t.drop i) (p.drop (j + 1)) || M (t.drop (i + 1)) (p.drop j)) =
            M (t.drop i) (p.drop j) by
          rw [hv, run_mg]; exact ⟨_, rfl, hc2.insert _ _⟩
        rw [hpj, hpe, hti, M]
      | justChar d =>
        have hw : (wc%) (p.get ⟨j, by omega⟩) = false := by rw [List.get_eq_getElem, hpe]; rfl
        rw [ite_eq_right (by rw [hw]; decide), run_bind_id]
        obtain ⟨c1, e1, hc1⟩ := ih _ (by omega) (i + 1) (j + 1) (by omega) (by omega) c rfl hc
        rw [e1]
        suffices hv : ((cm%) (t.get ⟨i, by omega⟩) (p.get ⟨j, by omega⟩) &&
            M (t.drop (i + 1)) (p.drop (j + 1))) = M (t.drop i) (p.drop j) by
          rw [hv, run_mg]; exact ⟨_, rfl, hc1.insert _ _⟩
        rw [hpj, hpe, hti, M, List.get_eq_getElem, List.get_eq_getElem, hpe]
        rfl

theorem wildcardMatch_eq_M (t : String) (p : Pattern) : wildcardMatch t p = M t.toList p := by
  obtain ⟨c', e, _⟩ := wmi_spec t.toList p _ 0 0 (by simp) (by simp) {} rfl
    (fun i j b h => by simp at h)
  simp only [wildcardMatch, StateT.run'_eq, e]
  rfl

/-! ### UTF-8 decoding -/

/-- The UTF-8 encoding of a list of characters. -/
def enc (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

theorem utf8_eq_enc (t : String) : utf8 t = enc t.toList := by
  simp [utf8, enc, ← String.utf8Encode_toList, List.utf8Encode]

theorem enc_cons (c : Char) (cs : List Char) : enc (c :: cs) = String.utf8EncodeChar c ++ enc cs := by
  simp [enc]

theorem length_enc_cons (c : Char) (cs : List Char) :
    (enc (c :: cs)).length = c.utf8Size + (enc cs).length := by
  simp [enc_cons]

/-- The bytes of the encoding of `c :: cs` from `i`. -/
theorem byte_at {s : alloc.vec.Vec Std.U8} {i n : Nat} {c : Char} {cs : List Char}
    (hb : ((s.val.drop i).take n).map toU8 = enc (c :: cs)) (k : Nat) (hk : k < c.utf8Size) :
    ∃ h : i + k < s.length, s.val[i + k].bv = ((String.utf8EncodeChar c)[k]'(by simpa using hk)).toBitVec := by
  have hl := congrArg List.length hb
  simp only [List.length_map, List.length_take, List.length_drop, length_enc_cons] at hl
  have hlt : i + k < s.length := by simp only [alloc.vec.Vec.length]; omega
  refine ⟨hlt, ?_⟩
  have h2 := congrArg (fun l => l[k]?) hb
  simp only [enc_cons] at h2
  rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, List.getElem?_eq_getElem (by simpa using hlt), List.getElem?_eq_getElem (by simpa using hk)] at h2
  simp only [Option.map_some, Option.some.injEq] at h2
  rw [← h2]; rfl

theorem enc_len_le {s : alloc.vec.Vec Std.U8} {i n : Nat} {c : Char} {cs : List Char}
    (hb : ((s.val.drop i).take n).map toU8 = enc (c :: cs)) : c.utf8Size ≤ n := by
  have hl := congrArg List.length hb
  simp only [List.length_map, List.length_take, List.length_drop, length_enc_cons] at hl
  omega

/-- `a ||| b = a + b` when the bits of `a` and `b` are disjoint. -/
theorem or_eq_add {a b : Nat} (k : Nat) (ha : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ||| b = a + b := by
  obtain ⟨m, rfl⟩ : ∃ m, b = 2 ^ k * m := ⟨b / 2 ^ k, by have := Nat.div_add_mod b (2^k); omega⟩
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha m, Nat.add_comm]

/-! The arithmetic of `utf8_at`: on the bytes of `utf8EncodeChar c` for each length, the
first byte is in the range `utf8_at` tests and the masked, shifted bytes reassemble `c.val`. -/

theorem dec2 (v : UInt32) (h1 : ¬ v ≤ 0x7f) (h2 : v ≤ 0x7ff) :
    let b0 := (v >>> 6).toUInt8 &&& 0x1f ||| 0xc0
    let b1 := v.toUInt8 &&& 0x3f ||| 0x80
    ((b0.toBitVec.zeroExtend 32 &&& 31#32) <<< 6 ||| (b1.toBitVec.zeroExtend 32 &&& 63#32)) = v.toBitVec ∧
      0xC0 ≤ b0.toNat ∧ b0.toNat < 0xE0 := by
  intro b0 b1
  have hv1 : 0x7f < v.toNat := by simpa [UInt32.le_iff_toNat_le] using h1
  have hv2 : v.toNat ≤ 0x7ff := by simpa [UInt32.le_iff_toNat_le] using h2
  have e0 : b0.toNat = v.toNat / 64 % 32 + 192 := by
    simp only [b0, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    rw [show (0x1f : UInt8).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 6 (by omega) (by decide)]
    simp [Nat.shiftRight_eq_div_pow]
  have e1 : b1.toNat = v.toNat % 64 + 128 := by
    simp only [b1, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8]
    rw [show (0x3f : UInt8).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 7 (by omega) (by decide)]
    simp
  refine ⟨?_, by omega, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, e0, e1, UInt32.toNat_toBitVec]
  rw [show (31#32).toNat = 2^5 - 1 from rfl, show (63#32).toNat = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  rw [Nat.or_comm, or_eq_add 6 (by omega) (by simp)]
  omega

theorem dec1 (v : UInt32) (h1 : v ≤ 0x7f) :
    let b0 := v.toUInt8
    b0.toBitVec.zeroExtend 32 = v.toBitVec ∧ b0.toNat < 0x80 := by
  intro b0
  have hv : v.toNat ≤ 0x7f := by simpa [UInt32.le_iff_toNat_le] using h1
  have e0 : b0.toNat = v.toNat := by simp only [b0, UInt32.toNat_toUInt8]; omega
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, e0, UInt32.toNat_toBitVec]
  omega

theorem dec3 (v : UInt32) (h1 : ¬ v ≤ 0x7ff) (h2 : v ≤ 0xffff) :
    let b0 := (v >>> 12).toUInt8 &&& 0x0f ||| 0xe0
    let b1 := (v >>> 6).toUInt8 &&& 0x3f ||| 0x80
    let b2 := v.toUInt8 &&& 0x3f ||| 0x80
    ((b0.toBitVec.zeroExtend 32 &&& 15#32) <<< 12 ||| (b1.toBitVec.zeroExtend 32 &&& 63#32) <<< 6 |||
      (b2.toBitVec.zeroExtend 32 &&& 63#32)) = v.toBitVec ∧
      0xE0 ≤ b0.toNat ∧ b0.toNat < 0xF0 := by
  intro b0 b1 b2
  have hv1 : 0x7ff < v.toNat := by simpa [UInt32.le_iff_toNat_le] using h1
  have hv2 : v.toNat ≤ 0xffff := by simpa [UInt32.le_iff_toNat_le] using h2
  have e0 : b0.toNat = v.toNat / 4096 % 16 + 224 := by
    simp only [b0, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    rw [show (0x0f : UInt8).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 5 (by omega) (by decide)]
    simp [Nat.shiftRight_eq_div_pow]
  have e1 : b1.toNat = v.toNat / 64 % 64 + 128 := by
    simp only [b1, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    rw [show (0x3f : UInt8).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 7 (by omega) (by decide)]
    simp [Nat.shiftRight_eq_div_pow]
  have e2 : b2.toNat = v.toNat % 64 + 128 := by
    simp only [b2, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8]
    rw [show (0x3f : UInt8).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 7 (by omega) (by decide)]
    simp
  refine ⟨?_, by omega, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, e0, e1, e2, UInt32.toNat_toBitVec]
  rw [show (15#32).toNat = 2^4 - 1 from rfl, show (63#32).toNat = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [Nat.reducePow]
  generalize v.toNat = n at *
  rw [show (n / 4096 % 16 + 224) % 4294967296 % 16 * 4096 % 4294967296 = n / 4096 % 16 * 4096 by omega,
    show (n / 64 % 64 + 128) % 4294967296 % 64 * 64 % 4294967296 = n / 64 % 64 * 64 by omega,
    show (n % 64 + 128) % 4294967296 % 64 = n % 64 by omega]
  have k1 : n / 64 % 64 * 64 ||| n / 4096 % 16 * 4096 = n / 64 % 64 * 64 + n / 4096 % 16 * 4096 :=
    or_eq_add 12 (by omega) (by omega)
  have k2 : n % 64 ||| (n / 64 % 64 * 64 + n / 4096 % 16 * 4096) =
      n % 64 + (n / 64 % 64 * 64 + n / 4096 % 16 * 4096) := or_eq_add 6 (by omega) (by omega)
  rw [Nat.or_comm (n / 4096 % 16 * 4096), k1, Nat.or_comm _ (n % 64), k2]
  omega

theorem dec4 (v : UInt32) (h1 : ¬ v ≤ 0xffff) (h2 : v.toNat ≤ 0x10ffff) :
    let b0 := (v >>> 18).toUInt8 &&& 0x07 ||| 0xf0
    let b1 := (v >>> 12).toUInt8 &&& 0x3f ||| 0x80
    let b2 := (v >>> 6).toUInt8 &&& 0x3f ||| 0x80
    let b3 := v.toUInt8 &&& 0x3f ||| 0x80
    ((b0.toBitVec.zeroExtend 32 &&& 7#32) <<< 18 ||| (b1.toBitVec.zeroExtend 32 &&& 63#32) <<< 12 |||
      (b2.toBitVec.zeroExtend 32 &&& 63#32) <<< 6 ||| (b3.toBitVec.zeroExtend 32 &&& 63#32)) =
      v.toBitVec ∧ 0xF0 ≤ b0.toNat := by
  intro b0 b1 b2 b3
  have hv1 : 0xffff < v.toNat := by simpa [UInt32.le_iff_toNat_le] using h1
  have e0 : b0.toNat = v.toNat / 262144 % 8 + 240 := by
    simp only [b0, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    rw [show (0x07 : UInt8).toNat = 2^3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 4 (by omega) (by decide)]
    simp [Nat.shiftRight_eq_div_pow]
  have e1 : b1.toNat = v.toNat / 4096 % 64 + 128 := by
    simp only [b1, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    rw [show (0x3f : UInt8).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 7 (by omega) (by decide)]
    simp [Nat.shiftRight_eq_div_pow]
  have e2 : b2.toNat = v.toNat / 64 % 64 + 128 := by
    simp only [b2, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    rw [show (0x3f : UInt8).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 7 (by omega) (by decide)]
    simp [Nat.shiftRight_eq_div_pow]
  have e3 : b3.toNat = v.toNat % 64 + 128 := by
    simp only [b3, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8]
    rw [show (0x3f : UInt8).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      or_eq_add 7 (by omega) (by decide)]
    simp
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, e0, e1, e2, e3, UInt32.toNat_toBitVec]
  rw [show (7#32).toNat = 2^3 - 1 from rfl, show (63#32).toNat = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [Nat.reducePow]
  generalize v.toNat = n at *
  rw [show (n / 262144 % 8 + 240) % 4294967296 % 8 * 262144 % 4294967296 = n / 262144 % 8 * 262144 by omega,
    show (n / 4096 % 64 + 128) % 4294967296 % 64 * 4096 % 4294967296 = n / 4096 % 64 * 4096 by omega,
    show (n / 64 % 64 + 128) % 4294967296 % 64 * 64 % 4294967296 = n / 64 % 64 * 64 by omega,
    show (n % 64 + 128) % 4294967296 % 64 = n % 64 by omega]
  have k1 : n / 4096 % 64 * 4096 ||| n / 262144 % 8 * 262144 =
      n / 4096 % 64 * 4096 + n / 262144 % 8 * 262144 := or_eq_add 18 (by omega) (by omega)
  have k2 : n / 64 % 64 * 64 ||| (n / 4096 % 64 * 4096 + n / 262144 % 8 * 262144) =
      n / 64 % 64 * 64 + (n / 4096 % 64 * 4096 + n / 262144 % 8 * 262144) :=
    or_eq_add 12 (by omega) (by omega)
  have k3 : n % 64 ||| (n / 64 % 64 * 64 + (n / 4096 % 64 * 4096 + n / 262144 % 8 * 262144)) =
      n % 64 + (n / 64 % 64 * 64 + (n / 4096 % 64 * 4096 + n / 262144 % 8 * 262144)) :=
    or_eq_add 6 (by omega) (by omega)
  rw [Nat.or_comm (n / 262144 % 8 * 262144), k1, Nat.or_comm _ (n / 64 % 64 * 64), k2,
    Nat.or_comm _ (n % 64), k3]
  omega

/-- The bounds on a character's value for each UTF-8 length. -/
theorem utf8Size_cases (c : Char) :
    (c.utf8Size = 1 ∧ c.val ≤ 0x7f) ∨ (c.utf8Size = 2 ∧ ¬ c.val ≤ 0x7f ∧ c.val ≤ 0x7ff) ∨
    (c.utf8Size = 3 ∧ ¬ c.val ≤ 0x7ff ∧ c.val ≤ 0xffff) ∨ (c.utf8Size = 4 ∧ ¬ c.val ≤ 0xffff) := by
  have e : c.utf8Size = if c.val ≤ 0x7f then 1 else if c.val ≤ 0x7ff then 2
      else if c.val ≤ 0xffff then 3 else 4 := rfl
  rw [e]; clear e
  by_cases h1 : c.val ≤ 0x7f <;> by_cases h2 : c.val ≤ 0x7ff <;> by_cases h3 : c.val ≤ 0xffff <;>
    simp only [h1, h2, h3, ite_true, ite_false] <;> simp_all

theorem char_toNat_le (c : Char) : c.val.toNat ≤ 0x10ffff := by
  have := c.valid
  simp [UInt32.isValidChar, Nat.isValidChar] at this
  have e : c.toNat = c.val.toNat := rfl
  omega

set_option maxHeartbeats 1000000 in
/-- `utf8_at` decodes the first character of a UTF-8 encoding. -/
theorem utf8_at_spec (s : alloc.vec.Vec Std.U8) (i e : Std.Usize) (c : Char) (cs : List Char)
    (he : e.val ≤ s.length)
    (hb : ((s.val.drop i.val).take (e.val - i.val)).map toU8 = enc (c :: cs)) :
    ext.utf8_at s i e ⦃ r => r.1.val = c.val.toNat ∧ r.2.val = c.utf8Size ⦄ := by
  have hn := enc_len_le hb
  rcases utf8Size_cases c with ⟨h, hv⟩ | ⟨h, hv1, hv2⟩ | ⟨h, hv1, hv2⟩ | ⟨h, hv1⟩
  · obtain ⟨_, h0⟩ := byte_at hb 0 (by omega)
    simp only [String.utf8EncodeChar_eq_singleton h, List.getElem_cons_zero, Nat.add_zero] at h0
    obtain ⟨d1, d2⟩ := dec1 c.val hv
    unfold ext.utf8_at
    step*
  · obtain ⟨_, h0⟩ := byte_at hb 0 (by omega)
    obtain ⟨_, h1⟩ := byte_at hb 1 (by omega)
    simp only [String.utf8EncodeChar_eq_cons_cons h, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_zero] at h0 h1
    obtain ⟨d1, d2, d3⟩ := dec2 c.val hv1 hv2
    unfold ext.utf8_at
    step*
  · obtain ⟨_, h0⟩ := byte_at hb 0 (by omega)
    obtain ⟨_, h1⟩ := byte_at hb 1 (by omega)
    obtain ⟨_, h2⟩ := byte_at hb 2 (by omega)
    simp only [String.utf8EncodeChar_eq_cons_cons_cons h, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2
    obtain ⟨d1, d2, d3⟩ := dec3 c.val hv1 hv2
    unfold ext.utf8_at
    step*
  · obtain ⟨_, h0⟩ := byte_at hb 0 (by omega)
    obtain ⟨_, h1⟩ := byte_at hb 1 (by omega)
    obtain ⟨_, h2⟩ := byte_at hb 2 (by omega)
    obtain ⟨_, h3⟩ := byte_at hb 3 (by omega)
    simp only [String.utf8EncodeChar_eq_cons_cons_cons_cons h, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2 h3
    obtain ⟨d1, d2⟩ := dec4 c.val hv1 (char_toNat_le c)
    unfold ext.utf8_at
    step*
    refine ⟨?_, by simp [h]⟩
    have hb20 : i20.bv = c.val.toBitVec := by
      simp only [i20_post1, i15_post1, i9_post1, i19_post1, i14_post1, i8_post1, i3_post1,
        i13_post1, i7_post1, i2_post1, i18_post, i12_post, i6_post, b0_post, i17_post, i11_post,
        i5_post, i1_post, UScalar.cast_bv_eq]
      simp only [i16_post, i10_post, i4_post, h0, h1, h2, h3]
      rw [← d1]
      rfl
    exact congrArg BitVec.toNat hb20

/-! ### `wild_step` simulates `gstep` -/

/-- The Rust pattern element of a Cedar one. -/
def ofPE : PatElem → prog.PatElem
  | .star => .Star
  | .justChar c => .Char ⟨c.val.toBitVec⟩

/-- `pat` is the Cedar pattern `p`. -/
def PatCorr (pat : alloc.vec.Vec prog.PatElem) (p : Pattern) : Prop := pat.val = p.map ofPE

/-- The bytes `s[i..e]` are the encoding of `cs`. -/
def BR (s : alloc.vec.Vec Std.U8) (i e : Nat) (cs : List Char) : Prop :=
  i ≤ e ∧ ((s.val.drop i).take (e - i)).map toU8 = enc cs

theorem enc_eq_nil {cs : List Char} : enc cs = [] ↔ cs = [] := by
  cases cs with
  | nil => simp [enc]
  | cons c cs => simp [enc]

theorem BR.nil_iff {s : alloc.vec.Vec Std.U8} {i e : Nat} {cs : List Char} (he : e ≤ s.length)
    (h : BR s i e cs) : cs = [] ↔ i = e := by
  obtain ⟨hie, hb⟩ := h
  rw [← enc_eq_nil, ← hb]
  simp only [List.map_eq_nil_iff, List.take_eq_nil_iff, List.drop_eq_nil_iff]
  simp only [alloc.vec.Vec.length] at he
  omega

theorem BR.tail {s : alloc.vec.Vec Std.U8} {i e : Nat} {c : Char} {cs : List Char}
    (h : BR s i e (c :: cs)) : BR s (i + c.utf8Size) e cs := by
  obtain ⟨hie, hb⟩ := h
  have hn := enc_len_le hb
  refine ⟨by omega, ?_⟩
  have := congrArg (List.drop c.utf8Size) hb
  rw [enc_cons, List.drop_left' (by simp), ← List.map_drop, List.drop_take, List.drop_drop] at this
  have e1 : e - (i + c.utf8Size) = e - i - c.utf8Size := by omega
  rw [e1]; exact this

/-- The Rust state `w` is the abstract state `g`. -/
structure WR (s : alloc.vec.Vec Std.U8) (e : Std.Usize) (p : Pattern) (g : G) (w : ext.Wild) :
    Prop where
  res : w.res = 2#u8
  he : e.val ≤ s.length
  ti : BR s w.ti.val e.val g.ts
  pi : w.pi.val ≤ p.length
  ps : g.ps = p.drop w.pi.val
  star : match g.star with
    | none => w.has_star = false
    | some (q, sts) => w.has_star = true ∧ w.sp.val < p.length ∧ q = p.drop (w.sp.val + 1) ∧
        BR s w.st.val e.val sts

/-- What a step of the Rust code produces from a state related to `g`. -/
def SimPost (s : alloc.vec.Vec Std.U8) (e : Std.Usize) (p : Pattern) (r : G ⊕ Bool)
    (w' : ext.Wild) : Prop :=
  match r with
  | .inl g' => WR s e p g' w'
  | .inr b => w'.res = (if b then 1#u8 else 0#u8)

theorem pat_len {pat : alloc.vec.Vec prog.PatElem} {p : Pattern} (hcp : PatCorr pat p) :
    pat.length = p.length := by
  simp [alloc.vec.Vec.length, PatCorr] at *; simp [hcp]

/-- The backtracking code of `wild_step`. -/
theorem back_rust {s : alloc.vec.Vec Std.U8} {e : Std.Usize} {pat : alloc.vec.Vec prog.PatElem}
    {p : Pattern} {g : G} {w : ext.Wild} (hcp : PatCorr pat p) (hw : WR s e p g w)
    (k : Std.U32 × Std.Usize → Std.Result ext.Wild)
    (hk : ∀ d l, k (d, l) = (do
        let i1 ← w.st + l
        let i2 ← w.sp + 1#usize
        ok { w with ti := i1, pi := i2, st := i1 })) :
    (if w.has_star then
      if w.st < e then ext.utf8_at s w.st e >>= k
      else ok { w with res := 0#u8 }
    else ok { w with res := 0#u8 }) ⦃ w' => SimPost s e p (back g.star) w' ⦄ := by
  have hpl := pat_len hcp
  rcases g with ⟨ts, ps, _ | ⟨q, _ | ⟨d, sts⟩⟩⟩ <;> have hst := hw.star <;> dsimp only at hst
  · simp [hst, back, SimPost]
  · obtain ⟨h1, -, -, h4⟩ := hst
    have : w.st.val = e.val := (h4.nil_iff hw.he).mp rfl
    have : ¬ w.st < e := by scalar_tac
    simp [h1, this, back, SimPost]
  · obtain ⟨h1, h2, h3, h4⟩ := hst
    have hlt : w.st.val < e.val := by
      have := (h4.nil_iff hw.he); have := h4.1; simp at *; omega
    have : w.st < e := by scalar_tac
    simp only [h1, this, ite_true]
    step with utf8_at_spec s w.st e d sts hw.he h4.2
    rw [hk]
    have hmax : p.length ≤ Std.Usize.max := by rw [← hpl]; scalar_tac
    have ht := h4.tail
    have ht1 := ht.1
    step*
    simp only [back, SimPost]
    have e1 : i1.val = w.st.val + d.utf8Size := by omega
    refine ⟨hw.res, hw.he, by dsimp only; rw [e1]; exact ht, by dsimp only; omega,
      by dsimp only; rw [h3, i2_post], ?_⟩
    exact ⟨h1, h2, h3, by dsimp only; rw [e1]; exact ht⟩

theorem drop_eq_cons {p : Pattern} {i : Nat} {pe : PatElem} {ps : Pattern} (h : pe :: ps = p.drop i) :
    ∃ hi : i < p.length, p[i] = pe ∧ ps = p.drop (i + 1) := by
  have hi : i < p.length := by
    have := congrArg List.length h; simp at this; omega
  refine ⟨hi, ?_⟩
  rw [List.drop_eq_getElem_cons hi] at h
  simp only [List.cons.injEq] at h
  exact ⟨h.1.symm, h.2⟩

/-- `wild_step` simulates `gstep`. -/
theorem wild_step_spec {s : alloc.vec.Vec Std.U8} {e : Std.Usize} {pat : alloc.vec.Vec prog.PatElem}
    {p : Pattern} {g : G} {w : ext.Wild} (hcp : PatCorr pat p) (hw : WR s e p g w) :
    ext.wild_step s e pat w ⦃ w' => SimPost s e p (gstep g) w' ⦄ := by
  have hpl := pat_len hcp
  have hmax : p.length ≤ Std.Usize.max := by rw [← hpl]; scalar_tac
  have hti := hw.ti
  have hps := hw.ps
  have hpi := hw.pi
  rcases g with ⟨ts, ps, st⟩
  dsimp only at hti hps
  unfold ext.wild_step
  cases ps with
  | nil =>
    have : ¬ w.pi < alloc.vec.Vec.len pat := by
      have := congrArg List.length hps; simp at this; scalar_tac
    simp only [this, ite_false]
    cases ts with
    | nil =>
      have : w.ti = e := by have := (hti.nil_iff hw.he).mp rfl; scalar_tac
      simp [this, gstep, SimPost]
    | cons d ts =>
      have : ¬ w.ti = e := by
        have := (hti.nil_iff hw.he); intro h; subst h; simp at this
      simp only [this, ite_false]
      have hg : gstep ⟨d :: ts, [], st⟩ = back st := rfl
      rw [hg]
      exact back_rust hcp hw _ (fun _ _ => rfl)
  | cons a ps =>
    obtain ⟨hlt, hpe, hps'⟩ := drop_eq_cons hps
    have : w.pi < alloc.vec.Vec.len pat := by scalar_tac
    simp only [this, ite_true]
    have hidx : pat.val[w.pi.val]'(by scalar_tac) = ofPE a := by
      simp only [PatCorr] at hcp; simp [hcp, hpe]
    step
    rw [pe_post, hidx]
    cases a with
    | star =>
      simp only [ofPE]
      step*
      simp only [gstep, SimPost]
      exact ⟨hw.res, hw.he, hti, by dsimp only; omega, by dsimp only; rw [hps', i1_post],
        rfl, hlt, by dsimp only; rw [hps'], hti⟩
    | justChar c =>
      simp only [ofPE]
      cases ts with
      | nil =>
        have : ¬ w.ti < e := by have := (hti.nil_iff hw.he).mp rfl; scalar_tac
        rw [ite_eq_right this]
        have hg : gstep ⟨[], .justChar c :: ps, st⟩ = back st := rfl
        rw [hg]
        exact back_rust hcp hw _ (fun _ _ => rfl)
      | cons d0 ts =>
        have : w.ti < e := by
          have := (hti.nil_iff hw.he); have := hti.1; simp at *; scalar_tac
        rw [ite_eq_left this]
        step with utf8_at_spec s w.ti e d0 ts hw.he hti.2
        have hdc : (d = (⟨c.val.toBitVec⟩ : Std.U32)) ↔ d0 = c := by
          rw [UScalar.eq_equiv]
          have h1 : d.bv.toNat = d0.val.toNat := d_post
          simp only [UScalar.val]
          rw [Char.ext_iff, ← UInt32.toNat_inj, h1]
          rfl
        have hg := hti.tail
        have hg1 := hg.1
        by_cases hd : d0 = c
        · rw [ite_eq_left (hdc.mpr hd)]
          step*
          subst hd
          simp only [gstep, ite_true, SimPost]
          have e1 : i1.val = w.ti.val + d0.utf8Size := by omega
          refine ⟨hw.res, hw.he, by dsimp only; rw [e1]; exact hg, by dsimp only; omega,
            by dsimp only; rw [hps', i2_post], ?_⟩
          exact hw.star
        · rw [ite_eq_right (fun h => hd (hdc.mp h))]
          have hg : gstep ⟨d0 :: ts, .justChar c :: ps, st⟩ = back st := by simp [gstep, hd]
          rw [hg]
          exact back_rust hcp hw _ (fun _ _ => rfl)

/-! ### The loop and `wildcard` -/

/-- The loop of `wildcard` answers `R` of the state it starts from. -/
theorem wildcard_loop_spec {s : alloc.vec.Vec Std.U8} {e : Std.Usize}
    {pat : alloc.vec.Vec prog.PatElem} {p : Pattern} (hcp : PatCorr pat p) :
    ∀ (n1 n2 : Nat) (g : G) (w : ext.Wild), meas1 g = n1 → meas2 g = n2 → GInv g →
      WR s e p g w → ext.wildcard_loop s pat e w ⦃ r => (r = 1#u8 ↔ R g = true) ⦄ := by
  intro n1
  induction n1 using Nat.strong_induction_on with
  | _ n1 ih1 =>
  intro n2
  induction n2 using Nat.strong_induction_on with
  | _ n2 ih2 =>
  intro g w h1 h2 hi hw
  rw [ext.wildcard_loop]
  simp only [hw.res, ite_true]
  step with wild_step_spec hcp hw
  cases hgs : gstep g with
  | inl g' =>
    rw [hgs] at w1_post
    obtain ⟨hi', hR⟩ := gstep_inl hi hgs
    rw [← hR]
    rcases gstep_meas hi hgs with hlt | ⟨heq, hlt⟩
    · exact ih1 _ (h1 ▸ hlt) _ g' w1 rfl rfl hi' w1_post
    · exact ih2 _ (h2 ▸ hlt) g' w1 (heq.trans h1) rfl hi' w1_post
  | inr b =>
    rw [hgs] at w1_post
    simp only [SimPost] at w1_post
    rw [gstep_inr hgs, ext.wildcard_loop]
    cases b <;> simp [w1_post]

/-- `wildcard` on the UTF-8 encoding of `t` is Cedar's `wildcardMatch t p`. -/
theorem wildcard_spec (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (pat : alloc.vec.Vec prog.PatElem) (t : String) (p : Pattern) (hcp : PatCorr pat p)
    (hr : o.val + n.val ≤ s.length) (hb : bytesAt (toBytes s) o.val n.val = utf8 t) :
    ext.wildcard s o n pat ⦃ b => b = wildcardMatch t p ⦄ := by
  unfold ext.wildcard
  have h1 : ¬ n > alloc.vec.Vec.len s := by scalar_tac
  simp only [h1, ite_false]
  step*
  have hw : WR s «end» p ⟨t.toList, p, none⟩
      { ti := o, pi := 0#usize, has_star := false, sp := 0#usize, st := o, res := 2#u8 } := by
    refine ⟨rfl, by scalar_tac, ⟨by scalar_tac, ?_⟩, by simp, by simp, rfl⟩
    dsimp only
    rw [← utf8_eq_enc, ← hb, bytesAt_toBytes]
    congr 3; scalar_tac
  step with wildcard_loop_spec hcp _ _ ⟨t.toList, p, none⟩ _ rfl rfl trivial hw
  rw [wildcardMatch_eq_M]
  simp only [R] at i3_post
  cases h : M t.toList p <;> simp_all

/-- The same, stated through Cedar's evaluator: `wildcard` returns the boolean of
`apply₁ (.like p)` on the string `t`. -/
theorem wildcard_apply₁ (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (pat : alloc.vec.Vec prog.PatElem) (t : String) (p : Pattern) (hcp : PatCorr pat p)
    (hr : o.val + n.val ≤ s.length) (hb : bytesAt (toBytes s) o.val n.val = utf8 t) :
    ext.wildcard s o n pat ⦃ b => apply₁ (.like p) (.prim (.string t)) = .ok (.prim (.bool b)) ⦄ := by
  apply WP.spec_mono (wildcard_spec s o n pat t p hcp hr hb)
  intro b hb'
  rw [hb']
  rfl

end KernelProofs.Like
