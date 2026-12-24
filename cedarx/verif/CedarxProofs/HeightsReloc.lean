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

import CedarxProofs.HeightsBlk
import CedarcSpec.OptPassesBytecode

/-!
# Heights after deleting no-op jumps

`Steps.dropNopJumps` deletes each `jmp (p + 1)` at `p` and remaps every target to the number of
kept positions below it (`Reloc`, `OptPassesBytecode.lean`). A height assignment of the code
before the deletion gives one after it: the new position `posMap del p` of a kept `p` has the
height of `p`, and the position of a deleted `jmp (p + 1)` has that of the next kept position,
which a deleted `jmp` passes on.

* `Hw.reloc`: the heights of `dropNopJumps c` from those of `c`.
-/

open Cedarx Cedarc Cedarc.IR Cedarc.Steps
open Cedarc.OptPasses (posMap posMap_del posMap_keep cnt_mono cnt_lt)
open CedarxProofs.HBlk

namespace CedarxProofs.HReloc

theorem okI_remap (f : Nat → Nat) (i : Instr) (k : Nat) : OkI (remapInstr f i) k ↔ OkI i k := by
  cases i <;> exact Iff.rfl

theorem eff_remap (f : Nat → Nat) (i : Instr) : eff (remapInstr f i) = eff i := by
  cases i <;> rfl

theorem succs_remap (f : Nat → Nat) (i : Instr) (p q : Nat) (hq : q = f p)
    (hnext : f (p + 1) = q + 1) : succs q (remapInstr f i) = (succs p i).map f := by
  subst hq
  cases i <;> simp [remapInstr, succs, hnext, List.map_map, Function.comp_def]

theorem exists_kept (keep : Nat → Bool) : ∀ (m q : Nat), q < cnt keep m →
    ∃ p, p < m ∧ keep p = true ∧ cnt keep p = q
  | 0, q, h => absurd h (by simp [cnt])
  | m + 1, q, h => by
    by_cases hq : q < cnt keep m
    · obtain ⟨p, hp, hk, he⟩ := exists_kept keep m q hq
      exact ⟨p, by omega, hk, he⟩
    · have hk : keep m = true := by
        by_cases hkm : keep m = true
        · exact hkm
        · simp only [cnt, hkm] at h; simp at h; omega
      have : q = cnt keep m := by
        simp only [cnt, hk] at h; simp at h; omega
      exact ⟨m, by omega, hk, this.symm⟩

theorem kept_inj {keep : Nat → Bool} {n p p' : Nat} (hp : p ≤ n) (hp' : p' ≤ n)
    (kp : keep p = true) (kp' : keep p' = true) (h : cnt keep p = cnt keep p') : p = p' := by
  rcases Nat.lt_trichotomy p p' with hl | he | hg
  · have := cnt_lt (keep := keep) hl kp; omega
  · exact he
  · have := cnt_lt (keep := keep) hg kp'; omega

/-- The heights of `c` after deleting the no-op jumps `del`, which give `c'`. -/
theorem reloc_hw {del : Nat → Bool} {c c' : List Instr} {n : Nat} (hn : c.length = n)
    (hge : ∀ p, n ≤ p → del p = false)
    (hnop : ∀ p, del p = true → c[p]? = some (Instr.jmp (p + 1)))
    (hget : ∀ q, del q = false → c'[posMap del q]? = c[q]?.map (remapInstr (posMap del)))
    (hlen : c'.length = posMap del n)
    (cl : Closed 0 c n (fun _ => False)) (hw : Hw 0 c (some 0) none) :
    Closed 0 c' (0 + c'.length) (fun _ => False) ∧ Hw 0 c' (some 0) none := by
  obtain ⟨H, h0, hend, hok⟩ := hw
  simp only [Nat.zero_add] at hend
  rw [hn] at hend
  -- positions after a chain of deleted jumps
  have chain : ∀ m t, n - t ≤ m → t ≤ n → ∀ k, H t = some k →
      ∃ p1, t ≤ p1 ∧ p1 ≤ n ∧ del p1 = false ∧ posMap del p1 = posMap del t ∧ H p1 = some k := by
    intro m
    induction m with
    | zero =>
      intro t ht htn k hk
      have : t = n := by omega
      subst this
      exact ⟨t, Nat.le_refl _, Nat.le_refl _, hge t (Nat.le_refl _), rfl, hk⟩
    | succ m ih =>
      intro t ht htn k hk
      cases hd : del t with
      | false => exact ⟨t, Nat.le_refl _, htn, hd, rfl, hk⟩
      | true =>
        have hc := hnop t hd
        have htl : t < n := by
          have := (List.getElem?_eq_some_iff.mp hc).1; omega
        have hloc := hok t _ hc
        rw [Nat.zero_add] at hloc
        obtain ⟨-, -, hs⟩ := hloc k hk
        obtain ⟨-, hs1⟩ := hs (t + 1) (by simp [succs])
        obtain ⟨p1, a, b, c1, c2, c3⟩ := ih (t + 1) (by omega) (by omega) _ hs1
        refine ⟨p1, by omega, b, c1, ?_, ?_⟩
        · rw [c2]; exact posMap_del hd
        · simpa [eff] using c3
  let H' : Nat → Option Nat := fun q =>
    if h : ∃ p, p ≤ n ∧ del p = false ∧ posMap del p = q then H (Classical.choose h) else none
  have H'_eq : ∀ p, p ≤ n → del p = false → H' (posMap del p) = H p := by
    intro p hp kp
    have hex : ∃ p', p' ≤ n ∧ del p' = false ∧ posMap del p' = posMap del p := ⟨p, hp, kp, rfl⟩
    simp only [H', dite_eq_left hex]
    obtain ⟨a, b, c1⟩ := Classical.choose_spec hex
    have := kept_inj (keep := fun p => !del p) (n := n) a hp (by simp [b]) (by simp [kp]) c1
    rw [this]
  -- the source of a new position
  have src : ∀ idx i, c'[idx]? = some i → ∃ p i0, p < n ∧ del p = false ∧ posMap del p = idx ∧
      c[p]? = some i0 ∧ i = remapInstr (posMap del) i0 := by
    intro idx i hi
    have hlt : idx < posMap del n := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    obtain ⟨p, hp, kp, he⟩ := exists_kept (fun p => !del p) n idx hlt
    have kp' : del p = false := by simpa using kp
    have := hget p kp'
    rw [show posMap del p = idx from he, hi] at this
    obtain ⟨i0, hi0, hi0'⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨p, i0, hp, kp', he, hi0, hi0'.symm⟩
  have hnext : ∀ p, del p = false → posMap del (p + 1) = posMap del p + 1 := fun p h => posMap_keep h
  have succ_ok : ∀ p i0 s, c[p]? = some i0 → del p = false → p < n → s ∈ succs p i0 →
      s ≤ n := by
    intro p i0 s hc _ hp hs
    rcases cl p i0 s (by simpa using hc) (by simpa using hs) with h | h
    · simpa using h
    · exact h.elim
  refine ⟨?_, H', ?_, ?_, ?_⟩
  · intro idx i s hi hs
    obtain ⟨p, i0, hp, kp, he, hc, rfl⟩ := src idx i hi
    left
    simp only [Nat.zero_add] at hs ⊢
    rw [succs_remap _ _ p idx he.symm (by rw [← he]; exact hnext p kp)] at hs
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    rw [hlen]
    exact cnt_mono (fun p => !del p) (succ_ok p i0 s0 hc kp hp (by simpa using hs0))
  · obtain ⟨p1, -, b, c1, c2, c3⟩ := chain n 0 (by omega) (by omega) 0 h0
    rw [← c3, ← H'_eq p1 b c1, c2]; rfl
  · rw [Nat.zero_add, hlen, ← hend]
    exact H'_eq n (Nat.le_refl _) (hge n (Nat.le_refl _))
  · intro idx i hi k hk
    obtain ⟨p, i0, hp, kp, he, hc, rfl⟩ := src idx i hi
    rw [Nat.zero_add] at hk ⊢
    have hk' : H p = some k := by
      rw [← he, H'_eq p (by omega) kp] at hk; exact hk
    have hloc := hok p i0 hc
    rw [Nat.zero_add] at hloc
    obtain ⟨a, b, hs⟩ := hloc k hk'
    refine ⟨(okI_remap _ _ _).2 a, by rw [eff_remap]; exact b, fun s' hs' => ?_⟩
    rw [succs_remap _ _ p idx he.symm (by rw [← he]; exact hnext p kp)] at hs'
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨hps, hH⟩ := hs s0 hs0
    have hsn := succ_ok p i0 s0 hc kp hp hs0
    obtain ⟨p1, a1, b1, c1, c2, c3⟩ := chain n s0 (by omega) hsn _ hH
    refine ⟨?_, ?_⟩
    · rw [← he]; exact cnt_lt (keep := fun p => !del p) hps (by simp [kp])
    · rw [eff_remap, ← c2, H'_eq p1 b1 c1]; exact c3

end CedarxProofs.HReloc
