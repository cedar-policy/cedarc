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
import CedarcProofs.Size.CompileAt

/-!
# Invariant of the assembler on one node

We define the invariant `XOk A c lits b lits' tbl d body` of one step of the assembler, which
assembles the code `c` from index `b` into the instructions `body`, the jump table `tbl`, the
default target `d` and the literal table `lits'`: the instructions have atoms at most `A` and
jump targets at most `b + body.length`, the table has at most `uidCount c` entries, and `lits'`
extends `lits` by at most `body.length + uidCount c` literals with atoms at most `A`. Every
successful `asmX lits b c` satisfies `XOk (codeAtomMax c)` (`asmX_inv`). Its proof uses the
lemmas on the tables of `jmpAct` (`canonTbl_sub`), on the head of a `uidIn` (`withHead_ok`) and
on the interning of uids (`internUids_inv`).
-/

open Cedar.Spec Cedar.Data
open Cedarx
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs.SzA

/-! ### Tables of `jmpAct` -/

theorem firstEntries_sublist (lits : Array Lit) :
    ∀ (seen : List EntityUID) (es : List (Nat × Nat)), (firstEntries lits seen es).Sublist es
  | _, [] => by simp [firstEntries]
  | seen, e :: es => by
    simp only [firstEntries]
    split
    · split
      · exact (firstEntries_sublist lits seen es).cons _
      · exact (firstEntries_sublist lits _ es).cons_cons _
    · exact (firstEntries_sublist lits seen es).cons_cons _

theorem canonTbl_sub (lits : Array Lit) (tbl : List (Nat × Nat)) :
    (canonTbl lits tbl).length ≤ tbl.length ∧ ∀ p ∈ canonTbl lits tbl, p ∈ tbl := by
  unfold canonTbl
  split
  · have hs := firstEntries_sublist lits [] tbl
    refine ⟨by rw [List.length_mergeSort]; exact hs.length_le, fun p hp => ?_⟩
    exact hs.subset ((List.mem_mergeSort).1 hp)
  · exact ⟨Nat.le_refl _, fun _ h => h⟩

theorem withHead_len (lits : Array Lit) (c : Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : (withHead lits c tbl d body).length = body.length + headLen c := by
  cases c <;> simp [withHead, headLen]

/-- States the invariant of `asmX lits b c = .ok (lits', tbl, d, body)` with atom bound `A`:
    the instructions of `body` have atoms at most `A` and targets at most `b + body.length`, the
    table `tbl` has at most `uidCount c` entries, all with targets at most `b + body.length`,
    the default `d` is at most `b + body.length`, and `lits'` extends `lits` by at most
    `body.length + uidCount c` literals, each with atoms at most `A`. -/
def XOk (A : Nat) (c : Code) (lits : Array Lit) (b : Nat) (lits' : Array Lit)
    (tbl : List (Nat × Nat)) (d : Nat) (body : List Instr) : Prop :=
  (∀ i ∈ body, InsOk A (b + body.length) i) ∧ tbl.length ≤ uidCount c ∧
    (∀ p ∈ tbl, p.2 ≤ b + body.length) ∧ d ≤ b + body.length ∧
    LitsOk A lits lits' (body.length + uidCount c)

/-- For the body of `c` assembled from `b + headLen c` with the invariant `XOk`, every
    instruction of `withHead lits₀ c tbl d body` has atoms at most `A` and targets at most `b`
    plus its length, when `A` bounds `uidCount c` for a `uidIn`. -/
theorem withHead_ok {A : Nat} {c : Code} {lits lits' lits₀ : Array Lit} {b : Nat}
    {tbl : List (Nat × Nat)} {d : Nat} {body : List Instr}
    (h : XOk A c lits (b + headLen c) lits' tbl d body) (hA : headLen c = 1 → uidCount c ≤ A) :
    ∀ i ∈ withHead lits₀ c tbl d body, InsOk A (b + (withHead lits₀ c tbl d body).length) i := by
  obtain ⟨p, ht, hp, hd, -⟩ := h
  rw [withHead_len]
  cases c with
  | uidIn v us t e =>
    have hA := hA rfl
    simp only [withHead, headLen, List.mem_cons] at p hp hd ⊢
    intro i hi
    rcases hi with rfl | hi
    · obtain ⟨h₁, h₂⟩ := canonTbl_sub lits₀ tbl
      refine ⟨by simp only [instrAtomMax]; omega, fun x hx => ?_⟩
      simp only [instrTargets, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨q, hq, rfl⟩
      · omega
      · have := hp q (h₂ q hq); omega
    · exact (p i hi).mono (Nat.le_refl _) (by omega)
  | _ =>
    simp only [withHead, headLen, Nat.add_zero] at p ⊢
    exact p

theorem internUids_inv {A : Nat} : ∀ (lits : Array Lit) (us : List EntityUID),
    (∀ u ∈ us, uidAtom u ≤ A) →
    (internUids lits us).2.length = us.length ∧ LitsOk A lits (internUids lits us).1 us.length
  | lits, [], _ => by simp [internUids, LitsOk.refl]
  | lits, u :: us, hu => by
    simp only [internUids]
    have h₁ := internLitL_litsOk (A := A) lits (.uid u) (hu u (List.mem_cons_self ..))
    obtain ⟨h₂, h₃⟩ := internUids_inv (internLitA lits (.uid u)).1 us
      (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    refine ⟨by simpa using h₂, ?_⟩
    have := h₁.trans h₃
    exact this.mono (Nat.le_refl _) (by simp; omega)

/-- For every successful `asmX lits b c = .ok (lits', tbl, d, body)`, the invariant
    `XOk (codeAtomMax c) c lits b lits' tbl d body` holds. -/
theorem asmX_inv :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → XOk (codeAtomMax c) c lits b lits' tbl d body
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨p, q⟩ := compileAtL_inv (ctx := []) h₁
    exact ⟨p, by simp [uidCount], by simp, by omega, by simpa [uidCount, codeAtomMax] using q⟩
  | .actionEq u, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, by simp, by simp, by simp, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro i (rfl | rfl | rfl) <;> exact insOk_zero rfl rfl
    · exact (internLitL_litsOk lits (.uid u) (by simp [litAtomMax, codeAtomMax])).mono
        (Nat.le_refl _) (by simp [uidCount])
  | .lit _, lits, b, lits', tbl, d, body, h | .pick _, lits, b, lits', tbl, d, body, h
  | .setRes _, lits, b, lits', tbl, d, body, h | .setErr _, lits, b, lits', tbl, d, body, h
  | .halt, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, by simp, by simp, by simp, LitsOk.refl _ _ _⟩
    simp only [List.mem_singleton, forall_eq]; exact insOk_zero rfl rfl
  | .skip, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by simp, by simp, by simp, by simp, LitsOk.refl _ _ _⟩
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc := codeAtomMax_seq x y
    have r₁ := asmX_inv x h₁
    have r₂ := asmX_inv y h₂
    have w₁ := withHead_ok (lits₀ := l₁) r₁ (fun hh => by
      cases x <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have w₂ := withHead_ok (lits₀ := l₂) r₂ (fun hh => by
      cases y <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have hl := (r₁.2.2.2.2.mono hc.1 (Nat.le_refl _)).trans (r₂.2.2.2.2.mono hc.2 (Nat.le_refl _))
    simp only [withHead_len] at w₁ w₂
    refine ⟨fun i hi => ?_, by simp, by simp, by simp, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.length_append, withHead_len] at hi ⊢
      rcases hi with hi | hi
      · exact (w₁ i hi).mono hc.1 (by omega)
      · exact (w₂ i hi).mono hc.2 (by omega)
    · simp only [List.length_append, withHead_len, uidCount]; omega
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc := codeAtomMax_guard m t
    obtain ⟨p, q⟩ := compileAtL_inv (ctx := []) h₁
    have r₂ := asmX_inv t h₂
    have w₂ := withHead_ok (lits₀ := l₂) r₂ (fun hh => by
      cases t <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have hl := (q.mono hc.1 (Nat.le_refl _)).trans (r₂.2.2.2.2.mono hc.2 (Nat.le_refl _))
    simp only [withHead_len] at w₂
    refine ⟨fun i hi => ?_, by simp, by simp, by simp, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton,
        withHead_len] at hi ⊢
      rcases hi with (hi | rfl) | hi
      · exact (p i hi).mono hc.1 (by omega)
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₂ i hi).mono hc.2 (by omega)
    · simp only [List.length_append, List.length_singleton, withHead_len, uidCount]; omega
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc := codeAtomMax_cond x y
    have r₁ := asmX_inv x h₁
    have r₂ := asmX_inv y h₂
    have w₁ := withHead_ok (lits₀ := l₁) r₁ (fun hh => by
      cases x <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have w₂ := withHead_ok (lits₀ := l₂) r₂ (fun hh => by
      cases y <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have hl := (r₁.2.2.2.2.mono hc.1 (Nat.le_refl _)).trans (r₂.2.2.2.2.mono hc.2 (Nat.le_refl _))
    simp only [withHead_len] at w₁ w₂
    refine ⟨fun i hi => ?_, by simp, by simp, by simp, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton,
        withHead_len] at hi ⊢
      rcases hi with ((rfl | hi) | rfl) | hi
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₁ i hi).mono hc.1 (by omega)
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₂ i hi).mono hc.2 (by omega)
    · simp only [List.length_append, List.length_singleton, withHead_len, uidCount]; omega
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc := codeAtomMax_handle x y
    have r₁ := asmX_inv x h₁
    have r₂ := asmX_inv y h₂
    have w₁ := withHead_ok (lits₀ := l₁) r₁ (fun hh => by
      cases x <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have w₂ := withHead_ok (lits₀ := l₂) r₂ (fun hh => by
      cases y <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have hl := (r₁.2.2.2.2.mono hc.1 (Nat.le_refl _)).trans (r₂.2.2.2.2.mono hc.2 (Nat.le_refl _))
    simp only [withHead_len] at w₁ w₂
    refine ⟨fun i hi => ?_, by simp, by simp, by simp, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        List.length_append, List.length_cons, List.length_nil,
        withHead_len] at hi ⊢
      rcases hi with ((rfl | hi) | (rfl | rfl)) | hi
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₁ i hi).mono hc.1 (by omega)
      · exact insOk_zero rfl rfl
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₂ i hi).mono hc.2 (by omega)
    · simp only [List.length_append, List.length_cons, List.length_nil,
        withHead_len, uidCount]; omega
  | .typeIs v ety x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hc := codeAtomMax_typeIs v ety x y
    have r₁ := asmX_inv x h₁
    have r₂ := asmX_inv y h₂
    have w₁ := withHead_ok (lits₀ := l₁) r₁ (fun hh => by
      cases x <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have w₂ := withHead_ok (lits₀ := l₂) r₂ (fun hh => by
      cases y <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    have hl := (r₁.2.2.2.2.mono hc.2.1 (Nat.le_refl _)).trans
      (r₂.2.2.2.2.mono hc.2.2 (Nat.le_refl _))
    simp only [withHead_len] at w₁ w₂
    refine ⟨fun i hi => ?_, by simp, by simp, by simp, hl.mono (Nat.le_refl _) ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        List.length_append, List.length_cons, List.length_nil,
        withHead_len] at hi ⊢
      rcases hi with (((rfl | rfl | rfl) | hi) | rfl) | hi
      · exact insOk_zero rfl rfl
      · exact ⟨by simpa [instrAtomMax] using hc.1, fun x hx => by simp [instrTargets] at hx⟩
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₁ i hi).mono hc.2.1 (by omega)
      · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
      · exact (w₂ i hi).mono hc.2.2 (by omega)
    · simp only [List.length_append, List.length_cons, List.length_nil,
        withHead_len, uidCount]; omega
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    have hc := codeAtomMax_uidIn v us t e
    obtain ⟨hu₁, hu₂⟩ := internUids_inv (A := codeAtomMax (.uidIn v us t e)) lits us hc.2.1
    have r₁ := asmX_inv t h₁
    have w₁ := withHead_ok (lits₀ := l₁) r₁ (fun hh => by
      cases t <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
    simp only [withHead_len] at w₁
    have hti := withHead_len l₁ t tt td tb
    have hcnt : uidCount (.uidIn v us t e) = us.length + uidCount t + uidCount e := rfl
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := asmX_inv e h₂
      have hl := (hu₂.trans (r₁.2.2.2.2.mono hc.2.2.1 (Nat.le_refl _))).trans
        (r₂.2.2.2.2.mono hc.2.2.2 (Nat.le_refl _))
      refine ⟨fun i hi => ?_, ?_, fun p hp => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
      · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton,
          withHead_len] at hi ⊢
        rcases hi with (hi | rfl) | hi
        · exact (w₁ i hi).mono hc.2.2.1 (by omega)
        · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
        · exact (r₂.1 i hi).mono hc.2.2.2 (by omega)
      · have := r₂.2.1; simp only [List.length_append, List.length_map, hu₁]; omega
      · simp only [List.mem_append, List.mem_map] at hp
        simp only [List.length_append, List.length_singleton, withHead_len]
        rcases hp with ⟨r, -, rfl⟩ | hp
        · simp only; omega
        · have := r₂.2.2.1 p hp; omega
      · have := r₂.2.2.2.1
        simp only [List.length_append, List.length_singleton, withHead_len]; omega
      · simp only [List.length_append, List.length_singleton, withHead_len]; omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have r₂ := asmX_inv e h₂
      have w₂ := withHead_ok (lits₀ := l₂) r₂ (fun hh => by
        cases e <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1)
      simp only [withHead_len] at w₂
      have hl := (hu₂.trans (r₁.2.2.2.2.mono hc.2.2.1 (Nat.le_refl _))).trans
        (r₂.2.2.2.2.mono hc.2.2.2 (Nat.le_refl _))
      refine ⟨fun i hi => ?_, ?_, fun p hp => ?_, ?_, hl.mono (Nat.le_refl _) ?_⟩
      · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton,
          withHead_len] at hi ⊢
        rcases hi with (hi | rfl) | hi
        · exact (w₁ i hi).mono hc.2.2.1 (by omega)
        · exact ⟨by simp [instrAtomMax], fun x hx => by simp [instrTargets] at hx; omega⟩
        · exact (w₂ i hi).mono hc.2.2.2 (by omega)
      · simp only [List.length_map, hu₁]; omega
      · simp only [List.mem_map] at hp
        obtain ⟨r, -, rfl⟩ := hp
        simp only [List.length_append, List.length_singleton, withHead_len]; omega
      · simp only [List.length_append, List.length_singleton, withHead_len]; omega
      · simp only [List.length_append, List.length_singleton, withHead_len]; omega

end CedarcProofs.SzA
