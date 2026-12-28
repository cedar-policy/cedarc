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
import CedarcProofs.Size.Defs
import CedarcProofs.Complete.Encoder.LeanOk

/-!
# Size of the wire encoding of a compiled program: the lemmas on instructions

We bound the wire measure of an instruction by its atoms (`wInstr_toP_le`, with the bound
`instrWire`) and the operand number `instrNum` by `opNum` (`instrNum_toP_le`), and prove that
the deletion of the jumps to the next instruction (`Steps.progCode`) and the attribute hints
(`resolveHint`) keep the atoms, operands and jump targets. `asmOpMax c` is the largest slot or
stack depth of a `dup`, `pick`, `setRes` or `setErr` instruction of the assembled code, and
`compileProg_parts` splits the program that `compileProg` returns into its parts. The hint word
of a `getAttr` is not counted by the wire measure (`instrNum`).
-/
open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs
namespace SzW

/-! ### Sums and maxima -/

theorem sum_le_mul {β : Type} (f : β → Nat) (B : Nat) :
    ∀ (l : List β), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := sum_le_mul f B l (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem foldr_max_le_of {β : Type} (f : β → Nat) (B : Nat) :
    ∀ (l : List β), (∀ x ∈ l, f x ≤ B) → l.foldr (fun y n => max (f y) n) 0 ≤ B
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := foldr_max_le_of f B l (fun y hy => h y (by simp [hy]))
    simp only [List.foldr_cons]
    omega

/-! ### The wire measure of one instruction -/

/-- Returns the bound on the wire measure of an instruction whose atom measure is `K`:
    `10 + 9 K + K²`. The square comes from the attribute lists of `hasAttrs` and `mkRecord`,
    which have at most `K` names of at most `K` bytes each. -/
def instrWire (K : Nat) : Nat := 10 + 9 * K + K * K

theorem keepFirst_length : ∀ (seen ks : List String), (keepFirst seen ks).length = ks.length
  | _, [] => rfl
  | seen, k :: ks => by
    simp only [keepFirst]
    split <;> simp [keepFirst_length]

theorem keepFirst_sum : ∀ (seen ks : List String),
    ((keepFirst seen ks).map wOptElem).sum ≤ (ks.map fun k => 1 + wStr k).sum
  | _, [] => by simp [keepFirst]
  | seen, k :: ks => by
    simp only [keepFirst]
    split
    · have := keepFirst_sum seen ks
      simp only [List.map_cons, List.sum_cons, wOptElem]; omega
    · have := keepFirst_sum (k :: seen) ks
      simp only [List.map_cons, List.sum_cons, wOptElem]; omega

theorem strs_sum_le (ks : List String) (K : Nat) (hl : ks.length ≤ K)
    (hk : ks.foldr (fun p n => max (strAtom p) n) 0 ≤ K) :
    (ks.map wStr).sum ≤ K * (4 + K) := by
  have h := sum_le_mul wStr (4 + K) ks (fun x hx => by
    have := le_foldr_max_of_mem strAtom hx
    have e : wStr x = 4 + strAtom x := rfl
    omega)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hl)

/-- For every literal reference table `refs` and instruction `i`, the wire measure of the
    packed instruction `toPInstr refs i` is at most `instrWire (instrAtomMax i)`. -/
theorem wInstr_toP_le (refs : Array Ref) (i : Instr) :
    wInstr (toPInstr refs i) ≤ instrWire (instrAtomMax i) := by
  have hq : ∀ K, 10 ≤ instrWire K ∧ 9 * K + 10 ≤ instrWire K := fun K => by
    unfold instrWire; omega
  cases i with
  | isType ety =>
    simp only [toPInstr, wInstr, instrAtomMax, wStr, tyAtom]; have := hq ((encName ety).toUTF8.size); omega
  | like p =>
    simp only [toPInstr, wInstr, instrAtomMax]; have := hq (wPat p); omega
  | getAttr a h =>
    simp only [toPInstr, wInstr, instrAtomMax, wStr, strAtom]; have := hq (a.toUTF8.size); omega
  | hasAttr a =>
    simp only [toPInstr, wInstr, instrAtomMax, wStr, strAtom]; have := hq (a.toUTF8.size); omega
  | hasAttrs a ks =>
    simp only [toPInstr, wInstr, instrAtomMax, wStrs, List.map_cons, List.sum_cons,
      List.length_cons]
    generalize hK : max (strAtom a) (max ks.length (ks.foldr (fun p n => max (strAtom p) n) 0)) = K
    have h1 := strs_sum_le ks K (by omega) (by omega)
    have h2 : wStr a ≤ 4 + K := by unfold wStr; unfold strAtom at hK; omega
    have h3 : ks.length ≤ K := by omega
    unfold instrWire
    have : K * (4 + K) = 4 * K + K * K := by rw [Nat.mul_add, Nat.mul_comm K 4]
    omega
  | mkSet n => simp only [toPInstr, wInstr, instrAtomMax]; have := hq n; omega
  | mkRecord ks =>
    simp only [toPInstr, wInstr, instrAtomMax, wOpt, keepFirst_length]
    generalize hK : max ks.length (ks.foldr (fun p n => max (strAtom p) n) 0) = K
    have h0 := keepFirst_sum [] ks
    have h1 := strs_sum_le ks K (by omega) (by omega)
    have h2 : (ks.map fun k => 1 + wStr k).sum = ks.length + (ks.map wStr).sum := by
      clear h0 h1 hK
      induction ks with
      | nil => rfl
      | cons k ks ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    have h3 : ks.length ≤ K := by omega
    unfold instrWire
    have : K * (4 + K) = 4 * K + K * K := by rw [Nat.mul_add, Nat.mul_comm K 4]
    omega
  | jmpAct v tbl d =>
    simp only [toPInstr, wInstr, instrAtomMax, wEnt, List.length_map, List.map_map]
    have : (List.map ((fun (_ : Ref × Nat) => 8) ∘ fun x => (refs[x.1]!, x.2)) tbl).sum
        = tbl.length * 8 := by
      have := sum_le_mul ((fun (_ : Ref × Nat) => 8) ∘ fun (x : Nat × Nat) => (refs[x.1]!, x.2)) 8 tbl
        (fun _ _ => Nat.le_refl _)
      have h' : ∀ (l : List (Nat × Nat)),
          (List.map ((fun (_ : Ref × Nat) => 8) ∘ fun (x : Nat × Nat) => (refs[x.1]!, x.2)) l).sum
            = l.length * 8 := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; simp; omega
      exact h' tbl
    rw [this]; have := hq tbl.length; omega
  | ext op =>
    cases op <;> simp only [toPInstr, wInstr, instrAtomMax] <;> first
      | (have := hq 0; omega)
      | (rename_i n; have := hq n; omega)
  | _ => refine Nat.le_trans ?_ (hq (instrAtomMax _)).1; simp only [toPInstr, wInstr]; omega

/-! ### Jump targets and numbers of an instruction -/

/-- Returns the slot or stack depth that the instruction `i` carries: `k` of `dup k`,
    `pick k`, `setRes k` and `setErr k`; 0 for the others. -/
def opNum : Instr → Nat
  | .dup k | .pick k | .setRes k | .setErr k => k
  | _ => 0

/-- For every literal reference table `refs`, instruction `i` and number `B` that is at least
    every jump target of `i`, the largest number that the Lean writer writes for an operand of
    `toPInstr refs i` that is not a length (`instrNum`) is at most the largest of `B`, the atom
    measure of `i` and the slot or depth `opNum i`. -/
theorem instrNum_toP_le (refs : Array Ref) (i : Instr) (B : Nat)
    (ht : ∀ t ∈ instrTargets i, t ≤ B) :
    instrNum (toPInstr refs i) ≤ max B (max (instrAtomMax i) (opNum i)) := by
  cases i with
  | jmp t | jmpIfFalse t | jmpIfTrue t | tryBeg t =>
    have := ht t (by simp [instrTargets])
    simp only [toPInstr, instrNum]; omega
  | jmpAct v tbl d =>
    have hd := ht d (by simp [instrTargets])
    simp only [toPInstr, instrNum]
    have : (List.map (fun x => (refs[x.1]!, x.2)) tbl).foldr (fun e n => max e.2 n) 0 ≤ B := by
      refine foldr_max_le_of (fun (e : Ref × Nat) => e.2) B _ (fun e he => ?_)
      simp only [List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact ht x.2 (by simp only [instrTargets, List.mem_cons, List.mem_map]; exact Or.inr ⟨x, hx, rfl⟩)
    omega
  | mkSet n => simp only [toPInstr, instrNum, instrAtomMax]; omega
  | ext op =>
    cases op <;> simp only [toPInstr, instrNum, instrAtomMax] <;> omega
  | setRes k | setErr k | pick k | dup k => simp only [toPInstr, instrNum, opNum]; omega
  | _ => simp only [toPInstr, instrNum]; omega

theorem instrAtomMax_remap (f : Nat → Nat) (i : Instr) :
    instrAtomMax (Steps.remapInstr f i) = instrAtomMax i := by
  cases i <;> simp [Steps.remapInstr, instrAtomMax]

theorem opNum_remap (f : Nat → Nat) (i : Instr) : opNum (Steps.remapInstr f i) = opNum i := by
  cases i <;> rfl

theorem instrTargets_remap (f : Nat → Nat) (i : Instr) :
    instrTargets (Steps.remapInstr f i) = (instrTargets i).map f := by
  cases i <;> simp [Steps.remapInstr, instrTargets]

theorem instrAtomMax_resolve (ets : EntitySchema) (i : Instr) :
    instrAtomMax (resolveHint ets i) = instrAtomMax i := by
  unfold resolveHint; split <;> rfl

theorem opNum_resolve (ets : EntitySchema) (i : Instr) : opNum (resolveHint ets i) = opNum i := by
  unfold resolveHint; split <;> rfl

theorem instrTargets_resolve (ets : EntitySchema) (i : Instr) :
    instrTargets (resolveHint ets i) = instrTargets i := by
  unfold resolveHint; split <;> rfl

/-! ### The level 4 steps -/

theorem prefixCounts_get (keep : Nat → Bool) : ∀ n,
    (Steps.prefixCounts keep n).size = n + 1 ∧
      ∀ t, t ≤ n → (Steps.prefixCounts keep n)[t]? = some (Steps.cnt keep t)
  | 0 => by
    refine ⟨rfl, fun t ht => ?_⟩
    have : t = 0 := by omega
    subst this; rfl
  | n + 1 => by
    obtain ⟨hs, hg⟩ := prefixCounts_get keep n
    have e : Steps.prefixCounts keep (n + 1) =
        (Steps.prefixCounts keep n).push
          ((Steps.prefixCounts keep n).getD n 0 + if keep n then 1 else 0) := by
      simp only [Steps.prefixCounts, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    have hn : (Steps.prefixCounts keep n).getD n 0 = Steps.cnt keep n := by
      simp [Array.getD_eq_getD_getElem?, hg n (Nat.le_refl _)]
    rw [e, hn]
    refine ⟨by simp [hs], fun t ht => ?_⟩
    rw [Array.getElem?_push]
    by_cases h : t = n + 1
    · subst h; simp [hs, Steps.cnt]
    · have hne : t ≠ (Steps.prefixCounts keep n).size := by omega
      simp only [hne, ↓reduceIte]; exact hg t (by omega)

/-- For every predicate `keep`, size `n` and position `t ≤ n`, the new position of `t` after the
    positions that fail `keep` are deleted is at most `t`. -/
theorem newPos_le (keep : Nat → Bool) (n t : Nat) (ht : t ≤ n) :
    Steps.newPos (Steps.prefixCounts keep n) t ≤ t := by
  obtain ⟨hs, hg⟩ := prefixCounts_get keep n
  have : Steps.newPos (Steps.prefixCounts keep n) t = Steps.cnt keep t := by
    simp [Steps.newPos, Array.getD_eq_getD_getElem?, hg t ht]
  rw [this]
  exact cnt_le keep t

/-- For every program `cp`, every instruction of `Steps.progCode cp` is
    `remapInstr f i` for an instruction `i` of `cp` and a map `f` that sends every number
    `t ≤ cp.instrs.size` to a number at most `t`. -/
theorem progCode_mem {cp : CompiledProg} {j : Instr} (hj : j ∈ (Steps.progCode cp).instrs.toList) :
    ∃ f : Nat → Nat, ∃ i ∈ cp.instrs.toList, j = Steps.remapInstr f i ∧
      ∀ t, t ≤ cp.instrs.size → f t ≤ t := by
  simp only [Steps.progCode, Steps.dropNopJumps, Steps.deleteAt, Steps.keptList,
    List.toList_toArray, List.mem_filterMap, List.mem_range] at hj
  obtain ⟨p, hp, hj⟩ := hj
  split at hj
  · cases hj
    refine ⟨_, _, ?_, rfl, fun t ht => newPos_le _ _ t ht⟩
    simp
  · cases hj

/-! ### The wire measure of a program -/

/-- Returns the largest `opNum` of the instructions that `IR.asm #[] 0 c` returns, and 0 when it
    returns an error. -/
def asmOpMax (c : Code) : Nat :=
  match IR.asm #[] 0 c with
  | .ok (_, code) => code.foldr (fun i n => max (opNum i) n) 0
  | .error _ => 0

/-- For every program `pp` that `compileProg ets nres c` returns, `pp` has `nres` result slots,
    and its arena is the arena that `seedLits` builds from the literals of the assembled
    program after the level 4 steps and the hints. -/
theorem compileProg_parts {ets : EntitySchema} {nres : Nat} {c : Code} {pp : PProg}
    (h : compileProg ets nres c = .ok pp) :
    ∃ cp, IR.assemble nres c = .ok cp ∧ pp.nres = nres ∧
      pp.prog = (resolveHints ets (Steps.progCode cp)).instrs.map
        (toPInstr (seedLits (resolveHints ets (Steps.progCode cp)).lits).2) ∧
      pp.arena = (seedLits (resolveHints ets (Steps.progCode cp)).lits).1 := by
  unfold compileProg assembleProg at h
  obtain ⟨cp, hcp, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cp0, hcp0, hcp⟩ := except_bind_ok_iff.1 hcp
  simp only [Except.ok.injEq] at hcp h; subst hcp; subst h
  exact ⟨cp0, hcp0, rfl, rfl, rfl⟩

end SzW
end CedarcProofs
