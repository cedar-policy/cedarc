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
import CedarcProofs.Complete.Decision.Pays
import CedarcProofs.Complete.Decision.Defs
import CedarcProofs.Total.Tables

/-!
# Completeness of `sort_by_cost`

`block_cost it` assembles the block of `it` (`assemble.asm`), which returns an error where the
Lean `IR.asm` does; the Lean `blockCost` is then `0`. On a compilable Lean item (`DItemOk`) the
Lean `IR.asm` succeeds (`block_asm_ok`), so `block_cost` succeeds when the measure of `asm`
(the field `asm` of `IRMeas`) at the block fits (`block_cost_complete`). `sort_by_cost l`
succeeds when that holds for every item of `l` (`sort_by_cost_complete`).

The lemmas take two hypotheses about functions of other parts: `AsmComplete M.asm` (the encoder
part) and the totality of `structure.decision_block` (`DecisionBlockTotal`, the full part).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.IR Cedarc.Pass Cedarc.DecisionPath

namespace CedarcProofs.Dec
open CedarcProofs

/-- `structure.decision_block` returns on every item. -/
def DecisionBlockTotal : Prop :=
  ∀ it, ∃ c, cedarc_kernel.structure.decision_block it = ok c

/-- The measure of the blocks of the items `L`: the largest measure of `asm` at the block of an
    item of `L`. -/
def blocksMeas (Masm : Array Cedarx.Lit → Nat → Code → Nat) (L : List Item) : Nat :=
  lmax (L.map fun it => Masm #[] 0 (DecisionPath.block it))

theorem blocksMeas_mem {Masm} {L : List Item} {it} (h : it ∈ L) :
    Masm #[] 0 (DecisionPath.block it) ≤ blocksMeas Masm L :=
  le_lmax (List.mem_map_of_mem (f := fun it => Masm #[] 0 (DecisionPath.block it)) h)

theorem costed_items_loop_spec (xs : alloc.vec.Vec (Usize × cedarc_kernel.tree.Item))
    (out : alloc.vec.Vec cedarc_kernel.tree.Item) (i : Usize) (ho : out.val.length ≤ i.val) :
    cedarc_kernel.decision_path.costed_items_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  loop_tot_out xs i out cedarc_kernel.decision_path.costed_items_loop.eq_1

section
variable {Masm : Array Cedarx.Lit → Nat → Code → Nat} (hA : AsmComplete Masm)
  (hDB : DecisionBlockTotal)
include hA hDB

theorem block_cost_complete {it : cedarc_kernel.tree.Item} {it' : Item} (hi : RItem it it')
    (hP : DItemOk it') (hb : Masm #[] 0 (DecisionPath.block it') ≤ Usize.max) :
    ∃ c, cedarc_kernel.decision_path.block_cost it = ok (.Ok c) := by
  obtain ⟨c, hc⟩ := hDB it
  have hr := decision_block_rel hi hc
  obtain ⟨q, hq⟩ := block_asm_ok hP #[] 0
  obtain ⟨r, hr'⟩ := hA hr (lits := alloc.vec.Vec.new _) (lits' := #[]) List.Forall₂.nil 0#usize
    ⟨q, hq⟩ hb
  unfold cedarc_kernel.decision_path.block_cost
  rw [hc, Std.bind_ok, hr', Std.bind_ok]
  exact ⟨_, rfl⟩

theorem with_costs_loop_complete {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') (hP : ∀ it ∈ l', DItemOk it)
    (hb : blocksMeas Masm l' ≤ Usize.max) :
    ∀ (out : alloc.vec.Vec (Usize × cedarc_kernel.tree.Item)) (i : Usize),
      out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.decision_path.with_costs_loop l out i = ok (.Ok r) := by
  have hn := hl.length_eq
  have := vec_len_le l
  intro out i ho
  induction hm : l.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.decision_path.with_costs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
    rw [ite_eq_right this]; exact ⟨_, rfl⟩
  | succ k ih =>
    rw [cedarc_kernel.decision_path.with_costs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len l := by rw [usize_lt_len]; omega
    rw [ite_eq_left hlt]
    have hlt' : i.val < l.val.length := by rw [usize_lt_len] at hlt; exact hlt
    rw [index_ok _ _ hlt', Std.bind_ok]
    have e := hl.get hlt' (by omega)
    simp only [List.get_eq_getElem] at e
    have hmem : l'[i.val] ∈ l' := List.getElem_mem _
    obtain ⟨c, hc⟩ := block_cost_complete hA hDB e (hP _ hmem)
      (Nat.le_trans (blocksMeas_mem hmem) hb)
    rw [hc, Std.bind_ok]
    obtain ⟨c1, hc1, -⟩ := spec_ok_exists (clone_item_spec l.val[i.val])
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (c, c1) (by omega)
    obtain ⟨i4, hi4, ei4⟩ := add1_ok i (by omega)
    dsimp only
    rw [hc1, Std.bind_ok, ho1, Std.bind_ok, hi4, Std.bind_ok]
    exact ih o1 i4 (by rw [eo1, ei4]; simp; omega) (by omega)

/-- `sort_by_cost l` succeeds on items whose Lean counterparts are compilable, when the measure
    of `asm` at the block of each fits. -/
theorem sort_by_cost_complete {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Item}
    (hl : List.Forall₂ RItem l.val l') (hP : ∀ it ∈ l', DItemOk it)
    (hb : blocksMeas Masm l' ≤ Usize.max) :
    ∃ r, cedarc_kernel.decision_path.sort_by_cost l = ok (.Ok r) := by
  unfold cedarc_kernel.decision_path.sort_by_cost cedarc_kernel.decision_path.with_costs
  obtain ⟨xs, hxs⟩ := with_costs_loop_complete hA hDB hl hP hb (alloc.vec.Vec.new _) 0#usize
    (by simp)
  rw [hxs, Std.bind_ok]
  dsimp only
  obtain ⟨v, hv, -⟩ := spec_ok_exists (merge_sort_total
    cedarc_kernel.decision_path.CostLe.Insts.Cedarc_kernelSortLePairUsizeItem ()
    (fun x y => by
      obtain ⟨_, _⟩ := x; obtain ⟨_, _⟩ := y
      simp [cedarc_kernel.decision_path.CostLe.Insts.Cedarc_kernelSortLePairUsizeItem.le])
    (fun x => by
      obtain ⟨_, it⟩ := x
      simp only [cedarc_kernel.decision_path.CostLe.Insts.Cedarc_kernelSortLePairUsizeItem.dup,
        Aeneas.Std.uncurry]
      obtain ⟨c, hc, -⟩ := spec_ok_exists (clone_item_spec it)
      rw [hc]; simp) xs)
  rw [hv, Std.bind_ok]
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (costed_items_loop_spec v (alloc.vec.Vec.new _) 0#usize
    (by simp))
  simp only [cedarc_kernel.decision_path.costed_items]
  rw [hv1, Std.bind_ok]; exact ⟨_, rfl⟩

end

end CedarcProofs.Dec
