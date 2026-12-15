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
import KernelProofs.TotalWellFormed
import KernelProofs.TotalClone
import KernelProofs.TotalLoad
import KernelProofs.Authorizer

/-!
# Totality of the program post-processing

`prog.rs`: the attribute hints (`entry_hint`, `ety_hint`, `resolve_hint(s)`) and the removal of
the jumps to the next instruction (`prefix_counts`, `new_pos`, `remap_*`, `drop_nop_jumps`). No
function pushes more than one item per instruction, so no bound beyond the length of the
program is needed.
-/
open Aeneas Aeneas.Std Result
namespace KernelProofs
open cedarc_kernel

theorem usize_max_gt_zero : 0 < Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem find_field_loop_spec (fs : alloc.vec.Vec types.Field) (a : alloc.vec.Vec Std.U8)
    (i : Usize) : lookup.find_field_loop fs a i ⦃ r => ∀ j, r = some j → j.val < fs.val.length ⦄ := by
  loop_tot fs i lookup.find_field_loop.eq_1

theorem find_ets_loop_lt (ets : alloc.vec.Vec types.EtsEntry) (n : types.Name) (i : Usize) :
    lookup.find_ets_loop ets n i ⦃ r => ∀ j, r = some j → j.val < ets.val.length ⦄ := by
  loop_tot ets i lookup.find_ets_loop.eq_1

theorem find_ets_lt (ets : alloc.vec.Vec types.EtsEntry) (n : types.Name) :
    lookup.find_ets ets n ⦃ r => ∀ j, r = some j → j.val < ets.val.length ⦄ :=
  find_ets_loop_lt ets n 0#usize

attribute [step] find_field_loop_spec

@[step] theorem find_field_spec (fs : alloc.vec.Vec types.Field) (a : alloc.vec.Vec Std.U8) :
    lookup.find_field fs a ⦃ r => ∀ j, r = some j → j.val < fs.val.length ⦄ :=
  find_field_loop_spec fs a 0#usize

@[step] theorem entry_hint_spec (e : types.Entry) (a : alloc.vec.Vec Std.U8) :
    prog.entry_hint e a ⦃ _ => True ⦄ := by
  unfold prog.entry_hint; cases e <;> tot2

@[step] theorem ety_hint_spec (ets : alloc.vec.Vec types.EtsEntry) (t : types.Name)
    (a : alloc.vec.Vec Std.U8) : prog.ety_hint ets t a ⦃ _ => True ⦄ := by
  unfold prog.ety_hint
  obtain ⟨o, ho, hlt⟩ := spec_ok_exists (find_ets_lt ets t)
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some j =>
    have := hlt j rfl
    dsimp only
    rw [index_ok _ _ this, Std.bind_ok]
    exact entry_hint_spec _ _

@[step] theorem nop_at_spec (instrs : alloc.vec.Vec bytecode.Instr) (p : Usize) :
    prog.nop_at instrs p ⦃ _ => True ⦄ := by
  unfold prog.nop_at
  by_cases h : p < alloc.vec.Vec.len instrs
  · have h' : p.val < instrs.val.length := by rw [usize_lt_len] at h; exact h
    simp only [h, ↓reduceIte]
    rw [index_ok _ _ h', Std.bind_ok]
    generalize instrs.val[p.val] = x
    cases x <;> tot2
  · simp [h]

@[step] theorem clone_instr_spec (i : bytecode.Instr) : clone.clone_instr i ⦃ r => r = i ⦄ := by
  rw [clone_instr_total, WP.spec_ok]

@[step] theorem clone_bytes_spec_prog (a : alloc.vec.Vec Std.U8) : clone.clone_bytes a ⦃ r => r = a ⦄ :=
  clone_bytes_spec a

@[step] theorem resolve_hint_spec (ets : alloc.vec.Vec types.EtsEntry) (i : bytecode.Instr) :
    prog.resolve_hint ets i ⦃ _ => True ⦄ := by
  unfold prog.resolve_hint
  cases i <;> tot2

theorem resolve_hints_loop_spec (ets : alloc.vec.Vec types.EtsEntry)
    (instrs out : alloc.vec.Vec bytecode.Instr) (i : Usize) (ho : out.val.length = i.val) :
    prog.resolve_hints_loop ets instrs out i ⦃ _ => True ⦄ := by
  have := vec_len_le instrs
  induction hm : instrs.val.length - i.val generalizing out i with
  | zero => rw [prog.resolve_hints_loop.eq_1]; tot
  | succ k ih => rw [prog.resolve_hints_loop.eq_1]; tot

@[step] theorem resolve_hints_spec (ets : alloc.vec.Vec types.EtsEntry) (cp : bytecode.CompiledProg) :
    prog.resolve_hints ets cp ⦃ _ => True ⦄ := by
  unfold prog.resolve_hints
  have := resolve_hints_loop_spec ets cp.instrs (alloc.vec.Vec.new _) 0#usize (by simp)
  tot

/-- The prefix counts of a program of fewer than `Usize.max` instructions: one count per
instruction and one more, so the vector holds `instrs.length + 1` items. -/
theorem prefix_counts_loop_spec (instrs : alloc.vec.Vec bytecode.Instr)
    (hn : instrs.val.length < Usize.max)
    (pre : alloc.vec.Vec Usize) (c i : Usize) (hp : pre.val.length = i.val + 1) (hc : c.val ≤ i.val) :
    prog.prefix_counts_loop instrs pre c i ⦃ _ => True ⦄ := by
  induction hm : instrs.val.length - i.val generalizing pre c i with
  | zero => rw [prog.prefix_counts_loop.eq_1]; tot
  | succ k ih => rw [prog.prefix_counts_loop.eq_1]; tot2

theorem prefix_counts_spec (instrs : alloc.vec.Vec bytecode.Instr)
    (hn : instrs.val.length < Usize.max) : prog.prefix_counts instrs ⦃ _ => True ⦄ := by
  unfold prog.prefix_counts
  obtain ⟨p0, hp0, ep0⟩ := push_ok (alloc.vec.Vec.new Usize) 0#usize (by simp; exact usize_max_gt_zero)
  rw [hp0, Std.bind_ok]
  exact prefix_counts_loop_spec instrs hn _ _ 0#usize (by rw [ep0]; simp) (by simp)

@[step] theorem new_pos_spec (pre : alloc.vec.Vec Usize) (t : Usize) :
    prog.new_pos pre t ⦃ _ => True ⦄ := by
  unfold prog.new_pos
  have hpl := vec_len_le pre
  by_cases h : t < alloc.vec.Vec.len pre
  · have h' : t.val < pre.val.length := by rw [usize_lt_len] at h; exact h
    simp only [h, ↓reduceIte]
    rw [index_ok _ _ h', WP.spec_ok]; trivial
  · have h' : pre.val.length ≤ t.val := by rw [usize_lt_len] at h; omega
    simp only [h, ↓reduceIte]
    by_cases hn : alloc.vec.Vec.len pre = 0#usize
    · simp [hn]
    · have hn' : 0 < pre.val.length := by
        have : (alloc.vec.Vec.len pre).val ≠ 0 := fun e => hn (UScalar.eq_of_val_eq (by simpa using e))
        simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at this
        omega
      simp only [hn, ↓reduceIte]
      obtain ⟨i, hi, ei⟩ := spec_ok_exists (UScalar.sub_spec (x := alloc.vec.Vec.len pre) (y := 1#usize)
        (by simp [alloc.vec.Vec.len]; omega))
      rw [hi, Std.bind_ok]
      have hi' : i.val < pre.val.length := by
        simp [alloc.vec.Vec.len] at ei; omega
      rw [index_ok _ _ hi', Std.bind_ok]
      obtain ⟨i2, hi2, ei2⟩ := spec_ok_exists (UScalar.sub_spec (x := t) (y := i) (by
        simp [alloc.vec.Vec.len] at ei; omega))
      rw [hi2, Std.bind_ok]
      simp only [lift, Std.bind_ok]
      cases hco : Usize.checked_add pre.val[i.val] i2 <;> simp

theorem remap_tbl_loop_spec (pre : alloc.vec.Vec Usize) (tbl : alloc.vec.Vec (Usize × Usize))
    (out : alloc.vec.Vec (Usize × Usize)) (i : Usize) (ho : out.val.length = i.val) :
    prog.remap_tbl_loop pre tbl out i ⦃ _ => True ⦄ := by
  have := vec_len_le tbl
  induction hm : tbl.val.length - i.val generalizing out i with
  | zero => rw [prog.remap_tbl_loop.eq_1]; tot
  | succ k ih => rw [prog.remap_tbl_loop.eq_1]; tot

@[step] theorem remap_tbl_spec (pre : alloc.vec.Vec Usize) (tbl : alloc.vec.Vec (Usize × Usize)) :
    prog.remap_tbl pre tbl ⦃ _ => True ⦄ := by
  unfold prog.remap_tbl
  exact remap_tbl_loop_spec _ _ _ _ (by simp)

@[step] theorem remap_instr_spec (pre : alloc.vec.Vec Usize) (i : bytecode.Instr) :
    prog.remap_instr pre i ⦃ _ => True ⦄ := by
  unfold prog.remap_instr
  cases i <;> tot2

theorem drop_nop_jumps_loop_spec (instrs : alloc.vec.Vec bytecode.Instr) (pre : alloc.vec.Vec Usize)
    (out : alloc.vec.Vec bytecode.Instr) (i : Usize) (ho : out.val.length ≤ i.val) :
    prog.drop_nop_jumps_loop instrs pre out i ⦃ _ => True ⦄ := by
  have := vec_len_le instrs
  induction hm : instrs.val.length - i.val generalizing out i with
  | zero => rw [prog.drop_nop_jumps_loop.eq_1]; tot
  | succ k ih => rw [prog.drop_nop_jumps_loop.eq_1]; tot3

theorem drop_nop_jumps_spec (cp : bytecode.CompiledProg) (hn : cp.instrs.val.length < Usize.max) :
    prog.drop_nop_jumps cp ⦃ _ => True ⦄ := by
  unfold prog.drop_nop_jumps
  obtain ⟨pre, hpre, -⟩ := spec_ok_exists (prefix_counts_spec cp.instrs hn)
  rw [hpre, Std.bind_ok]
  have := drop_nop_jumps_loop_spec cp.instrs pre (alloc.vec.Vec.new _) 0#usize (by simp)
  obtain ⟨o, ho, -⟩ := spec_ok_exists this
  rw [ho, Std.bind_ok, WP.spec_ok]; trivial

end KernelProofs
