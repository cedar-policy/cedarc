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
import CedarcProofs.Total.WellFormed
import CedarcProofs.Total.Clone
import CedarcProofs.Total.Wire
import CedarcProofs.Load

/-!
# Totality of the loader

`load.rs`: `lit_ref`, `act_tbl`, `keep_first`, `ext_p_instr`, `attr_hint_word`, `to_p_instr` and
`to_packed_prog_loop` return `ok` with no bound beyond the lengths of their arguments, except
`to_p_instr` on `IsType`, which calls `enc_name` (hypothesis `enc_name n = ok _`, from the size
of the name in the output). The seeding of the arena is in `Total/LoadSeed.lean`.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

macro "tot3" : tactic => `(tactic| (tot2 <;> (try scalar_tac)))

@[step] theorem lit_ref_spec (lit_refs : alloc.vec.Vec Std.U32) (l : Usize) :
    load.lit_ref lit_refs l ⦃ _ => True ⦄ := by
  unfold load.lit_ref
  by_cases h : l < alloc.vec.Vec.len lit_refs
  · have h' : l.val < lit_refs.val.length := by rw [usize_lt_len] at h; exact h
    simp only [h, ↓reduceIte]
    rw [index_ok _ _ h', WP.spec_ok]; trivial
  · simp [h]

theorem act_tbl_loop_spec (lit_refs : alloc.vec.Vec Std.U32) (tbl : alloc.vec.Vec (Usize × Usize))
    (out : alloc.vec.Vec (Std.U32 × Usize)) (i : Usize) (ho : out.val.length = i.val) :
    load.act_tbl_loop lit_refs tbl out i ⦃ _ => True ⦄ := by
  have := vec_len_le tbl
  induction hm : tbl.val.length - i.val generalizing out i with
  | zero => rw [load.act_tbl_loop.eq_1]; tot
  | succ k ih => rw [load.act_tbl_loop.eq_1]; tot

@[step] theorem act_tbl_spec (lit_refs : alloc.vec.Vec Std.U32) (tbl : alloc.vec.Vec (Usize × Usize)) :
    load.act_tbl lit_refs tbl ⦃ _ => True ⦄ := by
  unfold load.act_tbl
  exact act_tbl_loop_spec _ _ _ _ (by simp)

theorem eids_contain_loop_spec (eids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (e : alloc.vec.Vec Std.U8) (i : Usize) : lookup.eids_contain_loop eids e i ⦃ _ => True ⦄ := by
  loop_tot eids i lookup.eids_contain_loop.eq_1

@[step] theorem eids_contain_spec (eids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (e : alloc.vec.Vec Std.U8) : lookup.eids_contain eids e ⦃ _ => True ⦄ := by
  unfold lookup.eids_contain; exact eids_contain_loop_spec _ _ _

theorem keep_first_loop_spec (ks : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (seen : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    (i : Usize) (hs : seen.val.length ≤ i.val) (ho : out.val.length = i.val) :
    load.keep_first_loop ks seen out i ⦃ _ => True ⦄ := by
  have hks := vec_len_le ks
  induction hm : ks.val.length - i.val generalizing seen out i with
  | zero =>
    rw [load.keep_first_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ks := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    rw [load.keep_first_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ks := by rw [usize_lt_len]; omega
    have hlt' : i.val < ks.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    tot2

@[step] theorem keep_first_spec (ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    load.keep_first ks ⦃ _ => True ⦄ := by
  unfold load.keep_first
  exact keep_first_loop_spec _ _ _ _ (by simp) (by simp)

@[step] theorem clone_var_spec (v : types.RequestVar) : clone.clone_var v ⦃ r => r = v ⦄ := by
  rw [clone_var_total, WP.spec_ok]
@[step] theorem clone_pattern_spec (p : alloc.vec.Vec types.LikePatElem) :
    clone.clone_pattern p ⦃ r => r = p ⦄ := by
  rw [clone_pattern_total, WP.spec_ok]
@[step] theorem clone_error_spec (e : bytecode.Error) : clone.clone_error e ⦃ r => r = e ⦄ := by
  rw [clone_error_total, WP.spec_ok]

@[step] theorem num_kind_tag_spec (k : bytecode.NumKind) : load.num_kind_tag k ⦃ _ => True ⦄ := by
  unfold load.num_kind_tag; cases k <;> simp [arena.TAG_DEC, arena.TAG_DT, arena.TAG_DUR]

@[step] theorem attr_hint_word_spec (h : bytecode.AttrHint) : load.attr_hint_word h ⦃ _ => True ⦄ := by
  unfold load.attr_hint_word
  cases h <;> simp
  split <;> simp

@[step] theorem ext_p_instr_spec (o : bytecode.ExtOp) : load.ext_p_instr o ⦃ _ => True ⦄ := by
  unfold load.ext_p_instr; cases o <;> simp

theorem to_p_instr_spec (lit_refs : alloc.vec.Vec Std.U32) (i : bytecode.Instr)
    (h : ∀ n, i = bytecode.Instr.IsType n → ∃ r, arena.enc_name n = ok r) :
    load.to_p_instr lit_refs i ⦃ _ => True ⦄ := by
  unfold load.to_p_instr
  cases i with
  | IsType n =>
    obtain ⟨r, hr⟩ := h n rfl
    simp [hr]
  | _ => tot2

theorem to_packed_prog_loop_spec (v : alloc.vec.Vec bytecode.Instr) (lit_refs : alloc.vec.Vec Std.U32)
    (prog : alloc.vec.Vec bytecode.PInstr) (i : Usize) (hp : prog.val.length = i.val)
    (hh : ∀ j (hj : j < v.val.length) n, v.val[j] = bytecode.Instr.IsType n →
      ∃ r, arena.enc_name n = ok r) :
    load.to_packed_prog_loop v lit_refs prog i ⦃ _ => True ⦄ := by
  have hvl := vec_len_le v
  induction hm : v.val.length - i.val generalizing prog i with
  | zero =>
    rw [load.to_packed_prog_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    rw [load.to_packed_prog_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    have hlt' : i.val < v.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨p, hp', -⟩ := spec_ok_exists (to_p_instr_spec lit_refs v.val[i.val] (hh i.val hlt'))
    rw [hp', Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok prog p (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
    exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)

end CedarcProofs
