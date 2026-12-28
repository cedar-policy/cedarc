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
import CedarcProofs.Complete.Defs
import CedarcProofs.Total.Assemble
import CedarcProofs.Total.Eq
import CedarcProofs.Total.Walk
import CedarcProofs.Complete.Encoder.Wire
import CedarcSpec.Thm.Program.Assemble

/-!
# Completeness of the assembler: measures and helpers

The measures on the Lean IR code and literal tables that bound the vectors of the assembler
(`assemble.rs`), and the completeness of its non-recursive helpers: `intern_lit_a`,
`intern_uids`, `tbl_of`, `add_nat`, `set_instr` and `canon_tbl`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff internLitL_spec)

namespace CedarcProofs

/-- Returns the number of uids of the `uidIn` nodes of `c`: a bound on the length of every
    table of a `jmpAct` that `asmX` builds for `c`. -/
def uidCount : Code → Nat
  | .uidIn _ us t e => us.length + uidCount t + uidCount e
  | .typeIs _ _ t e => uidCount t + uidCount e
  | .cond t e => uidCount t + uidCount e
  | .seq t e => uidCount t + uidCount e
  | .handle t e => uidCount t + uidCount e
  | .guard _ t => uidCount t
  | _ => 0

/-- Returns the maximum of `MC m` over the expressions `m` of the `expr` and `guard` nodes of
    `c`, and 0 when `c` has none. -/
def exprMax (MC : Merged.MTypedExpr → Nat) : Code → Nat
  | .expr m => MC m
  | .uidIn _ _ t e => max (exprMax MC t) (exprMax MC e)
  | .typeIs _ _ t e => max (exprMax MC t) (exprMax MC e)
  | .cond t e => max (exprMax MC t) (exprMax MC e)
  | .seq t e => max (exprMax MC t) (exprMax MC e)
  | .handle t e => max (exprMax MC t) (exprMax MC e)
  | .guard m t => max (MC m) (exprMax MC t)
  | _ => 0

/-- Returns the size of the key of a uid literal (`uid_key`): its type name (`encName`) and its
    eid, each with its 4-byte length; 0 for a literal that is not a uid. -/
def litKeySize : Cedarx.Lit → Nat
  | .uid u => (Cedarx.Packed.encName u.ty).toUTF8.size + u.eid.toUTF8.size + 8
  | _ => 0

/-- Returns the maximum size of the key of a uid literal of `L`, and 0 when `L` has none. -/
def keyMax (L : Array Cedarx.Lit) : Nat := (L.toList.map litKeySize).foldr max 0

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simp only [List.foldr_cons]; exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem keyMax_mem {L : Array Cedarx.Lit} {l : Cedarx.Lit} (h : l ∈ L.toList) :
    litKeySize l ≤ keyMax L :=
  le_foldr_max (List.mem_map.mpr ⟨l, h, rfl⟩)

theorem keyMax_prefix {L L' : Array Cedarx.Lit} (h : L.toList <+: L'.toList) : keyMax L ≤ keyMax L' := by
  unfold keyMax
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.map_append, List.foldr_append]
  generalize (t.map litKeySize).foldr max 0 = k
  generalize L.toList.map litKeySize = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; omega

theorem prefix_size {L L' : Array Cedarx.Lit} (h : L.toList <+: L'.toList) : L.size ≤ L'.size := by
  have := h.length_le; simpa using this

theorem rstr_len {v : alloc.vec.Vec Std.U8} {s : String} (h : RStr v s) : v.val.length = s.toUTF8.size := by
  have := congrArg List.length h
  simp only [List.length_map] at this
  rw [this]; simp

/-- The uid keys of the Rust literals related to a prefix of `L` fit when the keys of `L` fit. -/
theorem uid_keys_ok {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' L : Array Cedarx.Lit}
    (hl : RLits lits lits') (hp : lits'.toList <+: L.toList) (hk : keyMax L ≤ Usize.max) :
    UidKeysOk lits := by
  intro j hj u hu
  have hlen := hl.length_eq
  have hr := hl.get hj (by simp at hlen ⊢; omega)
  simp only [List.get_eq_getElem] at hr
  rw [hu] at hr
  generalize hx : lits'.toList[j]'(by simp at hlen ⊢; omega) = x at hr
  cases x <;> simp only [RLit] at hr
  rename_i u'
  have hmem : Cedarx.Lit.uid u' ∈ L.toList := by
    rw [← hx]; exact hp.subset (List.getElem_mem _)
  have hks := Nat.le_trans (keyMax_mem hmem) hk
  simp only [litKeySize] at hks
  obtain ⟨tb, htb⟩ := enc_name_total hr.1 (by omega)
  have etb := rstr_len (enc_name_rel hr.1 htb)
  have eid := rstr_len hr.2
  obtain ⟨k, hk', -⟩ := spec_ok_exists (uid_key_spec u tb htb (by omega))
  exact ⟨k, hk'⟩

/-- `add_nat a b` returns `Ok (a + b)` when the sum fits. -/
theorem add_nat_fwd (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ n : Usize, cedarc_kernel.compiler.add_nat a b = ok (.Ok n) ∧ n.val = a.val + b.val := by
  unfold cedarc_kernel.compiler.add_nat
  have := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b with
  | none => simp [hc] at this; omega
  | some n => simp only [hc] at this; exact ⟨n, by simp [lift], this.2.1⟩

/-- `set_instr out p i` returns `Ok` when `p` is an index of `out`. -/
theorem set_instr_fwd (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (p : Usize)
    (i : cedarc_kernel.bytecode.Instr) (h : p.val < out.val.length) :
    ∃ r, cedarc_kernel.compiler.set_instr out p i = ok (.Ok r) := by
  unfold cedarc_kernel.compiler.set_instr
  have hp : p < alloc.vec.Vec.len out := by rw [usize_lt_len]; exact h
  simp only [hp, ↓reduceIte]
  obtain ⟨back, hb, -⟩ := index_mut_ok out p h
  rw [hb, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem push_instr_fwd (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (i : cedarc_kernel.bytecode.Instr) (h : out.val.length < Usize.max) :
    ∃ r, cedarc_kernel.compiler.push_instr out i = ok r ∧ r.val = out.val ++ [i] := by
  unfold cedarc_kernel.compiler.push_instr
  exact push_ok out i h

theorem find_lit_loop_tot (lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit)
    (l : cedarc_kernel.bytecode.Lit) (i : Usize) :
    cedarc_kernel.compiler.find_lit_loop lits l i ⦃ _ => True ⦄ := by
  loop_tot lits i cedarc_kernel.compiler.find_lit_loop.eq_1

/-- `intern_lit_a lits l` returns when the related Lean table has fewer than `Usize.max`
    literals. -/
theorem intern_lit_a_fwd {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') (hs : lits'.size < Usize.max) (l : cedarc_kernel.bytecode.Lit) :
    ∃ r, cedarc_kernel.compiler.intern_lit_a lits l = ok r := by
  have hlen : lits.val.length = lits'.size := by simpa using hl.length_eq
  unfold cedarc_kernel.compiler.intern_lit_a cedarc_kernel.compiler.intern_lit
    cedarc_kernel.compiler.find_lit
  obtain ⟨o, ho, -⟩ := spec_ok_exists (find_lit_loop_tot lits l 0#usize)
  simp only [ho, Std.bind_ok]
  cases o with
  | none =>
    obtain ⟨w, hw, -⟩ := push_ok lits l (by omega)
    simp only [hw, Std.bind_ok]
    exact ⟨_, rfl⟩
  | some i => simp only [Std.bind_ok]; exact ⟨_, rfl⟩

/-- `intern_uids lits us` returns when the Lean `internUids` of the related table and uids
    returns a table of fewer than `Usize.max` literals. -/
theorem intern_uids_fwd {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : RLits lits lits') {us : alloc.vec.Vec cedarc_kernel.types.Uid} {us' : List EntityUID}
    (hu : List.Forall₂ RUid us.val us') (hs : (internUids lits' us').1.size < Usize.max) :
    ∃ r, cedarc_kernel.assemble.intern_uids lits us = ok r := by
  have hlen := hu.length_eq
  have : ∀ m (lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit) (L : Array Cedarx.Lit)
      (rs : alloc.vec.Vec Usize) (i : Usize), us.val.length - i.val = m → RLits lits L →
      rs.val.length ≤ i.val → (internUids L (us'.drop i.val)).1.size < Usize.max →
      ∃ r, cedarc_kernel.assemble.intern_uids_loop us lits rs i = ok r := by
    intro m
    induction m with
    | zero =>
      intro lits L rs i hm hl hrs hs
      rw [cedarc_kernel.assemble.intern_uids_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len us := by rw [usize_lt_len]; omega
      simp [this]
    | succ m ih =>
      intro lits L rs i hm hl hrs hs
      rw [cedarc_kernel.assemble.intern_uids_loop.eq_1]
      have hi : i < alloc.vec.Vec.len us := by rw [usize_lt_len]; omega
      have hi' : i.val < us.val.length := by omega
      simp only [hi, ↓reduceIte, index_ok _ _ hi', Std.bind_ok, clone_uid_total]
      rw [List.drop_eq_getElem_cons (by omega)] at hs
      simp only [internUids] at hs
      have hp := (internUids_spec (us'.drop (i.val + 1))
        (lits := (internLitA L (.uid us'[i.val])).1) rfl).1
      have hp2 := (internLitL_spec (lits := L) (l := .uid us'[i.val])
        (lits' := (internLitA L (.uid us'[i.val])).1) (r := (internLitA L (.uid us'[i.val])).2) rfl).2
      have hsz := prefix_size (hp2.trans hp)
      obtain ⟨⟨l1, k⟩, hk⟩ := intern_lit_a_fwd hl (by omega) (.Uid us.val[i.val])
      have hr := hu.get hi' (by omega)
      simp only [List.get_eq_getElem] at hr
      obtain ⟨e1, -⟩ := intern_lit_a_rel hl (l' := .uid us'[i.val]) (by exact hr) hk
      rw [hk, Std.bind_ok]
      apply push_bind_ex rs k (by have := vec_len_le us; omega)
      intro rs1 ers1
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by have := vec_len_le us; omega)
      rw [hi2, Std.bind_ok]
      exact ih l1 _ rs1 i2 (by omega) e1 (by rw [ers1]; omega) (by rw [ei2]; exact hs)
  unfold cedarc_kernel.assemble.intern_uids
  exact this _ lits lits' _ 0#usize rfl hl (by simp) (by simpa using hs)

/-- `tbl_of ur b et` returns when the two vectors fit together in a `Vec`. -/
theorem tbl_of_fwd (ur : alloc.vec.Vec Usize) (b : Usize) (et : alloc.vec.Vec (Usize × Usize))
    (h : ur.val.length + et.val.length ≤ Usize.max) :
    ∃ r, cedarc_kernel.assemble.tbl_of ur b et = ok r := by
  unfold cedarc_kernel.assemble.tbl_of
  have h0 : ∀ m (out : alloc.vec.Vec (Usize × Usize)) (i : Usize), ur.val.length - i.val = m →
      out.val.length ≤ i.val → i.val ≤ ur.val.length →
      ∃ r, cedarc_kernel.assemble.tbl_of_loop0 ur b out i = ok r ∧
        r.val.length ≤ ur.val.length := by
    intro m
    induction m with
    | zero =>
      intro out i hm ho hi
      rw [cedarc_kernel.assemble.tbl_of_loop0.eq_1]
      have : ¬ i < alloc.vec.Vec.len ur := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]; exact ⟨out, rfl, by omega⟩
    | succ m ih =>
      intro out i hm ho hi
      rw [cedarc_kernel.assemble.tbl_of_loop0.eq_1]
      have hi1 : i < alloc.vec.Vec.len ur := by rw [usize_lt_len]; omega
      have hi' : i.val < ur.val.length := by omega
      simp only [hi1, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
      have := vec_len_le ur
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (ur.val[i.val], b) (by omega)
      rw [ho1, Std.bind_ok]
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      rw [hi2, Std.bind_ok]
      exact ih o1 i2 (by omega) (by rw [eo1]; simp; omega) (by omega)
  obtain ⟨o, ho, eo⟩ := h0 _ (alloc.vec.Vec.new _) 0#usize rfl (by simp) (by simp)
  rw [ho, Std.bind_ok]
  have h1 : ∀ m (out : alloc.vec.Vec (Usize × Usize)) (j : Usize), et.val.length - j.val = m →
      out.val.length + (et.val.length - j.val) ≤ Usize.max →
      ∃ r, cedarc_kernel.assemble.tbl_of_loop1 et out j = ok r := by
    intro m
    induction m with
    | zero =>
      intro out j hm ho
      rw [cedarc_kernel.assemble.tbl_of_loop1.eq_1]
      have : ¬ j < alloc.vec.Vec.len et := by rw [usize_lt_len]; omega
      simp [this]
    | succ m ih =>
      intro out j hm ho
      rw [cedarc_kernel.assemble.tbl_of_loop1.eq_1]
      have hj1 : j < alloc.vec.Vec.len et := by rw [usize_lt_len]; omega
      have hj' : j.val < et.val.length := by omega
      simp only [hj1, ↓reduceIte, index_ok _ _ hj', Std.bind_ok]
      have := vec_len_le et
      obtain ⟨o1, ho1, eo1⟩ := push_ok out et.val[j.val] (by omega)
      rw [ho1, Std.bind_ok]
      obtain ⟨j2, hj2, ej2⟩ := add1_ok j (by omega)
      rw [hj2, Std.bind_ok]
      exact ih o1 j2 (by omega) (by rw [eo1]; simp; omega)
  exact h1 _ o 0#usize rfl (by simp; omega)

/-- The table of `asmX` has at most `uidCount c` entries. -/
theorem asmX_tbl_le : ∀ (c : Code) {lits : Array Cedarx.Lit} {b : Nat} {q},
    asmX lits b c = .ok q → q.2.1.length ≤ uidCount c
  | .expr m, lits, b, q, h => by
    simp only [asmX] at h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; simp [uidCount]
  | .actionEq _, _, _, q, h => by
    simp only [asmX, Except.ok.injEq] at h; subst h; simp [uidCount]
  | .uidIn v us t e, lits, b, q, h => by
    simp only [asmX] at h
    obtain ⟨⟨l1, tt, td, tb⟩, h1, h⟩ := except_bind_ok_iff.1 h
    have hrs := (internUids_spec us (lits := lits) rfl).2.length_eq
    split at h
    · obtain ⟨⟨l2, et, ed, eb⟩, h2, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      have := asmX_tbl_le e h2
      simp only [List.length_append, List.length_map, uidCount] at this ⊢
      omega
    · obtain ⟨⟨l2, et, ed, eb⟩, h2, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      simp only [List.length_map, uidCount]
      omega
  | .typeIs _ _ t e, _, _, q, h => by
    simp only [asmX] at h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; simp
  | .guard _ t, _, _, q, h => by
    simp only [asmX] at h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; simp
  | .lit _, _, _, q, h | .pick _, _, _, q, h | .setRes _, _, _, q, h | .setErr _, _, _, q, h
  | .halt, _, _, q, h | .skip, _, _, q, h => by
    simp only [asmX, Except.ok.injEq] at h; subst h; simp
  | .seq x y, _, _, q, h => by
    simp only [asmX] at h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; simp
  | .cond t e, _, _, q, h => by
    simp only [asmX] at h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; simp
  | .handle x y, _, _, q, h => by
    simp only [asmX] at h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; simp

end CedarcProofs
