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
import CedarcProofs.TotalProg
import CedarcProofs.TotalArena
import CedarcProofs.TotalWire
import CedarcProofs.TotalClone
import CedarcProofs.TotalTables
import CedarcProofs.Assemble

/-!
# Totality of the jump table canonicalization

`assemble.rs`, the part of the assembler that sorts the table of a `jmpact`: `le64`, `words64`,
`key_view`, `nats_le`, `first_entries`, `entry_key`, `sort_tbl` and `canon_tbl`. Everything pushes
at most one item per item of its argument, except `uid_key`, which builds the bytes of a uid
key (its type name and its eid, with their lengths) and needs them to fit in a `Vec`; the
hypothesis `UidKeysOk` says so for the uid literals of the table.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

theorem le64_loop_tot (l : alloc.vec.Vec Std.U8) (off : Usize) (n : Std.U64) (k : Usize)
    (hk : k.val ≤ 8) (ho : off.val ≤ l.val.length) :
    assemble.le64_loop l off n k ⦃ _ => True ⦄ := by
  have := vec_len_le l
  clear le64_loop_tot
  induction hm : 8 - k.val generalizing n k with
  | zero => rw [assemble.le64_loop.eq_1]; tot3
  | succ m ih => rw [assemble.le64_loop.eq_1]; tot3

@[step] theorem le64_spec (l : alloc.vec.Vec Std.U8) (off : Usize) (ho : off.val ≤ l.val.length) :
    assemble.le64 l off ⦃ _ => True ⦄ := by
  unfold assemble.le64; exact le64_loop_tot l off _ _ (by simp) ho

theorem words64_loop_tot (l : alloc.vec.Vec Std.U8) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U64) (i : Usize), i.val ≤ l.val.length →
      out.val.length * 8 ≤ i.val → l.val.length - i.val ≤ n →
      assemble.words64_loop l out i ⦃ r => r.val.length * 8 ≤ l.val.length ⦄ := by
  have := vec_len_le l
  clear words64_loop_tot
  intro n
  induction n with
  | zero => intro out i hi ho hn; rw [assemble.words64_loop.eq_1]; tot3
  | succ n ih => intro out i hi ho hn; rw [assemble.words64_loop.eq_1]; tot3

@[step] theorem words64_spec (l : alloc.vec.Vec Std.U8) :
    assemble.words64 l ⦃ r => r.val.length * 8 ≤ l.val.length ⦄ := by
  unfold assemble.words64
  exact words64_loop_tot l l.val.length _ 0#usize (by simp) (by simp) (by simp)

theorem key_view_loop_tot (ws : alloc.vec.Vec Std.U64) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U64) (i : Usize), i.val ≤ ws.val.length →
      out.val.length + (ws.val.length - i.val) ≤ Usize.max → ws.val.length - i.val = n →
      assemble.key_view_loop out ws i ⦃ _ => True ⦄ := by
  have := vec_len_le ws
  clear key_view_loop_tot
  intro n
  induction n with
  | zero => intro out i hi ho hn; rw [assemble.key_view_loop.eq_1]; tot3
  | succ n ih => intro out i hi ho hn; rw [assemble.key_view_loop.eq_1]; tot3

@[step] theorem key_view_loop_step (out ws : alloc.vec.Vec Std.U64)
    (h : out.val.length + ws.val.length ≤ Usize.max) :
    assemble.key_view_loop out ws 0#usize ⦃ _ => True ⦄ :=
  key_view_loop_tot ws _ out 0#usize (by simp) (by simpa using h) rfl

theorem key_view_spec (l : alloc.vec.Vec Std.U8) : assemble.key_view l ⦃ _ => True ⦄ := by
  have hl := vec_len_le l
  have hm := usize_max_ge
  clear key_view_spec
  unfold assemble.key_view
  by_cases h8 : 8 ≤ l.val.length
  · simp only [h8, ↓reduceIte]; tot3
  · simp only [h8, ↓reduceIte]; tot3

theorem nats_le_loop_tot (a b : alloc.vec.Vec Std.U64) :
    ∀ (n : Nat) (i : Usize), a.val.length - i.val = n →
      assemble.nats_le_loop a b i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  clear nats_le_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [assemble.nats_le_loop.eq_1]; tot3
  | succ n ih =>
    intro i hn
    rw [assemble.nats_le_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    by_cases hb : i ≥ alloc.vec.Vec.len b
    · simp only [hb, ↓reduceIte, WP.spec_ok]
    · have hb' : i.val < b.val.length := by
        have : ¬ b.val.length ≤ i.val := fun h => hb (by simpa [alloc.vec.Vec.len] using h)
        omega
      simp only [hb, ↓reduceIte]
      rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ hb', Std.bind_ok]
      tot3

@[step] theorem nats_le_spec (a b : alloc.vec.Vec Std.U64) : assemble.nats_le a b ⦃ _ => True ⦄ := by
  unfold assemble.nats_le; exact nats_le_loop_tot a b _ 0#usize rfl

theorem clone_u64s_eq (xs : alloc.vec.Vec Std.U64) : assemble.clone_u64s xs = ok xs := by
  unfold assemble.clone_u64s
  exact clone_loop_total xs (fun x => ok x) (fun _ _ => rfl) (assemble.clone_u64s_loop xs)
    (fun out i => by rw [assemble.clone_u64s_loop.eq_1]; simp)

theorem clone_tbl_eq (xs : alloc.vec.Vec (Usize × Usize)) : assemble.clone_tbl xs = ok xs := by
  unfold assemble.clone_tbl
  exact clone_loop_total xs (fun x => ok x) (fun _ _ => rfl) (assemble.clone_tbl_loop xs)
    (fun out i => by rw [assemble.clone_tbl_loop.eq_1]; simp)


@[step] theorem entry_uid_spec (lits : alloc.vec.Vec bytecode.Lit) (e : Usize × Usize) :
    assemble.entry_uid lits e ⦃ r => ∀ u, r = some u →
      ∃ j, ∃ h : j < lits.val.length, lits.val[j] = bytecode.Lit.Uid u ⦄ := by
  unfold assemble.entry_uid
  obtain ⟨i, t⟩ := e
  show (if i < alloc.vec.Vec.len lits then _ else _) ⦃ _ ⦄
  by_cases h : i < alloc.vec.Vec.len lits
  · have h' : i.val < lits.val.length := by rw [usize_lt_len] at h; exact h
    simp only [h, ↓reduceIte]
    rw [index_ok _ _ h', Std.bind_ok]
    generalize hx : lits.val[i.val] = x
    cases x with
    | Str s => simp
    | Ip n => simp
    | Uid u =>
      simp only [WP.spec_ok, Option.some.injEq]
      intro u' hu; subst hu
      exact ⟨i.val, h', hx⟩
  · simp [h]

theorem uid_mem_loop_tot (u : types.Uid) (seen : alloc.vec.Vec types.Uid) :
    ∀ (n : Nat) (i : Usize), seen.val.length - i.val = n →
      assemble.uid_mem_loop u seen i ⦃ _ => True ⦄ := by
  have := vec_len_le seen
  clear uid_mem_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [assemble.uid_mem_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [assemble.uid_mem_loop.eq_1]; tot3

@[step] theorem uid_mem_spec (u : types.Uid) (seen : alloc.vec.Vec types.Uid) :
    assemble.uid_mem u seen ⦃ _ => True ⦄ := by
  unfold assemble.uid_mem; exact uid_mem_loop_tot u seen _ 0#usize rfl

@[step] theorem is_uid_entry_spec (lits : alloc.vec.Vec bytecode.Lit) (e : Usize × Usize) :
    assemble.is_uid_entry lits e ⦃ _ => True ⦄ := by
  unfold assemble.is_uid_entry
  obtain ⟨o, ho, -⟩ := spec_ok_exists (entry_uid_spec lits e)
  rw [ho, Std.bind_ok]; cases o <;> simp

theorem all_uids_loop_tot (lits : alloc.vec.Vec bytecode.Lit) (tbl : alloc.vec.Vec (Usize × Usize)) :
    ∀ (n : Nat) (i : Usize), tbl.val.length - i.val = n →
      assemble.all_uids_loop lits tbl i ⦃ _ => True ⦄ := by
  have := vec_len_le tbl
  clear all_uids_loop_tot
  intro n
  induction n with
  | zero => intro i hn; rw [assemble.all_uids_loop.eq_1]; tot3
  | succ n ih => intro i hn; rw [assemble.all_uids_loop.eq_1]; tot3

@[step] theorem all_uids_spec (lits : alloc.vec.Vec bytecode.Lit) (tbl : alloc.vec.Vec (Usize × Usize)) :
    assemble.all_uids lits tbl ⦃ _ => True ⦄ := by
  unfold assemble.all_uids; exact all_uids_loop_tot lits tbl _ 0#usize rfl

@[step] theorem first_entry_spec (lits : alloc.vec.Vec bytecode.Lit) (seen : alloc.vec.Vec types.Uid)
    (out : alloc.vec.Vec (Usize × Usize)) (e : Usize × Usize)
    (hs : seen.val.length < Usize.max) (ho : out.val.length < Usize.max) :
    assemble.first_entry lits seen out e ⦃ r => r.1.val.length ≤ seen.val.length + 1 ∧
      r.2.val.length ≤ out.val.length + 1 ∧ (r.1.val.length = seen.val.length + 1 → r.2.val.length = out.val.length + 1) ⦄ := by
  unfold assemble.first_entry
  obtain ⟨o, ho', -⟩ := spec_ok_exists (entry_uid_spec lits e)
  rw [ho', Std.bind_ok]
  cases o with
  | none =>
    obtain ⟨o1, h1, e1⟩ := push_ok out e ho
    simp [h1, e1]
  | some u =>
    dsimp only
    obtain ⟨b, hb, -⟩ := spec_ok_exists (uid_mem_spec u seen)
    rw [hb, Std.bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clone_uid_total, Std.bind_ok]
      obtain ⟨s1, h1, e1⟩ := push_ok seen u hs
      obtain ⟨o1, h2, e2⟩ := push_ok out e ho
      simp [h1, h2, e1, e2]
    · simp

theorem first_entries_loop_tot (lits : alloc.vec.Vec bytecode.Lit) (es : alloc.vec.Vec (Usize × Usize)) :
    ∀ (n : Nat) (seen : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec (Usize × Usize)) (i : Usize),
      es.val.length - i.val = n → seen.val.length ≤ i.val → out.val.length ≤ i.val →
      assemble.first_entries_loop lits es seen out i ⦃ _ => True ⦄ := by
  have := vec_len_le es
  clear first_entries_loop_tot
  intro n
  induction n with
  | zero => intro seen out i hn hs ho; rw [assemble.first_entries_loop.eq_1]; tot3
  | succ n ih =>
    intro seen out i hn hs ho
    rw [assemble.first_entries_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len es := by rw [usize_lt_len]; omega
    have hlt' : i.val < es.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨⟨s1, o1⟩, h1, e1⟩ := spec_ok_exists (first_entry_spec lits seen out es.val[i.val]
      (by omega) (by omega))
    simp only at e1
    simp only [h1, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    show (do let i2 ← i + 1#usize; assemble.first_entries_loop lits es s1 o1 i2) ⦃ _ ⦄
    rw [hi1, Std.bind_ok]
    exact ih s1 o1 i1 (by omega) (by omega) (by omega)

@[step] theorem first_entries_spec (lits : alloc.vec.Vec bytecode.Lit) (es : alloc.vec.Vec (Usize × Usize)) :
    assemble.first_entries lits es ⦃ _ => True ⦄ := by
  unfold assemble.first_entries
  exact first_entries_loop_tot lits es _ _ _ 0#usize rfl (by simp) (by simp)

theorem uid_key_spec (u : types.Uid) (tb : alloc.vec.Vec Std.U8) (htb : arena.enc_name u.ty = ok tb)
    (hb : tb.val.length + u.eid.val.length + 8 ≤ Usize.max) :
    assemble.uid_key u ⦃ _ => True ⦄ := by
  have h1 := vec_len_le tb
  have h2 := vec_len_le u.eid
  clear uid_key_spec
  unfold assemble.uid_key
  rw [htb, Std.bind_ok]
  tot3

/-- The key of every uid literal fits in a `Vec`. -/
def UidKeysOk (lits : alloc.vec.Vec bytecode.Lit) : Prop :=
  ∀ j (h : j < lits.val.length) u, lits.val[j] = bytecode.Lit.Uid u →
    ∃ r, assemble.uid_key u = ok r

theorem entry_key_spec (lits : alloc.vec.Vec bytecode.Lit) (e : Usize × Usize)
    (hk : UidKeysOk lits) : assemble.entry_key lits e ⦃ _ => True ⦄ := by
  unfold assemble.entry_key
  obtain ⟨o, ho, hpost⟩ := spec_ok_exists (entry_uid_spec lits e)
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some u =>
    obtain ⟨j, hj, hu⟩ := hpost u rfl
    obtain ⟨r, hr⟩ := hk j hj u hu
    simp only [hr, WP.spec_ok]

theorem sort_tbl_loop0_tot (lits : alloc.vec.Vec bytecode.Lit) (fe : alloc.vec.Vec (Usize × Usize))
    (hk : UidKeysOk lits) :
    ∀ (n : Nat) (keyed : alloc.vec.Vec (alloc.vec.Vec Std.U64 × (Usize × Usize))) (i : Usize),
      fe.val.length - i.val = n → keyed.val.length ≤ i.val →
      assemble.sort_tbl_loop0 lits fe keyed i ⦃ _ => True ⦄ := by
  have := vec_len_le fe
  clear sort_tbl_loop0_tot
  intro n
  induction n with
  | zero => intro keyed i hn ho; rw [assemble.sort_tbl_loop0.eq_1]; tot3
  | succ n ih =>
    intro keyed i hn ho
    rw [assemble.sort_tbl_loop0.eq_1]
    have hlt : i < alloc.vec.Vec.len fe := by rw [usize_lt_len]; omega
    have hlt' : i.val < fe.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (entry_key_spec lits fe.val[i.val] hk)
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (key_view_spec v)
    rw [hv, Std.bind_ok, hv1, Std.bind_ok]
    obtain ⟨k1, hk1, ek1⟩ := push_ok keyed (v1, fe.val[i.val]) (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hk1, Std.bind_ok, hi1, Std.bind_ok]
    exact ih k1 i1 (by omega) (by rw [ek1]; simp; omega)

theorem sort_tbl_loop1_tot (sorted : alloc.vec.Vec (alloc.vec.Vec Std.U64 × (Usize × Usize))) :
    ∀ (n : Nat) (out : alloc.vec.Vec (Usize × Usize)) (j : Usize),
      sorted.val.length - j.val = n → out.val.length ≤ j.val →
      assemble.sort_tbl_loop1 sorted out j ⦃ _ => True ⦄ := by
  have := vec_len_le sorted
  clear sort_tbl_loop1_tot
  intro n
  induction n with
  | zero => intro out j hn ho; rw [assemble.sort_tbl_loop1.eq_1]; tot3
  | succ n ih =>
    intro out j hn ho
    rw [assemble.sort_tbl_loop1.eq_1]
    have hlt : j < alloc.vec.Vec.len sorted := by rw [usize_lt_len]; omega
    have hlt' : j.val < sorted.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    generalize sorted.val[j.val] = x
    obtain ⟨k, p⟩ := x
    show (do
      let out1 ← out.push p
      let j1 ← j + 1#usize
      assemble.sort_tbl_loop1 sorted out1 j1) ⦃ _ ⦄
    obtain ⟨o1, ho1, eo1⟩ := push_ok out p (by omega)
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    rw [ho1, Std.bind_ok, hj1, Std.bind_ok]
    exact ih o1 j1 (by omega) (by rw [eo1]; simp; omega)

theorem key_le_spec_le (x y : alloc.vec.Vec Std.U64 × (Usize × Usize)) :
    assemble.KeyLe.Insts.Cedarc_kernelSortLePairVecU64PairUsizeUsize.le () x y ⦃ _ => True ⦄ := by
  obtain ⟨v, p⟩ := x
  obtain ⟨v1, p1⟩ := y
  show (assemble.nats_le v v1) ⦃ _ ⦄
  exact nats_le_spec v v1

theorem key_le_spec_dup (x : alloc.vec.Vec Std.U64 × (Usize × Usize)) :
    assemble.KeyLe.Insts.Cedarc_kernelSortLePairVecU64PairUsizeUsize.dup () x ⦃ _ => True ⦄ := by
  obtain ⟨v, p⟩ := x
  show (do let v1 ← assemble.clone_u64s v; ok (v1, p)) ⦃ _ ⦄
  rw [clone_u64s_eq, Std.bind_ok, WP.spec_ok]; trivial

theorem sort_tbl_spec (lits : alloc.vec.Vec bytecode.Lit) (tbl : alloc.vec.Vec (Usize × Usize))
    (hk : UidKeysOk lits) : assemble.sort_tbl lits tbl ⦃ _ => True ⦄ := by
  unfold assemble.sort_tbl
  obtain ⟨fe, hfe, -⟩ := spec_ok_exists (first_entries_spec lits tbl)
  rw [hfe, Std.bind_ok]
  obtain ⟨keyed, hkeyed, -⟩ := spec_ok_exists
    (sort_tbl_loop0_tot lits fe hk _ (alloc.vec.Vec.new _) 0#usize rfl (by simp))
  rw [hkeyed, Std.bind_ok]
  obtain ⟨sorted, hsorted, esorted⟩ := spec_ok_exists
    (merge_sort_total assemble.KeyLe.Insts.Cedarc_kernelSortLePairVecU64PairUsizeUsize ()
      key_le_spec_le key_le_spec_dup keyed)
  rw [hsorted, Std.bind_ok]
  exact sort_tbl_loop1_tot sorted _ (alloc.vec.Vec.new _) 0#usize rfl (by simp)

theorem canon_tbl_spec (lits : alloc.vec.Vec bytecode.Lit) (tbl : alloc.vec.Vec (Usize × Usize))
    (hk : UidKeysOk lits) : assemble.canon_tbl lits tbl ⦃ _ => True ⦄ := by
  unfold assemble.canon_tbl
  obtain ⟨b, hb, -⟩ := spec_ok_exists (all_uids_spec lits tbl)
  rw [hb, Std.bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [clone_tbl_eq, WP.spec_ok]; trivial
  · simp only [↓reduceIte]
    exact sort_tbl_spec lits tbl hk

end CedarcProofs
