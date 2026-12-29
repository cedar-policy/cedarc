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
import CedarcProofs.TotalTypingBound
import CedarcProofs.Total.Clone
import CedarcProofs.Total.WellFormed
import CedarcProofs.Total.SchemaWrite
import CedarcProofs.Template
import CedarcProofs.Subst
import CedarcSpec.Exec.Limits
import CedarcSpec.Thm.Template.Compile

/-!
# The limits on the input of `cedarc --policies` (`kernel/src/limits.rs`)

Every function of `limits.rs` returns `ok` on every argument, with no size hypothesis: each
addition is capped (`add_cap`), each loop runs once over a vector, and the recursion over
expressions and types terminates. On related arguments, each function returns the Lean size
capped at `inputSizeMax + 1` (`K`): for every Rust input `inp` and schema `s` related to the
Lean `inp'` and `s'`,

    input_size inp s ⦃ r => r.val = min (inputSize inp' s') (inputSizeMax + 1) ⦄   (input_size_spec)
    env_count s ⦃ r => r.val = min (environmentCount s') (environmentsMax + 1) ⦄   (env_count_spec)

so the Rust check `input_size inp s > INPUT_SIZE_MAX` holds exactly when
`inputSize inp' s' > inputSizeMax` (`input_size_gt_iff`), and likewise for the environments
(`env_count_gt_iff`).

A loop that adds a capped value per element is proved once (`cap_loop`): if each iteration
replaces the accumulator `n` by `min (n + y_i) K`, the loop returns `min (b + Σ y_i) K`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs
open cedarc_kernel

set_option maxRecDepth 8000

/-- The cap of the sizes, `inputSizeMax + 1`. -/
@[irreducible] def capK : Nat := Cedarc.Limits.inputSizeMax + 1

/-- The cap of the number of environments, `environmentsMax + 1`. -/
@[irreducible] def capE : Nat := Cedarc.Limits.environmentsMax + 1

theorem capK_eq : capK = Cedarc.Limits.inputSizeMax + 1 := by unfold capK; rfl

theorem capE_eq : capE = Cedarc.Limits.environmentsMax + 1 := by unfold capE; rfl

theorem capK_ge : 40 ≤ capK := by rw [capK_eq]; unfold Cedarc.Limits.inputSizeMax; omega

theorem input_size_max_val : limits.INPUT_SIZE_MAX.val = Cedarc.Limits.inputSizeMax := by
  simp [limits.INPUT_SIZE_MAX, Cedarc.Limits.inputSizeMax]

theorem environments_max_val : limits.ENVIRONMENTS_MAX.val = Cedarc.Limits.environmentsMax := by
  simp [limits.ENVIRONMENTS_MAX, Cedarc.Limits.environmentsMax]

theorem max_depth_val : schema_check.MAX_DEPTH.val = Cedarc.Schema.maxDepth := by
  simp [schema_check.MAX_DEPTH, Cedarc.Schema.maxDepth]

/-- The values of the `usize` literals of `limits.rs`. -/
theorem u1 : (1#usize).val = 1 := rfl
theorem u2 : (2#usize).val = 2 := rfl
theorem u3 : (3#usize).val = 3 := rfl
theorem u4 : (4#usize).val = 4 := rfl
theorem u5 : (5#usize).val = 5 := rfl
theorem u8 : (8#usize).val = 8 := rfl
theorem u9 : (9#usize).val = 9 := rfl
theorem u10 : (10#usize).val = 10 := rfl
theorem u14 : (14#usize).val = 14 := rfl
theorem u17 : (17#usize).val = 17 := rfl
theorem u20 : (20#usize).val = 20 := rfl

/-! ### Capped addition and capped loops -/

theorem add_cap_spec (a b c : Usize) (hc : c.val < Usize.max) :
    limits.add_cap a b c ⦃ r => r.val = min (a.val + b.val) (c.val + 1) ⦄ := by
  unfold limits.add_cap
  by_cases h1 : c.val < a.val
  · have : a > c := by simp [GT.gt, UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte]
    obtain ⟨r, hr, er⟩ := add1_ok c hc
    rw [hr, WP.spec_ok]; omega
  · have : ¬ a > c := by simp [GT.gt, UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte]
    obtain ⟨d, hd, ed⟩ := spec_ok_exists (UScalar.sub_spec (x := c) (y := a) (by scalar_tac))
    rw [hd, Std.bind_ok]
    by_cases h2 : d.val < b.val
    · have : b > d := by simp [GT.gt, UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte]
      obtain ⟨r, hr, er⟩ := add1_ok c hc
      rw [hr, WP.spec_ok]; omega
    · have : ¬ b > d := by simp [GT.gt, UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte]
      obtain ⟨r, hr, er⟩ := spec_ok_exists (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
      rw [hr, WP.spec_ok]; omega

theorem add_cap_K (a b : Usize) :
    limits.add_cap a b limits.INPUT_SIZE_MAX ⦃ r => r.val = min (a.val + b.val) capK ⦄ := by
  have := add_cap_spec a b limits.INPUT_SIZE_MAX (by rw [input_size_max_val]; unfold Cedarc.Limits.inputSizeMax; scalar_tac)
  rwa [input_size_max_val, ← capK_eq] at this

theorem add_cap_E (a b : Usize) :
    limits.add_cap a b limits.ENVIRONMENTS_MAX ⦃ r => r.val = min (a.val + b.val) capE ⦄ := by
  have := add_cap_spec a b limits.ENVIRONMENTS_MAX (by rw [environments_max_val]; unfold Cedarc.Limits.environmentsMax; scalar_tac)
  rwa [environments_max_val, ← capE_eq] at this

/-- `add_cap` of two capped values is the capped sum. -/
theorem add_cap_ok {a b : Usize} {x y : Nat} (ha : a.val = min x capK) (hb : b.val = min y capK) :
    ∃ r, limits.add_cap a b limits.INPUT_SIZE_MAX = ok r ∧ r.val = min (x + y) capK := by
  obtain ⟨r, hr, er⟩ := spec_ok_exists (add_cap_K a b)
  exact ⟨r, hr, by rw [er, ha, hb]; omega⟩

theorem minK_add_left (a b K : Nat) : min (min a K + b) K = min (a + b) K := by omega

theorem minK_add_right (a b K : Nat) : min (a + min b K) K = min (a + b) K := by omega

/-- A loop that replaces the accumulator `n` by `min (n + ys[i]) K` at the iteration `i`
    returns `c m` with `m = min (b + ys.sum) K`, from an accumulator `min (b + Σ_{k<i} ys[k]) K`. -/
theorem cap_loop {α : Type} {L : Usize → Usize → Aeneas.Std.Result α} (c : Usize → α) (ys : List Nat)
    (K b : Nat)
    (hstep : ∀ n i (h : i.val < ys.length), ∃ n' i', L n i = L n' i' ∧
      n'.val = min (n.val + ys[i.val]) K ∧ i'.val = i.val + 1)
    (hdone : ∀ n i, ys.length ≤ i.val → L n i = ok (c n)) :
    ∀ n i, i.val ≤ ys.length → n.val = min (b + (ys.take i.val).sum) K →
      L n i ⦃ r => ∃ m, r = c m ∧ m.val = min (b + ys.sum) K ⦄ := by
  intro n i hi hn
  induction hm : ys.length - i.val generalizing n i with
  | zero =>
    rw [hdone n i (by omega), WP.spec_ok]
    refine ⟨n, rfl, ?_⟩
    rw [hn, List.take_of_length_le (by omega)]
  | succ m ih =>
    have hlt : i.val < ys.length := by omega
    obtain ⟨n', i', e, en, ei⟩ := hstep n i hlt
    rw [e]
    refine ih n' i' (by omega) ?_ (by omega)
    rw [en, hn, ei, List.sum_take_succ _ _ hlt]
    omega

/-- `cap_loop` for a loop that returns its accumulator, run from `0` and `0#usize`. -/
theorem cap_loop0 {L : Usize → Usize → Aeneas.Std.Result Usize} (ys : List Nat) (K b : Nat) (n0 : Usize)
    (hn0 : n0.val = min b K)
    (hstep : ∀ n i (h : i.val < ys.length), ∃ n' i', L n i = L n' i' ∧
      n'.val = min (n.val + ys[i.val]) K ∧ i'.val = i.val + 1)
    (hdone : ∀ n i, ys.length ≤ i.val → L n i = ok n) :
    L n0 0#usize ⦃ r => r.val = min (b + ys.sum) K ⦄ := by
  refine WP.spec_mono (cap_loop id ys K b hstep hdone n0 0#usize (by simp) (by simp [hn0])) ?_
  rintro r ⟨m, rfl, hm⟩; exact hm

/-- The step of a capped loop: when the iteration computes the capped value `v` of the element
    and adds it with `add_cap`. -/
theorem cap_step {n v : Usize} {y : Nat} (hv : v.val = min y capK) :
    ∃ n', limits.add_cap n v limits.INPUT_SIZE_MAX = ok n' ∧ n'.val = min (n.val + y) capK := by
  obtain ⟨r, hr, er⟩ := spec_ok_exists (add_cap_K n v)
  exact ⟨r, hr, by rw [er, hv]; omega⟩

theorem rstr_length {v : alloc.vec.Vec Std.U8} {s : String} (h : RStr v s) :
    v.val.length = s.toUTF8.size := by
  have := congrArg List.length h
  simp only [List.length_map] at this
  rw [this, size_eq_length]

theorem ok_of_eq {α} {x : α} {p : α → Prop} (h : p x) : (ok x : Aeneas.Std.Result α) ⦃ p ⦄ := by
  rw [WP.spec_ok]; exact h

/-! ### Names and uids -/

/-- The length of `escB l`: 2 for each byte `:` and 1 for each other byte. -/
theorem escB_length : ∀ (l : List UInt8),
    (escB l).length = (l.map fun x => if x = 58 then 2 else 1).sum
  | [] => rfl
  | x :: xs => by
    simp only [escB, List.map_cons, List.sum_cons]
    split <;> simp [escB_length xs] <;> omega

theorem toU8_eq_58 (b : Std.U8) : (toU8 b = 58) ↔ b = 58#u8 := by
  constructor
  · intro h; apply toU8_inj; rw [h]; rfl
  · intro h; subst h; rfl

theorem esc_size_spec (v : alloc.vec.Vec Std.U8) :
    limits.esc_size v ⦃ r => r.val = min (escB (v.val.map toU8)).length capK ⦄ := by
  have hlv := vec_len_le v
  unfold limits.esc_size
  have := cap_loop0 (L := limits.esc_size_loop v)
    ((v.val.map toU8).map fun x => if x = 58 then 2 else 1) capK 0 0#usize (by simp) ?_ ?_
  · simpa [escB_length] using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.esc_size_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len v := by rw [usize_lt_len]; exact hi
    simp only [hlt, ↓reduceIte, index_ok _ _ hi, Std.bind_ok]
    split
    · rename_i hc
      simp only [Std.bind_ok]
      obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n 2#usize)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      refine ⟨n1, i1, by rw [hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
      rw [en1]; simp only [List.getElem_map]
      split
      · simp
      · rename_i h; exact absurd ((toU8_eq_58 _).2 hc) h
    · rename_i hc
      simp only [Std.bind_ok]
      obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n 1#usize)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      refine ⟨n1, i1, by rw [hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
      have : ¬ toU8 (v.val[i.val]'hi) = 58 := fun h => hc ((toU8_eq_58 _).1 h)
      rw [en1]; simp only [List.getElem_map]
      split
      · rename_i h; exact absurd h this
      · simp
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.esc_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    simp [this]

/-- The number of bytes of `encName n`: for each path component, its escaped bytes and 2, and
    the escaped bytes of the id. -/
theorem nameSize_eq (n : Name) :
    Cedarc.Limits.nameSize n =
      (n.path.map fun c => (escB c.toUTF8.data.toList).length + 2).sum +
        (escB n.id.toUTF8.data.toList).length := by
  unfold Cedarc.Limits.nameSize Cedarx.Packed.encName
  rw [size_eq_length, utf8_encComps, encB, List.length_append, List.length_flatMap]
  simp

theorem name_size_spec {n : types.Name} {n' : Name} (hn : RName n n') :
    limits.name_size n ⦃ r => r.val = min (Cedarc.Limits.nameSize n') capK ⦄ := by
  have hpl := vec_len_le n.path
  have hmap : n.path.val.map (fun v => (escB (v.val.map toU8)).length + 2) =
      n'.path.map (fun c => (escB c.toUTF8.data.toList).length + 2) :=
    forall₂_map_eq (hn.2.imp fun v c (h : RStr v c) => by simp only [RStr] at h; rw [h])
  have hloop := cap_loop (L := limits.name_size_loop n) (fun k => (n.id, k))
    (n.path.val.map fun v => (escB (v.val.map toU8)).length + 2) capK 0 ?_ ?_ 0#usize 0#usize
    (by simp) (by simp)
  · unfold limits.name_size
    obtain ⟨r, hr, ⟨m, rfl, em⟩⟩ := spec_ok_exists hloop
    rw [hr, Std.bind_ok]
    simp only [Std.uncurry_apply_pair, deref_bind]
    obtain ⟨e, he, ee⟩ := spec_ok_exists (esc_size_spec n.id)
    rw [he, Std.bind_ok]
    refine WP.spec_mono (add_cap_K m e) ?_
    intro r hr'
    rw [hr', em, ee, nameSize_eq, ← hmap]
    have : n.id.val.map toU8 = n'.id.toUTF8.data.toList := hn.1
    rw [this]; clear * -; omega
  · intro k i hi
    simp only [List.length_map] at hi
    rw [limits.name_size_loop.eq_1]
    simp only [deref_bind]
    have hlt : i < alloc.vec.Vec.len n.path := by rw [usize_lt_len]; exact hi
    simp only [hlt, ↓reduceIte, index_ok _ _ hi, Std.bind_ok]
    obtain ⟨e, he, ee⟩ := spec_ok_exists (esc_size_spec (n.path.val[i.val]'hi))
    obtain ⟨e2, he2, ee2⟩ := spec_ok_exists (add_cap_K e 2#usize)
    obtain ⟨k1, hk1, ek1⟩ := spec_ok_exists (add_cap_K k e2)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨k1, i1, by rw [he, Std.bind_ok, he2, Std.bind_ok, hk1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [ek1, ee2, ee]; simp only [List.getElem_map, u2]; clear * -; omega
  · intro k i hi
    simp only [List.length_map] at hi
    rw [limits.name_size_loop.eq_1]
    simp only [deref_bind]
    have : ¬ i < alloc.vec.Vec.len n.path := by rw [usize_lt_len]; omega
    simp [this]

theorem uid_size_spec {u : types.Uid} {u' : EntityUID} (hu : RUid u u') :
    limits.uid_size u ⦃ r => r.val = min (Cedarc.Limits.uidSize u') capK ⦄ := by
  unfold limits.uid_size
  obtain ⟨a, ha, ea⟩ := spec_ok_exists (name_size_spec hu.1)
  rw [ha, Std.bind_ok]
  simp only [deref_bind]
  obtain ⟨b, hb, eb⟩ := spec_ok_exists (add_cap_K a (alloc.vec.Vec.len u.eid))
  rw [hb, Std.bind_ok]
  refine WP.spec_mono (add_cap_K b 8#usize) ?_
  intro r hr
  have := rstr_length hu.2
  simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at eb
  rw [hr, eb, ea, this]; unfold Cedarc.Limits.uidSize; simp; omega

theorem strs_size_spec {ss : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ss' : List String}
    (h : List.Forall₂ RStr ss.val ss') (w : Usize) :
    limits.strs_size ss w ⦃ r => r.val = min (ss'.map fun s => w.val + s.toUTF8.size).sum capK ⦄ := by
  have hl := h.length_eq
  have := vec_len_le ss
  unfold limits.strs_size
  have := cap_loop0 (L := limits.strs_size_loop ss w) (ss'.map fun s => w.val + s.toUTF8.size)
    capK 0 0#usize (by simp) ?_ ?_
  · simpa using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.strs_size_loop.eq_1]
    have hi' : i.val < ss.val.length := by omega
    have hlt : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (add_cap_K w (alloc.vec.Vec.len (ss.val[i.val]'hi')))
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n a)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    have hc := rstr_length (h.get hi' (by omega))
    simp only [List.get_eq_getElem] at hc
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at ea
    rw [en1, ea, hc]; simp only [List.getElem_map]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.strs_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
    simp [this]

theorem names_size_spec {ns : alloc.vec.Vec types.Name} {ns' : List Name}
    (h : List.Forall₂ RName ns.val ns') :
    limits.names_size ns ⦃ r => r.val = min (Cedarc.Limits.namesSize ns') capK ⦄ := by
  have hl := h.length_eq
  have := vec_len_le ns
  unfold limits.names_size Cedarc.Limits.namesSize
  have := cap_loop0 (L := limits.names_size_loop ns) (ns'.map fun t => 14 + Cedarc.Limits.nameSize t)
    capK 0 0#usize (by simp) ?_ ?_
  · simpa using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.names_size_loop.eq_1]
    have hi' : i.val < ns.val.length := by omega
    have hlt : i < alloc.vec.Vec.len ns := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := h.get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (name_size_spec hc)
    obtain ⟨b, hb, eb⟩ := spec_ok_exists (add_cap_K 14#usize a)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n b)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hb, Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1, eb, ea]; simp only [List.getElem_map, u14]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.names_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ns := by rw [usize_lt_len]; omega
    simp [this]

theorem uids_size_spec {us : alloc.vec.Vec types.Uid} {us' : List EntityUID}
    (h : List.Forall₂ RUid us.val us') :
    limits.uids_size us ⦃ r => r.val = min (us'.map Cedarc.Limits.uidSize).sum capK ⦄ := by
  have hl := h.length_eq
  have := vec_len_le us
  unfold limits.uids_size
  have := cap_loop0 (L := limits.uids_size_loop us) (us'.map Cedarc.Limits.uidSize)
    capK 0 0#usize (by simp) ?_ ?_
  · simpa using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.uids_size_loop.eq_1]
    have hi' : i.val < us.val.length := by omega
    have hlt : i < alloc.vec.Vec.len us := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := h.get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (uid_size_spec hc)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n a)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1, ea]; simp only [List.getElem_map]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.uids_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len us := by rw [usize_lt_len]; omega
    simp [this]

/-! ### Expressions -/

theorem pat_size_spec {p : alloc.vec.Vec types.LikePatElem} {p' : Pattern} (h : RPattern p p') :
    limits.pat_size p ⦃ r => r.val = min (Cedarc.Limits.patSize p') capK ⦄ := by
  have hl := (h : List.Forall₂ RPatElem p.val p').length_eq
  have := vec_len_le p
  unfold limits.pat_size Cedarc.Limits.patSize
  have := cap_loop0 (L := limits.pat_size_loop p) (p'.map fun e => 1 + Cedarc.Limits.patElemSize e)
    capK 4 4#usize (by rw [u4]; have := capK_ge; omega) ?_ ?_
  · simpa using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.pat_size_loop.eq_1]
    have hi' : i.val < p.val.length := by omega
    have hlt : i < alloc.vec.Vec.len p := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := (h : List.Forall₂ RPatElem p.val p').get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    generalize p.val[i.val]'hi' = e at hc
    generalize hq : p'[i.val]'(by omega) = q at hc
    cases e <;> cases q <;> simp only [RPatElem] at hc
    · simp only [Std.bind_ok]
      obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n 2#usize)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      refine ⟨n1, i1, by rw [hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
      rw [en1]; simp [List.getElem_map, hq, Cedarc.Limits.patElemSize]
    · simp only [Std.bind_ok]
      obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n 6#usize)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      refine ⟨n1, i1, by rw [hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
      rw [en1]; simp [List.getElem_map, hq, Cedarc.Limits.patElemSize]
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.pat_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len p := by rw [usize_lt_len]; omega
    simp [this]

theorem prim_size_spec {p : types.Prim} {p' : Prim} (h : RPrim p p') :
    limits.prim_size p ⦃ r => r.val = min (Cedarc.Limits.primSize p') capK ⦄ := by
  unfold limits.prim_size
  cases p <;> cases p' <;> simp only [RPrim] at h
  · simp [Cedarc.Limits.primSize]
  · simp [Cedarc.Limits.primSize]
  · simp only [deref_bind]
    refine WP.spec_mono (add_cap_K 0#usize _) ?_
    intro r hr
    rw [hr]; simp [alloc.vec.Vec.len, rstr_length h, Cedarc.Limits.primSize]
  · exact uid_size_spec h

theorem unary_op_size_spec {o : types.UnaryOp} {o' : UnaryOp} (h : RUnaryOp o o') :
    limits.unary_op_size o ⦃ r => r.val = min (Cedarc.Limits.unaryOpSize o') capK ⦄ := by
  unfold limits.unary_op_size
  cases o <;> cases o' <;> simp only [RUnaryOp] at h
  · simp [Cedarc.Limits.unaryOpSize]
  · simp [Cedarc.Limits.unaryOpSize]
  · simp [Cedarc.Limits.unaryOpSize]
  · exact pat_size_spec h
  · exact name_size_spec h

theorem ext_fun_size_spec (f : types.ExtFun) :
    limits.ext_fun_size f ⦃ r => r.val = min (Cedarc.Limits.extFunSize (absExtFun f)) capK ⦄ := by
  unfold limits.ext_fun_size
  have := capK_ge
  cases f <;> simp [Cedarc.Limits.extFunSize, absExtFun]
  omega

theorem exprsSize_eq : ∀ (xs : List Expr),
    Cedarc.Limits.exprsSize xs = (xs.map fun x => 1 + Cedarc.Limits.exprSize x).sum
  | [] => rfl
  | x :: xs => by simp [Cedarc.Limits.exprsSize, exprsSize_eq xs]

theorem attrsSize_eq : ∀ (axs : List (Attr × Expr)),
    Cedarc.Limits.attrsSize axs =
      (axs.map fun p => 1 + p.1.toUTF8.size + Cedarc.Limits.exprSize p.2).sum
  | [] => rfl
  | (a, x) :: axs => by simp [Cedarc.Limits.attrsSize, attrsSize_eq axs]

theorem exprs_size_spec (n0 : Nat) {xs : alloc.vec.Vec types.Expr} {xs' : List Expr}
    (h : RExprs xs.val xs') (hb : ∀ x ∈ xs.val, xsz x < n0)
    (IH : ∀ x x', xsz x < n0 → RExpr x x' →
      limits.expr_size x ⦃ r => r.val = min (Cedarc.Limits.exprSize x') capK ⦄) :
    limits.exprs_size xs ⦃ r => r.val = min (Cedarc.Limits.exprsSize xs') capK ⦄ := by
  have h2 := (RExprs_iff _ _).1 h
  have hl := h2.length_eq
  have := vec_len_le xs
  rw [limits.exprs_size.eq_def, exprsSize_eq]
  have := cap_loop0 (L := limits.exprs_size_loop xs) (xs'.map fun x => 1 + Cedarc.Limits.exprSize x)
    capK 0 0#usize (by simp) ?_ ?_
  · simpa using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.exprs_size_loop.eq_1]
    have hi' : i.val < xs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := h2.get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (IH _ _ (hb _ (List.getElem_mem hi')) hc)
    obtain ⟨b, hb', eb⟩ := spec_ok_exists (add_cap_K 1#usize a)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n b)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hb', Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1, eb, ea]; simp only [List.getElem_map, u1]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.exprs_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp [this]

theorem attrs_size_spec (n0 : Nat) {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr)}
    {axs' : List (Attr × Expr)}
    (h : RAttrExprs axs.val axs') (hb : ∀ a x, (a, x) ∈ axs.val → xsz x < n0)
    (IH : ∀ x x', xsz x < n0 → RExpr x x' →
      limits.expr_size x ⦃ r => r.val = min (Cedarc.Limits.exprSize x') capK ⦄) :
    limits.attrs_size axs ⦃ r => r.val = min (Cedarc.Limits.attrsSize axs') capK ⦄ := by
  have h2 := (RAttrExprs_iff _ _).1 h
  have hl := h2.length_eq
  have := vec_len_le axs
  rw [limits.attrs_size.eq_def, attrsSize_eq]
  have := cap_loop0 (L := limits.attrs_size_loop axs)
    (axs'.map fun p => 1 + p.1.toUTF8.size + Cedarc.Limits.exprSize p.2) capK 0 0#usize (by simp) ?_ ?_
  · simpa using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.attrs_size_loop.eq_1]
    have hi' : i.val < axs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := h2.get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    have hmem : axs.val[i.val]'hi' ∈ axs.val := List.getElem_mem hi'
    rcases hpe : axs.val[i.val]'hi' with ⟨av, ax⟩
    rw [hpe] at hc hmem
    simp only [Std.uncurry_apply_pair]
    obtain ⟨hs, hx⟩ := hc
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (add_cap_K 1#usize (alloc.vec.Vec.len av))
    obtain ⟨b, hb', eb⟩ := spec_ok_exists (IH _ _ (hb _ _ hmem) hx)
    obtain ⟨c, hc', ec⟩ := spec_ok_exists (add_cap_K a b)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n c)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hb', Std.bind_ok, hc', Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at ea
    rw [en1, ec, eb, ea, rstr_length hs]; simp only [List.getElem_map, u1]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.attrs_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len axs := by rw [usize_lt_len]; omega
    simp [this]

theorem expr_size_spec_n : ∀ (n : Nat) (x : types.Expr) (x' : Expr), xsz x < n → RExpr x x' →
    limits.expr_size x ⦃ r => r.val = min (Cedarc.Limits.exprSize x') capK ⦄
  | 0, _, _, h, _ => by omega
  | n + 1, x, x', hn, h => by
    have ih : ∀ y y', xsz y < n → RExpr y y' →
        limits.expr_size y ⦃ r => r.val = min (Cedarc.Limits.exprSize y') capK ⦄ :=
      fun y y' => expr_size_spec_n n y y'
    rw [limits.expr_size.eq_def]
    cases x with
    | Lit p =>
      cases x' <;> simp only [RExpr] at h
      obtain ⟨a, ha, ea⟩ := spec_ok_exists (prim_size_spec h)
      simp only [ha, Std.bind_ok]
      refine WP.spec_mono (add_cap_K 1#usize a) ?_
      intro r hr; rw [hr, ea]; simp [Cedarc.Limits.exprSize]; omega
    | Var v =>
      cases x' <;> simp only [RExpr] at h
      have := capK_ge
      simp only [Cedarc.Limits.exprSize, WP.spec_ok, u1]; omega
    | Ite a b c =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      obtain ⟨vb, hvb, evb⟩ := spec_ok_exists (ih _ _ (by omega) h.2.1)
      obtain ⟨w2, hw2, ew2⟩ := spec_ok_exists (add_cap_K w1 vb)
      obtain ⟨vc, hvc, evc⟩ := spec_ok_exists (ih _ _ (by omega) h.2.2)
      simp only [hva, hw1, hvb, hw2, hvc, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w2 vc) ?_
      intro r hr; rw [hr, ew2, ew1, eva, evb, evc]; simp [Cedarc.Limits.exprSize]; omega
    | And a b =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      obtain ⟨vb, hvb, evb⟩ := spec_ok_exists (ih _ _ (by omega) h.2)
      simp only [hva, hw1, hvb, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 vb) ?_
      intro r hr; rw [hr, ew1, eva, evb]; simp [Cedarc.Limits.exprSize]; omega
    | Or a b =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      obtain ⟨vb, hvb, evb⟩ := spec_ok_exists (ih _ _ (by omega) h.2)
      simp only [hva, hw1, hvb, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 vb) ?_
      intro r hr; rw [hr, ew1, eva, evb]; simp [Cedarc.Limits.exprSize]; omega
    | UnaryApp o a =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨vo, hvo, evo⟩ := spec_ok_exists (unary_op_size_spec h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize vo)
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.2)
      simp only [hvo, hw1, hva, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 va) ?_
      intro r hr; rw [hr, ew1, evo, eva]; simp [Cedarc.Limits.exprSize]; omega
    | BinaryApp o a b =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.2.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      obtain ⟨vb, hvb, evb⟩ := spec_ok_exists (ih _ _ (by omega) h.2.2)
      simp only [hva, hw1, hvb, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 vb) ?_
      intro r hr; rw [hr, ew1, eva, evb]; simp [Cedarc.Limits.exprSize]; omega
    | GetAttr a s =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      simp only [hva, hw1, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 _) ?_
      intro r hr
      rw [hr, ew1, eva]; simp [Cedarc.Limits.exprSize, alloc.vec.Vec.len, rstr_length h.2]; omega
    | HasAttr a s =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      simp only [hva, hw1, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 _) ?_
      intro r hr
      rw [hr, ew1, eva]; simp [Cedarc.Limits.exprSize, alloc.vec.Vec.len, rstr_length h.2]; omega
    | ExtHasAttr a s l =>
      cases x' <;> simp only [RExpr] at h
      simp only [xsz] at hn
      simp only [deref_bind]
      obtain ⟨va, hva, eva⟩ := spec_ok_exists (ih _ _ (by omega) h.1)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize va)
      obtain ⟨w2, hw2, ew2⟩ := spec_ok_exists (add_cap_K w1 (alloc.vec.Vec.len s))
      obtain ⟨vl, hvl, evl⟩ := spec_ok_exists (strs_size_spec h.2.2 1#usize)
      simp only [hva, hw1, hw2, hvl, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w2 vl) ?_
      intro r hr
      simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at ew2
      rw [hr, ew2, ew1, eva, evl, rstr_length h.2.1]; simp [Cedarc.Limits.exprSize]; omega
    | Set xs =>
      cases x' <;> simp only [RExpr] at h
      have hN : xsz (types.Expr.Set xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
      rw [hN] at hn
      obtain ⟨v, hv, ev⟩ := spec_ok_exists
        (exprs_size_spec n h (fun y hy => by have := xsum_lt hy; omega) ih)
      simp only [hv, Std.bind_ok]
      refine WP.spec_mono (add_cap_K 1#usize v) ?_
      intro r hr; rw [hr, ev]; simp [Cedarc.Limits.exprSize]; omega
    | Record axs =>
      cases x' <;> simp only [RExpr] at h
      have hN : xsz (types.Expr.Record axs) = xasum axs.val + 1 := by simp [xsz, xavsz_eq]
      rw [hN] at hn
      obtain ⟨v, hv, ev⟩ := spec_ok_exists
        (attrs_size_spec n h (fun a y hy => by have := xasum_lt hy; omega) ih)
      simp only [hv, Std.bind_ok]
      refine WP.spec_mono (add_cap_K 1#usize v) ?_
      intro r hr; rw [hr, ev]; simp [Cedarc.Limits.exprSize]; omega
    | Call f xs =>
      cases x' <;> simp only [RExpr] at h
      have hN : xsz (types.Expr.Call f xs) = xsum xs.val + 1 := by simp [xsz, xvsz_eq]
      rw [hN] at hn
      obtain ⟨vf, hvf, evf⟩ := spec_ok_exists (ext_fun_size_spec f)
      obtain ⟨w1, hw1, ew1⟩ := spec_ok_exists (add_cap_K 1#usize vf)
      obtain ⟨v, hv, ev⟩ := spec_ok_exists
        (exprs_size_spec n h.2 (fun y hy => by have := xsum_lt hy; omega) ih)
      simp only [hvf, hw1, hv, Std.bind_ok]
      refine WP.spec_mono (add_cap_K w1 v) ?_
      intro r hr; rw [hr, ew1, evf, ev, h.1]; simp [Cedarc.Limits.exprSize]; omega

theorem expr_size_spec {x : types.Expr} {x' : Expr} (h : RExpr x x') :
    limits.expr_size x ⦃ r => r.val = min (Cedarc.Limits.exprSize x') capK ⦄ :=
  expr_size_spec_n _ x x' (Nat.lt_succ_self _) h

/-! ### Policies and templates -/

theorem policy_size_spec {p : types.Policy} {p' : Policy} (hp : RPolicy p p') :
    limits.policy_size p ⦃ r => r.val = min (Cedarc.Limits.policySize p') capK ⦄ := by
  unfold limits.policy_size
  obtain ⟨e, he, -⟩ := spec_ok_exists (policy_to_expr_size p)
  obtain ⟨v, hv, ev⟩ := spec_ok_exists (expr_size_spec (policy_to_expr_rel hp he))
  simp only [he, hv, Std.bind_ok]
  refine WP.spec_mono (add_cap_K _ v) ?_
  intro r hr
  rw [hr, ev]; simp [alloc.vec.Vec.len, rstr_length hp.1, Cedarc.Limits.policySize]; omega

theorem trueify_scope_ok (s : tinput.ScopeTemplate) : ∃ r, template.trueify_scope s = ok r := by
  rcases s with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    simp [template.trueify_scope, clone_uid_total, clone_name_total]

theorem trueified_ok (id : alloc.vec.Vec Std.U8) (t : tinput.Template) :
    ∃ p, template.trueified id t = ok p := by
  obtain ⟨ps, hps⟩ := trueify_scope_ok t.principal_scope
  obtain ⟨rs, hrs⟩ := trueify_scope_ok t.resource_scope
  simp [template.trueified, clone_bytes_total, clone_effect_total, hps, hrs,
    clone_action_scope_total, clone_conditions_total]

theorem template_size_spec {id : alloc.vec.Vec Std.U8} {id' : String} (hid : RStr id id')
    {t : tinput.Template} {t' : Template} (ht : RTemplate t t') :
    limits.template_size id t ⦃ r => r.val = min (Cedarc.Limits.templateSize (id', t')) capK ⦄ := by
  unfold limits.template_size
  obtain ⟨a, ha, ea⟩ := spec_ok_exists (add_cap_K (alloc.vec.Vec.len id) 3#usize)
  obtain ⟨p, hp⟩ := trueified_ok id t
  obtain ⟨e, he, -⟩ := spec_ok_exists (policy_to_expr_size p)
  obtain ⟨v, hv, ev⟩ := spec_ok_exists
    (expr_size_spec (policy_to_expr_rel (trueified_rel hid ht hp) he))
  simp only [ha, hp, he, hv, Std.bind_ok]
  refine WP.spec_mono (add_cap_K a v) ?_
  intro r hr
  simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at ea
  rw [hr, ea, ev, rstr_length hid]; simp only [Cedarc.Limits.templateSize, u3]; clear * -; omega

/-! ### Types and schemas -/

/-- The type of a qualified type. -/
theorem RQual_getType {r : Bool} {t : types.CedarType} {q : QualifiedType} (h : RQual r t q) :
    RTy t q.getType := by
  cases r <;> cases q <;> simp only [RQual] at h <;> exact h

/-- The sum over the fields `fs` of `9`, the UTF-8 bytes of the name and `typeSize d`. -/
def fieldsSizeL (d : Nat) (fs : List (Attr × QualifiedType)) : Nat :=
  (fs.map fun x => 9 + x.1.toUTF8.size + Cedarc.Limits.typeSize d x.2.getType).sum

theorem fields_size_spec_of (d : Usize)
    (hty : ∀ t t', RTy t t' → limits.ty_size d t ⦃ r => r.val = min (Cedarc.Limits.typeSize d.val t') capK ⦄)
    {fs : alloc.vec.Vec types.Field} {fs' : List (Attr × QualifiedType)} (h : RFields fs.val fs') :
    limits.fields_size d fs ⦃ r => r.val = min (fieldsSizeL d.val fs') capK ⦄ := by
  have h2 : List.Forall₂ (fun (f : types.Field) (q : Attr × QualifiedType) =>
      RStr f.attr q.1 ∧ RTy f.ty q.2.getType) fs.val fs' := by
    clear hty
    generalize fs.val = l at h
    induction l generalizing fs' with
    | nil => cases fs' <;> simp [RFields] at h ⊢
    | cons f l ih =>
      cases fs' with
      | nil => cases f; simp [RFields] at h
      | cons q qs =>
        obtain ⟨a, r, t⟩ := f
        obtain ⟨a', q⟩ := q
        simp only [RFields] at h
        exact .cons ⟨h.1, RQual_getType h.2.1⟩ (ih h.2.2)
  have hl := h2.length_eq
  have := vec_len_le fs
  rw [limits.fields_size.eq_def]
  have := cap_loop0 (L := limits.fields_size_loop d fs)
    (fs'.map fun x => 9 + x.1.toUTF8.size + Cedarc.Limits.typeSize d.val x.2.getType)
    capK 0 0#usize (by simp) ?_ ?_
  · simpa [fieldsSizeL] using this
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.fields_size_loop.eq_1]
    have hi' : i.val < fs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len fs := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := h2.get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (add_cap_K 9#usize (alloc.vec.Vec.len (fs.val[i.val]'hi').attr))
    obtain ⟨b, hb, eb⟩ := spec_ok_exists (hty _ _ hc.2)
    obtain ⟨c, hc', ec⟩ := spec_ok_exists (add_cap_K a b)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n c)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hb, Std.bind_ok, hc', Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at ea
    rw [en1, ec, eb, ea, rstr_length hc.1]; simp only [List.getElem_map, u9]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.fields_size_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len fs := by rw [usize_lt_len]; omega
    simp [this]

theorem ty_size_spec_n : ∀ (k : Nat) (d : Usize), d.val = k → ∀ (t : types.CedarType) (t' : CedarType),
    RTy t t' → limits.ty_size d t ⦃ r => r.val = min (Cedarc.Limits.typeSize d.val t') capK ⦄
  | 0, d, hd, t, t', _ => by
    rw [limits.ty_size.eq_def]
    have : d = 0#usize := by apply UScalar.eq_of_val_eq; simp [hd]
    simp [this, Cedarc.Limits.typeSize]
  | k + 1, d, hd, t, t', h => by
    rw [limits.ty_size.eq_def]
    have hne : ¬ d = 0#usize := by intro e; rw [e] at hd; simp at hd
    simp only [hne, ↓reduceIte]
    obtain ⟨d1, hd1, ed1⟩ := spec_ok_exists (UScalar.sub_spec (x := d) (y := 1#usize) (by scalar_tac))
    have ed1' : d1.val = k := by simp at ed1; omega
    rw [hd]
    have := capK_ge
    cases t <;> cases t' <;> simp only [RTy] at h
    · simp only [Cedarc.Limits.typeSize, WP.spec_ok, u1]; omega
    · simp only [Cedarc.Limits.typeSize, WP.spec_ok, u1]; omega
    · simp only [Cedarc.Limits.typeSize, WP.spec_ok, u1]; omega
    · obtain ⟨a, ha, ea⟩ := spec_ok_exists (name_size_spec h)
      simp only [ha, Std.bind_ok]
      refine WP.spec_mono (add_cap_K 10#usize a) ?_
      intro r hr
      rw [hr, ea]; simp only [Cedarc.Limits.typeSize, u10]; clear * -; omega
    · obtain ⟨a, ha, ea⟩ := spec_ok_exists (ty_size_spec_n k d1 ed1' _ _ h)
      simp only [hd1, ha, Std.bind_ok]
      refine WP.spec_mono (add_cap_K 5#usize a) ?_
      intro r hr
      rw [hr, ea, ed1']; simp only [Cedarc.Limits.typeSize, u5]; clear * -; omega
    · rename_i fs rty
      simp only [deref_bind]
      obtain ⟨a, ha, ea⟩ := spec_ok_exists
        (fields_size_spec_of d1 (fun t t' ht => ty_size_spec_n k d1 ed1' t t' ht) h)
      simp only [hd1, ha, Std.bind_ok]
      refine WP.spec_mono (add_cap_K 5#usize a) ?_
      intro r hr
      have e : Cedarc.Limits.typeSize (k + 1) (.record rty) = 5 + fieldsSizeL k rty.toList := rfl
      rw [hr, ea, ed1', e, u5]; clear * -; omega
    · simp only [Cedarc.Limits.typeSize, WP.spec_ok, u1]; omega

theorem ty_size_spec (d : Usize) {t : types.CedarType} {t' : CedarType} (h : RTy t t') :
    limits.ty_size d t ⦃ r => r.val = min (Cedarc.Limits.typeSize d.val t') capK ⦄ :=
  ty_size_spec_n d.val d rfl t t' h

theorem fields_size_spec (d : Usize) {fs : alloc.vec.Vec types.Field} {fs' : List (Attr × QualifiedType)}
    (h : RFields fs.val fs') :
    limits.fields_size d fs ⦃ r => r.val = min (fieldsSizeL d.val fs') capK ⦄ :=
  fields_size_spec_of d (fun _ _ ht => ty_size_spec d ht) h

/-- The size of a record type at the depth `maxDepth`: 5 and the fields at the depth
    `maxDepth - 1`. -/
theorem typeSize_record (m : RecordType) :
    Cedarc.Limits.typeSize Cedarc.Schema.maxDepth (.record m) = 5 + fieldsSizeL 999 m.toList := by
  rw [show Cedarc.Schema.maxDepth = 999 + 1 from rfl]
  simp only [Cedarc.Limits.typeSize, fieldsSizeL]

theorem max_depth_sub_ok : ∃ d, schema_check.MAX_DEPTH - 1#usize = ok d ∧ d.val = 999 := by
  obtain ⟨d, hd, ed⟩ := spec_ok_exists
    (UScalar.sub_spec (x := schema_check.MAX_DEPTH) (y := 1#usize)
      (by rw [max_depth_val]; simp [Cedarc.Schema.maxDepth]))
  exact ⟨d, hd, by rw [max_depth_val] at ed; simp [Cedarc.Schema.maxDepth] at ed; omega⟩

theorem tags_size_spec {t : Option types.CedarType} {t' : Option CedarType} (h : ROptTy t t') :
    limits.tags_size t ⦃ r => r.val = min (Cedarc.Limits.tagsSize t') capK ⦄ := by
  unfold limits.tags_size
  cases t <;> cases t' <;> simp only [ROptTy] at h
  · simp [Cedarc.Limits.tagsSize]
  · have := ty_size_spec schema_check.MAX_DEPTH h
    rwa [max_depth_val] at this

theorem entry_size_spec {e : types.EtsEntry} {p : EntityType × EntitySchemaEntry}
    (h : RName e.ty p.1 ∧ REntry e.entry p.2) :
    limits.entry_size e ⦃ r => r.val = min (Cedarc.Limits.entrySize p) capK ⦄ := by
  obtain ⟨ety, en⟩ := p
  obtain ⟨hn, he⟩ := h
  unfold limits.entry_size
  obtain ⟨a, ha, ea⟩ := spec_ok_exists (name_size_spec hn)
  obtain ⟨base, hbase, ebase⟩ := spec_ok_exists (add_cap_K 17#usize a)
  simp only [ha, hbase, Std.bind_ok]
  obtain ⟨d, hd, ed⟩ := max_depth_sub_ok
  cases hee : e.entry with
  | Standard se =>
    rw [hee] at he
    cases en with
    | enum _ => simp [REntry] at he
    | standard se' =>
    simp only [REntry, RStdEntry] at he
    obtain ⟨hanc, hat, htg⟩ := he
    simp only
    obtain ⟨tg, htg', etg⟩ := spec_ok_exists (tags_size_spec htg)
    obtain ⟨b1, hb1, eb1⟩ := spec_ok_exists (add_cap_K base 1#usize)
    obtain ⟨b2, hb2, eb2⟩ := spec_ok_exists (names_size_spec hanc)
    obtain ⟨b3, hb3, eb3⟩ := spec_ok_exists (add_cap_K b1 b2)
    obtain ⟨b5, hb5, eb5⟩ := spec_ok_exists (fields_size_spec d hat)
    rw [ed] at eb5
    obtain ⟨b6, hb6, eb6⟩ := spec_ok_exists (add_cap_K 5#usize b5)
    obtain ⟨b7, hb7, eb7⟩ := spec_ok_exists (add_cap_K b3 b6)
    simp only [htg', hb1, hb2, hb3, hd, hb5, hb6, hb7, Std.bind_ok]
    refine WP.spec_mono (add_cap_K b7 tg) ?_
    intro r hr
    rw [hr, eb7, eb3, eb1, ebase, ea, eb2, eb6, eb5, etg]
    simp only [Cedarc.Limits.entrySize, typeSize_record, Set.toList, u1, u5, u17]
    simp only [minK_add_left, minK_add_right]
  | Enum es =>
    rw [hee] at he
    cases en with
    | standard _ => simp [REntry] at he
    | enum eids =>
    simp only [REntry] at he
    simp only
    obtain ⟨b1, hb1, eb1⟩ := spec_ok_exists (strs_size_spec he 4#usize)
    obtain ⟨b2, hb2, eb2⟩ := spec_ok_exists (add_cap_K 5#usize b1)
    obtain ⟨b3, hb3, eb3⟩ := spec_ok_exists (add_cap_K base b2)
    simp only [hb1, hb2, hb3, Std.bind_ok]
    refine WP.spec_mono (add_cap_K b3 5#usize) ?_
    intro r hr
    rw [hr, eb3, ebase, ea, eb2, eb1]
    simp only [Cedarc.Limits.entrySize, Set.toList, u4, u5, u17]
    clear * -; omega

theorem act_size_spec {a : types.ActsEntry} {p : EntityUID × ActionSchemaEntry}
    (h : RUid a.uid p.1 ∧ RActEntry a.entry p.2) :
    limits.act_size a ⦃ r => r.val = min (Cedarc.Limits.actSize p) capK ⦄ := by
  obtain ⟨hu, hp, hr, han, hcx⟩ := h
  unfold limits.act_size
  obtain ⟨d, hd, ed⟩ := max_depth_sub_ok
  obtain ⟨b0, hb0, eb0⟩ := spec_ok_exists (uid_size_spec hu)
  obtain ⟨b1, hb1, eb1⟩ := spec_ok_exists (uids_size_spec han)
  obtain ⟨b2, hb2, eb2⟩ := spec_ok_exists (add_cap_K b0 b1)
  obtain ⟨b3, hb3, eb3⟩ := spec_ok_exists (add_cap_K b2 20#usize)
  obtain ⟨b4, hb4, eb4⟩ := spec_ok_exists (names_size_spec hp)
  obtain ⟨b5, hb5, eb5⟩ := spec_ok_exists (add_cap_K b3 b4)
  obtain ⟨b6, hb6, eb6⟩ := spec_ok_exists (names_size_spec hr)
  obtain ⟨b7, hb7, eb7⟩ := spec_ok_exists (add_cap_K b5 b6)
  obtain ⟨b9, hb9, eb9⟩ := spec_ok_exists (fields_size_spec d hcx)
  rw [ed] at eb9
  obtain ⟨b10, hb10, eb10⟩ := spec_ok_exists (add_cap_K 5#usize b9)
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hd, hb9, hb10, Std.bind_ok]
  refine WP.spec_mono (add_cap_K b7 b10) ?_
  intro r hr'
  rw [hr', eb7, eb5, eb3, eb2, eb0, eb1, eb4, eb6, eb10, eb9]
  simp only [Cedarc.Limits.actSize, typeSize_record, Set.toList, u5, u20]
  simp only [minK_add_left, minK_add_right]

theorem schema_size_spec {s : types.Schema} {s' : Schema} (hs : RSchema s s') :
    limits.schema_size s ⦃ r => r.val = min (Cedarc.Limits.schemaSize s') capK ⦄ := by
  obtain ⟨he, ha⟩ := hs
  have hle := (he : List.Forall₂ _ s.ets.val s'.ets.toList).length_eq
  have hla := (ha : List.Forall₂ _ s.acts.val s'.acts.toList).length_eq
  have := vec_len_le s.ets
  have := vec_len_le s.acts
  unfold limits.schema_size
  have h0 := cap_loop (L := limits.schema_size_loop0 s) (fun n => (s.acts, n))
    (s'.ets.toList.map Cedarc.Limits.entrySize) capK 0 ?_ ?_ 0#usize 0#usize (by simp) (by simp)
  · obtain ⟨r, hr, ⟨m, rfl, em⟩⟩ := spec_ok_exists h0
    rw [hr, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    have h1 := cap_loop (L := limits.schema_size_loop1 s.acts) id
      (s'.acts.toList.map Cedarc.Limits.actSize) capK
      (s'.ets.toList.map Cedarc.Limits.entrySize).sum ?_ ?_ m 0#usize (by simp) (by simp [em])
    · refine WP.spec_mono h1 ?_
      rintro r ⟨m', rfl, em'⟩
      rw [em']; rfl
    · intro n j hj
      simp only [List.length_map] at hj
      rw [limits.schema_size_loop1.eq_1]
      have hj' : j.val < s.acts.val.length := by omega
      have hlt : j < alloc.vec.Vec.len s.acts := by rw [usize_lt_len]; exact hj'
      simp only [hlt, ↓reduceIte, index_ok _ _ hj', Std.bind_ok]
      have hc := (ha : List.Forall₂ _ s.acts.val s'.acts.toList).get hj' (by omega)
      simp only [List.get_eq_getElem] at hc
      obtain ⟨a, ha', ea⟩ := spec_ok_exists (act_size_spec hc)
      obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n a)
      obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      refine ⟨n1, j1, by rw [ha', Std.bind_ok, hn1, Std.bind_ok, hj1, Std.bind_ok], ?_, ej1⟩
      rw [en1, ea]; simp only [List.getElem_map]; clear * -; omega
    · intro n j hj
      simp only [List.length_map] at hj
      rw [limits.schema_size_loop1.eq_1]
      have : ¬ j < alloc.vec.Vec.len s.acts := by rw [usize_lt_len]; omega
      simp [this]
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.schema_size_loop0.eq_1]
    have hi' : i.val < s.ets.val.length := by omega
    have hlt : i < alloc.vec.Vec.len s.ets := by rw [usize_lt_len]; exact hi'
    simp only [hlt, ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := (he : List.Forall₂ _ s.ets.val s'.ets.toList).get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    obtain ⟨a, ha', ea⟩ := spec_ok_exists (entry_size_spec hc)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n a)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha', Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1, ea]; simp only [List.getElem_map]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.schema_size_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len s.ets := by rw [usize_lt_len]; omega
    simp [this]

/-! ### The input -/

/-- **The size of the input.** For every Rust input `inp` and schema `s` related to the Lean
    `inp'` and `s'`, `input_size inp s` returns the size `Cedarc.Limits.inputSize inp' s'` capped
    at `inputSizeMax + 1`. -/
theorem input_size_spec {inp : tinput.TInput} {inp' : Cedarc.TInput} (hi : RTInput inp inp')
    {s : types.Schema} {s' : Schema} (hs : RSchema s s') :
    limits.input_size inp s ⦃ r => r.val = min (Cedarc.Limits.inputSize inp' s') capK ⦄ := by
  obtain ⟨hst, htp, -⟩ := hi
  have hls := hst.length_eq
  have hlt := (htp : List.Forall₂ _ inp.templates.val inp'.templates).length_eq
  have := vec_len_le inp.statics
  have := vec_len_le inp.templates
  unfold limits.input_size
  have h0 := cap_loop (L := limits.input_size_loop0 inp) (fun n => (inp.templates, n))
    (inp'.statics.map Cedarc.Limits.policySize) capK 0 ?_ ?_ 0#usize 0#usize (by simp) (by simp)
  · obtain ⟨r, hr, ⟨m, rfl, em⟩⟩ := spec_ok_exists h0
    rw [hr, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    have h1 := cap_loop (L := limits.input_size_loop1 inp.templates) id
      (inp'.templates.map Cedarc.Limits.templateSize) capK
      (inp'.statics.map Cedarc.Limits.policySize).sum ?_ ?_ m 0#usize (by simp) (by simp [em])
    · obtain ⟨r1, hr1, ⟨m1, hm1, em1⟩⟩ := spec_ok_exists h1
      simp only [id] at hm1
      rw [hm1] at hr1
      obtain ⟨v, hv, ev⟩ := spec_ok_exists (schema_size_spec hs)
      simp only [hr1, hv, Std.bind_ok]
      refine WP.spec_mono (add_cap_K m1 v) ?_
      intro r hr'
      rw [hr', em1, ev]; unfold Cedarc.Limits.inputSize; omega
    · intro n j hj
      simp only [List.length_map] at hj
      rw [limits.input_size_loop1.eq_1]
      have hj' : j.val < inp.templates.val.length := by omega
      have hlt' : j < alloc.vec.Vec.len inp.templates := by rw [usize_lt_len]; exact hj'
      simp only [hlt', ↓reduceIte, index_ok _ _ hj', Std.bind_ok]
      have hc := (htp : List.Forall₂ _ inp.templates.val inp'.templates).get hj' (by omega)
      simp only [List.get_eq_getElem] at hc
      rcases hpe : inp.templates.val[j.val]'hj' with ⟨tv, tt⟩
      rw [hpe] at hc
      simp only [Std.uncurry_apply_pair]
      obtain ⟨a, ha', ea⟩ := spec_ok_exists (template_size_spec hc.1 hc.2)
      simp only [Prod.mk.eta] at ea
      obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n a)
      obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      refine ⟨n1, j1, by rw [ha', Std.bind_ok, hn1, Std.bind_ok, hj1, Std.bind_ok], ?_, ej1⟩
      rw [en1, ea]; simp only [List.getElem_map]; clear * -; omega
    · intro n j hj
      simp only [List.length_map] at hj
      rw [limits.input_size_loop1.eq_1]
      have : ¬ j < alloc.vec.Vec.len inp.templates := by rw [usize_lt_len]; omega
      simp [this]
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.input_size_loop0.eq_1]
    have hi' : i.val < inp.statics.val.length := by omega
    have hlt' : i < alloc.vec.Vec.len inp.statics := by rw [usize_lt_len]; exact hi'
    simp only [hlt', ↓reduceIte, index_ok _ _ hi', Std.bind_ok]
    have hc := hst.get hi' (by omega)
    simp only [List.get_eq_getElem] at hc
    obtain ⟨a, ha', ea⟩ := spec_ok_exists (policy_size_spec hc)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_K n a)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha', Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1, ea]; simp only [List.getElem_map]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.input_size_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len inp.statics := by rw [usize_lt_len]; omega
    simp [this]

/-! ### The number of request environments -/

theorem act_env_count_spec (e : types.ActEntry) :
    limits.act_env_count e ⦃ r => r.val =
      min (e.applies_to_principal.val.length * e.applies_to_resource.val.length) capE ⦄ := by
  have := vec_len_le e.applies_to_principal
  unfold limits.act_env_count
  have := cap_loop0 (L := limits.act_env_count_loop e)
    (List.replicate e.applies_to_principal.val.length e.applies_to_resource.val.length)
    capE 0 0#usize (by simp) ?_ ?_
  · simpa [List.sum_replicate] using this
  · intro n i hi
    simp only [List.length_replicate] at hi
    rw [limits.act_env_count_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len e.applies_to_principal := by rw [usize_lt_len]; exact hi
    simp only [hlt, ↓reduceIte]
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_E n (alloc.vec.Vec.len e.applies_to_resource))
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1]; simp only [List.getElem_replicate, alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
  · intro n i hi
    simp only [List.length_replicate] at hi
    rw [limits.act_env_count_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len e.applies_to_principal := by rw [usize_lt_len]; omega
    simp [this]

/-- **The number of request environments.** For every Rust schema `s` related to the Lean `s'`,
    `env_count s` returns `Cedarc.Limits.environmentCount s'` capped at `environmentsMax + 1`. -/
theorem env_count_spec {s : types.Schema} {s' : Schema} (hs : RSchema s s') :
    limits.env_count s ⦃ r => r.val = min (Cedarc.Limits.environmentCount s') capE ⦄ := by
  have := vec_len_le s.acts
  unfold limits.env_count
  have := cap_loop0 (L := limits.env_count_loop s)
    (s.acts.val.map fun a =>
      a.entry.applies_to_principal.val.length * a.entry.applies_to_resource.val.length)
    capE 0 0#usize (by simp) ?_ ?_
  · refine WP.spec_mono this ?_
    intro r hr
    rw [hr, Cedarc.Proof.environmentCount_eq, ← envCount_eq hs]; simp [envCount]
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.env_count_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len s.acts := by rw [usize_lt_len]; exact hi
    simp only [hlt, ↓reduceIte, index_ok _ _ hi, Std.bind_ok]
    obtain ⟨a, ha, ea⟩ := spec_ok_exists (act_env_count_spec (s.acts.val[i.val]'hi).entry)
    obtain ⟨n1, hn1, en1⟩ := spec_ok_exists (add_cap_E n a)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    refine ⟨n1, i1, by rw [ha, Std.bind_ok, hn1, Std.bind_ok, hi1, Std.bind_ok], ?_, ei1⟩
    rw [en1, ea]; simp only [List.getElem_map]; clear * -; omega
  · intro n i hi
    simp only [List.length_map] at hi
    rw [limits.env_count_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len s.acts := by rw [usize_lt_len]; omega
    simp [this]

/-! ### The checks of `compile_policy_set_encoded_h_1` -/

/-- On related inputs, the Rust check of the input size of `compile_policy_set_encoded_h_1`
    holds exactly when the Lean check of `compilePolicySetEncodedH` does. -/
theorem input_size_gt_iff {inp : tinput.TInput} {inp' : Cedarc.TInput} (hi : RTInput inp inp')
    {s : types.Schema} {s' : Schema} (hs : RSchema s s') {n : Usize}
    (h : limits.input_size inp s = ok n) :
    n > limits.INPUT_SIZE_MAX ↔ Cedarc.Limits.inputSize inp' s' > Cedarc.Limits.inputSizeMax := by
  obtain ⟨m, hm, em⟩ := spec_ok_exists (input_size_spec hi hs)
  rw [h] at hm; simp only [Result.ok.injEq] at hm; subst hm
  simp only [GT.gt, UScalar.lt_equiv, input_size_max_val, em, capK_eq]
  omega

/-- On related schemas, the Rust check of the number of environments of
    `compile_policy_set_encoded_h_1` holds exactly when the Lean check of
    `compilePolicySetEncodedH` does. -/
theorem env_count_gt_iff {s : types.Schema} {s' : Schema} (hs : RSchema s s') {n : Usize}
    (h : limits.env_count s = ok n) :
    n > limits.ENVIRONMENTS_MAX ↔
      Cedarc.Limits.environmentCount s' > Cedarc.Limits.environmentsMax := by
  obtain ⟨m, hm, em⟩ := spec_ok_exists (env_count_spec hs)
  rw [h] at hm; simp only [Result.ok.injEq] at hm; subst hm
  simp only [GT.gt, UScalar.lt_equiv, environments_max_val, em, capE_eq]
  omega

end CedarcProofs
