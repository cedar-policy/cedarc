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
import CedarcProofs.Total.Clone
import CedarcProofs.Total.Wire
import CedarcProofs.ArtifactH

/-!
# Totality of the helpers of `compilePolicySetEncodedH`

`enc_names`, `enc_sigs`, `policy_heads`, `sections_increasing`, `has_link_types_section` and
`insert_sections` (`authorizer.rs`). The name
encoder is the only one of them with a bound beyond the length of its argument: each encoded
name must fit in a `Vec`, as in `enc_name_total`.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (Name)
open cedarc_kernel
namespace CedarcProofs

/-- Totality of a loop `out.push (g a[i])` for `i` from `0`, starting from `out0`, with `g`
total on the elements of `a`. -/
theorem map_push_loop_total {α β : Type} (a : alloc.vec.Vec α) (g : α → Std.Result β)
    (hg : ∀ j (h : j < a.val.length), ∃ y, g a.val[j] = ok y)
    (L : alloc.vec.Vec β → Usize → Std.Result (alloc.vec.Vec β))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← g x
        let out1 ← alloc.vec.Vec.push out y
        let i1 ← i + 1#usize
        L out1 i1) else ok out)
    (out0 : alloc.vec.Vec β) (hb : out0.val.length + a.val.length ≤ Usize.max) :
    ∃ r, L out0 0#usize = Std.Result.ok r := by
  have hal := vec_len_le a
  have key : ∀ k (out : alloc.vec.Vec β) (i : Usize), a.val.length - i.val = k →
      out.val.length = out0.val.length + i.val → i.val ≤ a.val.length → ∃ r, L out i = ok r := by
    intro k
    induction k with
    | zero =>
      intro out i hk ho hi
      rw [hL]
      have : ¬ i < alloc.vec.Vec.len a := by
        rw [usize_lt_len]; omega
      rw [ite_eq_right this]
      exact ⟨_, rfl⟩
    | succ k ih =>
      intro out i hk ho hi
      rw [hL]
      have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
      rw [ite_eq_left hlt]
      have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok]
      obtain ⟨y, hy⟩ := hg i.val hlt'
      rw [hy, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out y (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by rw [eo1, ei1]; simp; omega) (by omega)
  exact key _ _ 0#usize rfl (by simp) (by simp)

theorem enc_names_total {ns : alloc.vec.Vec types.Name} {ns' : List Name}
    (hn : List.Forall₂ RName ns.val ns') (hb : ∀ n ∈ ns', (Cedarx.Packed.encName n).toUTF8.size ≤ Usize.max) :
    ∃ r, authorizer.enc_names ns = ok r := by
  unfold authorizer.enc_names
  exact map_push_loop_total ns arena.enc_name
    (fun j h => by
      have := hn.get h (by have := hn.length_eq; omega)
      simp only [List.get_eq_getElem] at this
      exact enc_name_total this (hb _ (List.getElem_mem _)))
    (authorizer.enc_names_loop ns)
    (fun out i => by rw [authorizer.enc_names_loop.eq_1])
    _ (by simp [vec_len_le ns])

theorem enc_sigs_total {sigs : alloc.vec.Vec (alloc.vec.Vec types.Name)} {sigs' : List (List Name)}
    (hs : List.Forall₂ (fun (v : alloc.vec.Vec types.Name) l => List.Forall₂ RName v.val l) sigs.val sigs')
    (hb : ∀ l ∈ sigs', ∀ n ∈ l, (Cedarx.Packed.encName n).toUTF8.size ≤ Usize.max) :
    ∃ r, authorizer.enc_sigs sigs = ok r := by
  unfold authorizer.enc_sigs
  exact map_push_loop_total sigs authorizer.enc_names
    (fun j h => by
      have := hs.get h (by have := hs.length_eq; omega)
      simp only [List.get_eq_getElem] at this
      exact enc_names_total this (fun n hn => hb _ (List.getElem_mem _) n hn))
    (authorizer.enc_sigs_loop sigs)
    (fun out i => by rw [authorizer.enc_sigs_loop.eq_1])
    _ (by simp [vec_len_le sigs])

theorem policy_heads_total (ps : alloc.vec.Vec types.Policy) :
    ∃ r, authorizer.policy_heads ps = ok r := by
  unfold authorizer.policy_heads
  exact map_push_loop_total ps
    (fun p => do
      let v ← clone.clone_bytes p.id
      let e ← clone.clone_effect p.effect
      ok (v, e))
    (fun j h => ⟨(ps.val[j].id, ps.val[j].effect), by simp only [clone_bytes_total, clone_effect_total, Std.bind_ok]⟩)
    (authorizer.policy_heads_loop ps)
    (fun out i => by rw [authorizer.policy_heads_loop.eq_1]; simp)
    _ (by simp [vec_len_le ps])

theorem sections_increasing_total (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) :
    ∃ b, authorizer.sections_increasing ss = ok b := by
  have key : ∀ k (i : Usize) (last : Std.U32), ss.val.length - i.val = k →
      ∃ b, authorizer.sections_increasing_loop ss last i = ok b := by
    intro k
    induction k with
    | zero =>
      intro i last hk
      rw [authorizer.sections_increasing_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
      simp [this]
    | succ k ih =>
      intro i last hk
      rw [authorizer.sections_increasing_loop.eq_1]
      have hi' : i.val < ss.val.length := by omega
      have hi : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi'
      simp only [hi, ↓reduceIte, index_ok ss i hi', Std.bind_ok]
      generalize ss.val[i.val] = x
      obtain ⟨x1, v⟩ := x
      change ∃ b, (if x1 ≤ last then _ else _) = _
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
        rw [hi1, Std.bind_ok]
        exact ih i1 x1 (by omega)
  exact key _ 0#usize 0#u32 rfl

theorem has_link_types_section_total (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) :
    ∃ b, authorizer.has_link_types_section ss = ok b := by
  have key : ∀ k (i : Usize), ss.val.length - i.val = k →
      ∃ b, authorizer.has_link_types_section_loop ss i = ok b := by
    intro k
    induction k with
    | zero =>
      intro i hk
      rw [authorizer.has_link_types_section_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
      simp [this]
    | succ k ih =>
      intro i hk
      rw [authorizer.has_link_types_section_loop.eq_1]
      have hi' : i.val < ss.val.length := by omega
      have hi : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi'
      simp only [hi, ↓reduceIte, index_ok ss i hi', Std.bind_ok]
      generalize ss.val[i.val] = x
      obtain ⟨x1, v⟩ := x
      change ∃ b, (if x1 = wire.SECTION_LINK_TYPES then _ else _) = _
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
        rw [hi1, Std.bind_ok]
        exact ih i1 (by omega)
  exact key _ 0#usize rfl

theorem insert_sections_loop0_total (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) :
    ∀ k out (i : Usize), ss.val.length - i.val = k →
      out.val.length + (ss.val.length - i.val) ≤ Usize.max →
      ∃ p, authorizer.insert_sections_loop0 ss out i = ok p := by
  intro k
  induction k with
  | zero =>
    intro out i hk hb
    rw [authorizer.insert_sections_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    intro out i hk hb
    rw [authorizer.insert_sections_loop0.eq_1]
    have hi' : i.val < ss.val.length := by omega
    have hi : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi'
    simp only [hi, ↓reduceIte, index_ok ss i hi', Std.bind_ok]
    generalize ss.val[i.val] = x
    obtain ⟨x1, v⟩ := x
    change ∃ p, (if x1 < wire.SECTION_LINK_TYPES then _ else _) = _
    split
    · rw [clone_bytes_total, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (x1, v) (by omega)
      rw [ho1, Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
      rw [hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by rw [eo1, List.length_append, List.length_singleton]; omega)
    · exact ⟨_, rfl⟩

theorem insert_sections_loop2_total (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) :
    ∀ k out (i : Usize), ss.val.length - i.val = k →
      out.val.length + (ss.val.length - i.val) ≤ Usize.max →
      ∃ r, authorizer.insert_sections_loop2 ss out i = ok r := by
  intro k
  induction k with
  | zero =>
    intro out i hk hb
    rw [authorizer.insert_sections_loop2.eq_1]
    have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    intro out i hk hb
    rw [authorizer.insert_sections_loop2.eq_1]
    have hi' : i.val < ss.val.length := by omega
    have hi : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi'
    simp only [hi, ↓reduceIte, index_ok ss i hi', Std.bind_ok]
    generalize ss.val[i.val] = x
    obtain ⟨x1, v⟩ := x
    change ∃ r, (do
      let v1 ← clone.clone_bytes v
      let out1 ← alloc.vec.Vec.push out (x1, v1)
      let i3 ← i + 1#usize
      authorizer.insert_sections_loop2 ss out1 i3) = ok r
    rw [clone_bytes_total, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (x1, v) (by omega)
    rw [ho1, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
    rw [hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by rw [eo1, List.length_append, List.length_singleton]; omega)

theorem insert_sections_total (ss xs : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8))
    (h : ss.val.length + xs.val.length ≤ Usize.max) :
    ∃ r, authorizer.insert_sections ss xs = ok r := by
  unfold authorizer.insert_sections
  obtain ⟨⟨o0, j⟩, h0⟩ := insert_sections_loop0_total ss _
    (alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec Std.U8)) 0#usize rfl (by simp)
  obtain ⟨e0, ej⟩ := insert_sections_loop0_val ss _ _ 0#usize o0 j rfl h0
  have hw : (List.takeWhile belowLinkTypes (List.drop 0 ss.val)).length ≤ ss.val.length := by
    have := congrArg List.length
      (List.takeWhile_append_dropWhile (p := belowLinkTypes) (l := ss.val))
    simp only [List.length_append] at this
    simp only [List.drop_zero]; omega
  have hj : j.val ≤ ss.val.length := by
    rw [ej]; simpa using hw
  have ho0 : o0.val.length = j.val := by
    rw [e0, ej]; simp
  obtain ⟨o1, h1⟩ := map_push_loop_total xs
    (fun p => do
      let v1 ← clone.clone_bytes p.2
      ok (p.1, v1))
    (fun j h => ⟨(xs.val[j].1, xs.val[j].2), by simp only [clone_bytes_total, Std.bind_ok]⟩)
    (authorizer.insert_sections_loop1 xs)
    (fun out i => by
      rw [authorizer.insert_sections_loop1.eq_1]
      split
      · congr 1; funext x; obtain ⟨_, _⟩ := x; simp
      · rfl)
    o0 (by omega)
  have e1 := copy_sections_loop_val xs (authorizer.insert_sections_loop1 xs)
    (fun out i => by rw [authorizer.insert_sections_loop1.eq_1]) o0 0#usize o1 h1
  obtain ⟨r, h2⟩ := insert_sections_loop2_total ss _ o1 j rfl (by
    rw [e1]; simp; omega)
  refine ⟨r, ?_⟩
  rw [h0, Std.bind_ok]
  change (do
    let out1 ← authorizer.insert_sections_loop1 xs o0 0#usize
    authorizer.insert_sections_loop2 ss out1 j) = ok r
  rw [h1, Std.bind_ok, h2]

end CedarcProofs
