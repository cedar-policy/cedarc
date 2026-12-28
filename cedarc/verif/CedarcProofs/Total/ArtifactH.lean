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

`enc_names`, `enc_sigs`, `policy_heads` and `append_sections` (`authorizer.rs`). The name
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

theorem append_sections_total (ss xs : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8))
    (h : ss.val.length + xs.val.length ≤ Usize.max) :
    ∃ r, authorizer.append_sections ss xs = ok r := by
  unfold authorizer.append_sections
  exact map_push_loop_total xs
    (fun p => do
      let v1 ← clone.clone_bytes p.2
      ok (p.1, v1))
    (fun j h => ⟨(xs.val[j].1, xs.val[j].2), by simp only [clone_bytes_total, Std.bind_ok]⟩)
    (authorizer.append_sections_loop xs)
    (fun out i => by
      rw [authorizer.append_sections_loop.eq_1]
      split
      · congr 1; funext x; obtain ⟨_, _⟩ := x; simp
      · rfl)
    ss h

end CedarcProofs
