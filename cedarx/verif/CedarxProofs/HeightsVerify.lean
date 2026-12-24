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

import CedarxProofs.HeightsComplete
import CedarxProofs.HeightsBlk
import CedarxProofs.Final

/-!
# `verify` accepts the instructions of a compiled program

`HBlk.Hw` assigns stack heights to the `Instr` list of a compiled program. The Rust instructions
that decode from it (`OpRel`, one for each instruction) have the same stack effect and
successors (`shape_eff_succ`), so the assignment is one of `Heights.HCons` (`hcons_of`), and
`verify_complete` gives `verify_accepts`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel Cedarx
open CedarxProofs.Heights CedarxProofs.HBlk

namespace CedarxProofs.HVerify

theorem shape_eff_succ {i : Instr} {op : prog.Op} (h : Shape i op) :
    effN op = eff i ∧ ∀ pc s, SuccOf op pc s ↔ s ∈ succs pc i := by
  cases h <;> refine ⟨?_, fun pc s => ?_⟩ <;>
    simp [effN, eff, SuccOf, succN, TblTarget, succs, effExt, *]
  all_goals exact or_congr Iff.rfl (by
    constructor <;> rintro ⟨a, b, hx, h⟩ <;> exact ⟨a, b, hx, h.symm⟩)

theorem opOk_of_oprel {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {op : prog.Op}
    (h : OpRel li la i op) {k : Nat} (hk : OkI i k) : OpOk op k := by
  cases h
  case hasAttrs a as' chain hc =>
    have := congrArg List.length hc
    simp only [List.length_map, List.length_cons] at this
    show 0 < chain.length
    simp only [alloc.vec.Vec.length]; omega
  case mkRecord ks mk hw =>
    obtain ⟨hn, hR⟩ := hw
    have hR' := hR (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
    refine ⟨?_, fun j hj => ?_⟩
    · have := hR'.len; simpa [alloc.vec.Vec.length] using this.symm
    · have := hR'.lt j hj; omega
  all_goals first | trivial | exact hk

/-- A height assignment of the instructions gives one of the Rust instructions that pair with
    them. -/
theorem hcons_of {ops : alloc.vec.Vec prog.Op} {c : List Instr} {li : alloc.vec.Vec Std.U8}
    {la : Array UInt32}
    (hsim : ∀ (pc : Nat) (i : Instr) (op : prog.Op), c[pc]? = some i → ops.val[pc]? = some op → OpRel li la i op)
    (hlen : c.length = ops.val.length) (hn : ops.val.length < NOH) (hpos : 0 < c.length)
    (cl : Closed 0 c (0 + c.length) (fun _ => False)) (hw : Hw 0 c (some 0) none) :
    ∃ H, HCons ops.val H := by
  obtain ⟨H, h0, hend, hok⟩ := hw
  simp only [Nat.zero_add] at hend cl
  refine ⟨fun pc => if pc < ops.val.length then H pc else none, hlen ▸ hpos, hn, ?_, ?_⟩
  · simp only [show 0 < ops.val.length by omega, ↓reduceIte]; exact h0
  · intro pc op k hop hk
    have hpc : pc < ops.val.length := by
      by_contra hc; simp [hc] at hk
    simp only [hpc, ↓reduceIte] at hk
    have hi : c[pc]? = some c[pc] := List.getElem?_eq_getElem (by omega)
    have hsh := (OpRel.shape (hsim pc _ op hi hop))
    obtain ⟨hE, hS⟩ := shape_eff_succ hsh
    obtain ⟨a, b, hs⟩ := hok pc _ hi k (by simpa using hk)
    simp only [Nat.zero_add] at a b hs
    refine ⟨opOk_of_oprel (hsim pc _ op hi hop) a, by rw [hE]; exact b, fun s hs' => ?_⟩
    obtain ⟨h1, h2⟩ := hs s ((hS pc s).1 hs')
    have hle : s ≤ c.length := by
      rcases cl pc _ s hi (by simpa using (hS pc s).1 hs') with h | h
      · simpa using h
      · exact h.elim
    have hlt : s < ops.val.length := by
      rcases Nat.lt_or_ge s ops.val.length with h | h
      · exact h
      · exfalso
        have : s = c.length := by omega
        subst this
        rw [hend] at h2; cases h2
    refine ⟨h1, hlt, ?_⟩
    simp only [hlt, ↓reduceIte, hE]; exact h2

/-- **`verify` accepts the instructions of a compiled program.** `ops` pair with the instructions
    `c`, which have heights from 0, and nothing falls through past the end. -/
theorem verify_accepts {ops : alloc.vec.Vec prog.Op} {c : List Instr} {li : alloc.vec.Vec Std.U8}
    {la : Array UInt32} (lits : alloc.vec.Vec Std.U8)
    (hsim : ∀ (pc : Nat) (i : Instr) (op : prog.Op), c[pc]? = some i → ops.val[pc]? = some op → OpRel li la i op)
    (hlen : c.length = ops.val.length) (hn : ops.val.length < NOH) (hpos : 0 < c.length)
    (cl : Closed 0 c (0 + c.length) (fun _ => False)) (hw : Hw 0 c (some 0) none) :
    prog.verify ops lits ⦃ r => ∃ p, r = .Ok p ⦄ := by
  obtain ⟨H, hc⟩ := hcons_of hsim hlen hn hpos cl hw
  exact verify_complete H ops lits hc

end CedarxProofs.HVerify
