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
import CedarcProofs.Complete.Encoder.Asm
import CedarcProofs.Total.Prog
import CedarcProofs.Total.LoadSeed

/-!
# Completeness of the program compiler

`prog.compile_prog` (`prog.rs`): the assembler, the removal of the jumps to the next
instruction (`drop_nop_jumps`), the attribute hints (`resolve_hints`) and the packing
(`to_packed_prog`). The size conditions of `drop_nop_jumps` (fewer than `Usize.max`
instructions) and of `to_packed_prog` (the literal arena and the names of the `isType`
instructions fit in a `Vec`) are part of the measure `progMeasOf`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

/-- Returns the largest size of the name (`encName`) of an `isType` instruction of `is`, and 0
    when there is none. -/
def isTypeMax (is : Array Cedarx.Instr) : Nat :=
  (is.toList.map fun i => match i with
    | .isType n => (Cedarx.Packed.encName n).toUTF8.size
    | _ => 0).foldr max 0

/-- Returns the measure of `compile_prog` at the Lean arguments of `compileProg ets nres c`: the
    maximum of the measure `M` of the assembler at `asm #[] 0 c`, the number of instructions
    of the assembled program plus one, the size of the literal arena of the program after the
    steps and the hints (`seedLits`), and the largest name of its `isType` instructions; 0
    when `IR.assemble` returns an error. -/
def progMeasOf (M : Array Cedarx.Lit → Nat → Code → Nat) (ets : Cedar.Validation.EntitySchema) (nres : Nat)
    (c : Code) : Nat :=
  match IR.assemble nres c with
  | .ok cp => max (M #[] 0 c) (max (cp.instrs.size + 1)
      (max (Cedarx.Packed.seedLits (resolveHints ets (Steps.progCode cp)).lits).1.data.size
        (isTypeMax (resolveHints ets (Steps.progCode cp)).instrs)))
  | .error _ => 0

theorem isTypeMax_mem {is : Array Cedarx.Instr} {n : Name} (h : Cedarx.Instr.isType n ∈ is.toList) :
    (Cedarx.Packed.encName n).toUTF8.size ≤ isTypeMax is :=
  le_foldr_max (List.mem_map.mpr ⟨_, h, rfl⟩)

/-- **Completeness of `compile_prog`**, given the completeness of the assembler with the
    measure `M`: for every Rust entity schema `ets` and IR code `c` related to the Lean `ets'`
    and `c'`, if `compileProg ets' nres c'` returns and `progMeasOf M ets' nres c'` is at most
    `Usize.max`, then `compile_prog ets nres c` returns `Ok`. -/
theorem compile_prog_complete_of {M : Array Cedarx.Lit → Nat → Code → Nat} (hA : AsmComplete M) :
    CompileProgComplete (progMeasOf M) := by
  intro ets ets' he c c' hc nres hL hfit
  obtain ⟨q, hq⟩ := hL
  unfold compileProg assembleProg at hq
  obtain ⟨cp, hcp, -⟩ := except_bind_ok_iff.1 hq
  obtain ⟨cp0, hcp0, hcp⟩ := except_bind_ok_iff.1 hcp
  simp only [Except.ok.injEq] at hcp; subst hcp
  have hm : progMeasOf M ets' nres.val c' = max (M #[] 0 c') (max (cp0.instrs.size + 1)
      (max (Cedarx.Packed.seedLits (resolveHints ets' (Steps.progCode cp0)).lits).1.data.size
        (isTypeMax (resolveHints ets' (Steps.progCode cp0)).instrs))) := by
    unfold progMeasOf; rw [hcp0]
  have epc : Steps.progCode cp0 = Steps.dropNopJumps cp0 := rfl
  rw [epc] at hm
  rw [hm] at hfit
  have hasm : ∃ q, IR.asm #[] (0#usize : Usize).val c' = .ok q := by
    unfold IR.assemble at hcp0
    obtain ⟨p, hp, -⟩ := except_bind_ok_iff.1 hcp0
    exact ⟨p, hp⟩
  obtain ⟨r1, hr1⟩ := hA hc (lits := alloc.vec.Vec.new _) (lits' := #[])
    (show RLits (alloc.vec.Vec.new _) #[] from List.Forall₂.nil) 0#usize hasm (by simpa using (by omega : M #[] 0 c' ≤ Usize.max))
  have hra : ∃ a, cedarc_kernel.assemble.assemble nres c = ok (.Ok a) := by
    unfold cedarc_kernel.assemble.assemble
    rw [hr1, Std.bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := hra
  obtain ⟨cp1, hcp1, hra⟩ := assemble_rel hc nres ha
  rw [hcp0] at hcp1
  cases eok_inj hcp1
  have hlen : a.instrs.val.length < Usize.max := by
    have := hra.1.length_eq; simp at this; omega
  obtain ⟨d, hd, -⟩ := spec_ok_exists (drop_nop_jumps_spec a hlen)
  have hrd := drop_nop_jumps_rel hra hd
  obtain ⟨h1, hh1, -⟩ := spec_ok_exists (resolve_hints_spec ets d)
  have hrh := resolve_hints_rel he hrd hh1
  obtain ⟨⟨pp, pa⟩, hpa⟩ := to_packed_prog_total hrh (by omega) (by
    intro n hn
    have := isTypeMax_mem hn
    omega)
  unfold cedarc_kernel.prog.compile_prog cedarc_kernel.steps.prog_code
    cedarc_kernel.steps.drop_nop_jumps_step
  simp only [ha, Std.bind_ok, hd, hh1, hpa]
  exact ⟨_, rfl⟩

end CedarcProofs
