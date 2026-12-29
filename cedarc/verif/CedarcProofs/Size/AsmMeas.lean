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
import CedarcProofs.Size.AsmInv
import CedarcProofs.Complete.Encoder.CompJumps

/-!
# Size of the assembler and of the program compiler

We bound the instructions and the literal table that the assembler `IR.asm lits base c`
produces: every instruction has atoms at most `codeAtomMax c` and jump targets at most `base`
plus the length of the code, and the literal table grows by at most the length of the code plus
`uidCount c` literals, each with atoms at most `codeAtomMax c` (`asm_inv`). From it we prove the
interface `AsmAtomBound` (`asm_atom_bound`) and the bounds on the literal table
(`asm_lits_size_le`, `asm_keyMax_le`). We then bound the measures of the assembler and of the
program compiler, `asmMeas #[] 0 c` and `progMeas ets nres c`, by monotone functions of the
measures of the code `c`: its instruction bound `IR.bound c`, the number of uids of its `uidIn`
nodes `uidCount c`, the largest depth of its expressions `exprMax mdepth c` and its atom measure
`codeAtomMax c` (`asmMeas_le`, `progMeas_le`).
-/

open Cedar.Spec Cedar.Data
open Cedarx
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

open SzA

/-! ### The assembler -/

/-- For every successful `IR.asm lits base c = .ok (L, code)`, every instruction of `code` has
    atoms at most `codeAtomMax c` and jump targets at most `base + code.length`, and `L`
    extends `lits` by at most `code.length + uidCount c` literals, each with atoms at most
    `codeAtomMax c`. -/
theorem asm_inv {c : Code} {lits : Array Lit} {base : Nat} {L : Array Lit} {code : List Instr}
    (h : IR.asm lits base c = .ok (L, code)) :
    (∀ i ∈ code, InsOk (codeAtomMax c) (base + code.length) i) ∧
      LitsOk (codeAtomMax c) lits L (code.length + uidCount c) := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have r := asmX_inv c h₁
  refine ⟨withHead_ok r (fun hh => by
    cases c <;> simp [headLen] at hh; exact (codeAtomMax_uidIn ..).1), ?_⟩
  exact r.2.2.2.2.mono (Nat.le_refl _) (by rw [withHead_len]; omega)

/-- **`AsmAtomBound`.** For every code `c` with `IR.asm #[] 0 c = .ok (L, code)`, every
    instruction of `code` and every literal of `L` has atoms at most `codeAtomMax c`, and every
    jump target of an instruction of `code` is at most `code.length`. -/
theorem asm_atom_bound : AsmAtomBound := by
  intro c L code h
  obtain ⟨p, q⟩ := asm_inv h
  refine ⟨fun i hi => (p i hi).1, fun l hl => ?_, fun i hi t ht => by
    have := (p i hi).2 t ht; omega⟩
  rcases q.2 l hl with h | h
  · simp at h
  · exact h

/-- For every successful `IR.asm lits base c = .ok (L, code)`, the table `L` has at most
    `lits.size + IR.bound c + uidCount c` literals. -/
theorem asm_lits_size_le {c : Code} {lits : Array Lit} {base : Nat} {L : Array Lit}
    {code : List Instr} (h : IR.asm lits base c = .ok (L, code)) :
    L.size ≤ lits.size + IR.bound c + uidCount c := by
  have := (asm_inv h).2.1
  have := asm_length c h
  omega

namespace SzA

theorem litKeySize_le_litAtomMax (l : Lit) : litKeySize l ≤ litAtomMax l := by
  cases l <;> simp [litKeySize, litAtomMax, uidAtom]

theorem map_foldr_max_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ B) → (l.map f).foldr max 0 ≤ B
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    have := map_foldr_max_le f B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    omega

end SzA

/-- For every successful `IR.asm lits base c = .ok (L, code)`, the largest uid key of `L` is at
    most `max (keyMax lits) (codeAtomMax c)`. -/
theorem asm_keyMax_le {c : Code} {lits : Array Lit} {base : Nat} {L : Array Lit}
    {code : List Instr} (h : IR.asm lits base c = .ok (L, code)) :
    keyMax L ≤ max (keyMax lits) (codeAtomMax c) := by
  unfold keyMax
  refine map_foldr_max_le _ _ _ (fun l hl => ?_)
  rcases (asm_inv h).2.2 l hl with h | h
  · have := keyMax_mem h; unfold keyMax at this; omega
  · have := litKeySize_le_litAtomMax l; omega

/-- Returns the bound on the measure of the assembler `asmMeas #[] 0 c` from an instruction
    bound `b`, a uid count `u`, an expression depth `d` and an atom measure `a`:
    `max b (max (b + u + 1) (max a (max u d)))`. -/
def asmBound (b u d a : Nat) : Nat := max b (max (b + u + 1) (max a (max u d)))

theorem asmBound_mono {b u d a b' u' d' a' : Nat} (hb : b ≤ b') (hu : u ≤ u') (hd : d ≤ d')
    (ha : a ≤ a') : asmBound b u d a ≤ asmBound b' u' d' a' := by
  unfold asmBound; omega

/-- For every expression measure `MC`, literal table `lits`, base and code `c`, the measure
    `asmMeasOf MC lits base c` is at most the maximum of `base + IR.bound c`,
    `lits.size + IR.bound c + uidCount c + 1`, `keyMax lits`, `codeAtomMax c`, `uidCount c` and
    `exprMax MC c`. -/
theorem asmMeasOf_le (MC : Merged.MTypedExpr → Nat) (lits : Array Lit) (base : Nat) (c : Code) :
    asmMeasOf MC lits base c ≤ max (base + IR.bound c) (max (lits.size + IR.bound c + uidCount c + 1)
      (max (max (keyMax lits) (codeAtomMax c)) (max (uidCount c) (exprMax MC c)))) := by
  unfold asmMeasOf
  split
  · rename_i L code h
    have := asm_length c h
    have := asm_lits_size_le h
    have := asm_keyMax_le h
    omega
  · exact Nat.zero_le _

/-- For every code `c`, the measure of the assembler `asmMeas #[] 0 c` is at most
    `asmBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c)`. -/
theorem asmMeas_le (c : Code) :
    asmMeas #[] 0 c ≤ asmBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) := by
  have h := asmMeasOf_le mdepth #[] 0 c
  have hk : keyMax (#[] : Array Lit) = 0 := rfl
  simp only [hk, Array.size_empty] at h
  show asmMeasOf mdepth #[] 0 c ≤ _
  unfold asmBound
  omega

/-! ### The packer -/

namespace SzA

theorem pushStr_size (a : Packed.Arena) (s : String) :
    (a.pushStr s).1.data.size = a.data.size + 5 + s.toUTF8.size := by
  simp [Packed.Arena.pushStr, Packed.pushU8, Packed.pushU32, Packed.pushBytes, ByteArray.size_push,
    ByteArray.size_append]

theorem pushUid_size (a : Packed.Arena) (t e : String) :
    (a.pushUid t e).1.data.size = a.data.size + 9 + t.toUTF8.size + e.toUTF8.size := by
  simp [Packed.Arena.pushUid, Packed.pushU8, Packed.pushU32, Packed.pushBytes, ByteArray.size_push,
    ByteArray.size_append]
  omega

theorem pushIpNet_size (a : Packed.Arena) (ip : Ext.IPAddr.IPNet) :
    (a.pushIpNet ip).1.data.size = a.data.size + 19 := by
  unfold Packed.Arena.pushIpNet
  simp [Packed.Arena.pushIp, Packed.pushU8, Packed.pushU64, ByteArray.size_push]

/-- For every arena `a`, reference array `refs` and literals `ls` whose atoms are at most `B`,
    seeding `ls` adds at most `ls.length * (B + 16)` bytes to `a`. -/
theorem seedLitsList_size_le (B : Nat) : ∀ (ls : List Lit) (a : Packed.Arena) (refs : Array Packed.Ref),
    (∀ l ∈ ls, litAtomMax l ≤ B) →
    (Packed.seedLitsList a refs ls).1.data.size ≤ a.data.size + ls.length * (B + 16)
  | [], a, refs, _ => by simp [Packed.seedLitsList]
  | l :: ls, a, refs, h => by
    have hl := h l (List.mem_cons_self ..)
    have ih := fun a refs => seedLitsList_size_le B ls a refs
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases l with
    | str s =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushStr s).1 (refs.push (a.pushStr s).2)
      rw [pushStr_size] at this
      simp only [litAtomMax, strAtom] at hl
      simp only [List.length_cons, Nat.add_mul]
      omega
    | uid u =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushUid (Packed.encName u.ty) u.eid).1
        (refs.push (a.pushUid (Packed.encName u.ty) u.eid).2)
      rw [pushUid_size] at this
      simp only [litAtomMax, uidAtom] at hl
      simp only [List.length_cons, Nat.add_mul]
      omega
    | ip net =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushIpNet net).1 (refs.push (a.pushIpNet net).2)
      rw [pushIpNet_size] at this
      simp only [litAtomMax, ipAtom] at hl
      simp only [List.length_cons, Nat.add_mul]
      omega

end SzA

/-- For every literal table `L`, the arena of `seedLits L` has at most
    `L.size * (litsAtomMax L + 16)` bytes. -/
theorem seedLits_size_le (L : Array Lit) :
    (Packed.seedLits L).1.data.size ≤ L.size * (litsAtomMax L + 16) := by
  have := seedLitsList_size_le (litsAtomMax L) L.toList {} #[] (fun l hl => litsAtomMax_mem hl)
  have h0 : ({} : Packed.Arena).data.size = 0 := rfl
  rw [h0, Array.length_toList] at this
  simpa [Packed.seedLits] using this

namespace SzA

/-- For every arena `a`, reference array `refs` and literals `ls` whose atoms are at most `B`,
    seeding `ls` adds at most `ls.length * (B + 5)` bytes to `a`: a string adds 5 bytes to its
    atom, a uid 1 byte, and an IP address 19 bytes, which is less than its atom `ipAtom`. -/
theorem seedLitsList_size_le5 (B : Nat) : ∀ (ls : List Lit) (a : Packed.Arena) (refs : Array Packed.Ref),
    (∀ l ∈ ls, litAtomMax l ≤ B) →
    (Packed.seedLitsList a refs ls).1.data.size ≤ a.data.size + ls.length * (B + 5)
  | [], a, refs, _ => by simp [Packed.seedLitsList]
  | l :: ls, a, refs, h => by
    have hl := h l (List.mem_cons_self ..)
    have ih := fun a refs => seedLitsList_size_le5 B ls a refs
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases l with
    | str s =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushStr s).1 (refs.push (a.pushStr s).2)
      rw [pushStr_size] at this
      simp only [litAtomMax, strAtom] at hl
      simp only [List.length_cons, Nat.add_mul]
      omega
    | uid u =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushUid (Packed.encName u.ty) u.eid).1
        (refs.push (a.pushUid (Packed.encName u.ty) u.eid).2)
      rw [pushUid_size] at this
      simp only [litAtomMax, uidAtom] at hl
      simp only [List.length_cons, Nat.add_mul]
      omega
    | ip net =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushIpNet net).1 (refs.push (a.pushIpNet net).2)
      rw [pushIpNet_size] at this
      simp only [litAtomMax, ipAtom] at hl
      simp only [List.length_cons, Nat.add_mul]
      omega

end SzA

/-- For every literal table `L`, the arena of `seedLits L` has at most
    `L.size * (litsAtomMax L + 5)` bytes. -/
theorem seedLits_size_le5 (L : Array Lit) :
    (Packed.seedLits L).1.data.size ≤ L.size * (litsAtomMax L + 5) := by
  have := SzA.seedLitsList_size_le5 (litsAtomMax L) L.toList {} #[]
    (fun l hl => litsAtomMax_mem hl)
  have h0 : ({} : Packed.Arena).data.size = 0 := rfl
  rw [h0, Array.length_toList] at this
  simpa [Packed.seedLits] using this

namespace SzA

theorem instrAtomMax_resolveHint_remapInstr (ets : Cedar.Validation.EntitySchema) (f : Nat → Nat)
    (i : Instr) : instrAtomMax (resolveHint ets (Steps.remapInstr f i)) = instrAtomMax i := by
  cases i with
  | getAttr a hint => cases hint <;> simp [Steps.remapInstr, resolveHint, instrAtomMax]
  | _ => simp [Steps.remapInstr, resolveHint, instrAtomMax]

theorem mem_keptList {β : Type} {keep : Nat → Bool} {h : Nat → β} {n : Nat} {x : β}
    (hx : x ∈ Steps.keptList keep h n) : ∃ p < n, x = h p := by
  simp only [Steps.keptList, List.mem_filterMap, List.mem_range] at hx
  obtain ⟨p, hp, hx⟩ := hx
  split at hx
  · exact ⟨p, hp, (Option.some.inj hx).symm⟩
  · cases hx

end SzA

/-- For every compiled program `cp` and entity schema `ets`, every instruction of
    `(resolveHints ets (Steps.progCode cp)).instrs` has the atoms of an instruction of
    `cp.instrs`. -/
theorem progCode_instrs_atoms (ets : Cedar.Validation.EntitySchema) (cp : CompiledProg) :
    ∀ i ∈ (resolveHints ets (Steps.progCode cp)).instrs.toList,
      ∃ j ∈ cp.instrs.toList, instrAtomMax i = instrAtomMax j := by
  intro i hi
  simp only [resolveHints, Array.toList_map, List.mem_map] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  simp only [Steps.progCode, Steps.dropNopJumps, Steps.deleteAt] at hk
  rw [Array.mem_toList_iff, List.mem_toArray] at hk
  obtain ⟨p, hp, rfl⟩ := mem_keptList hk
  refine ⟨cp.instrs.getD p default, ?_, instrAtomMax_resolveHint_remapInstr ..⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp]
  exact Array.getElem_mem_toList hp

/-- For every successful `IR.assemble nres c = .ok cp` and every entity schema `ets`, the
    largest name of an `isType` instruction of `(resolveHints ets (Steps.progCode cp)).instrs`
    is at most `codeAtomMax c`. -/
theorem isTypeMax_le {nres : Nat} {c : Code} {cp : CompiledProg} (h : IR.assemble nres c = .ok cp)
    (ets : Cedar.Validation.EntitySchema) :
    isTypeMax (resolveHints ets (Steps.progCode cp)).instrs ≤ codeAtomMax c := by
  simp only [IR.assemble] at h
  obtain ⟨⟨L, code⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  obtain ⟨p, -, -⟩ := asm_atom_bound c L code h₁
  unfold isTypeMax
  refine map_foldr_max_le _ _ _ (fun i hi => ?_)
  obtain ⟨j, hj, he⟩ := progCode_instrs_atoms ets _ i hi
  have := p j (by simpa using hj)
  rw [← he] at this
  cases i <;> simp [instrAtomMax, tyAtom] at this ⊢; omega

/-- The literal table of the program after the steps and the hints is the literal table of the
    assembled program. -/
theorem resolveHints_progCode_lits (ets : Cedar.Validation.EntitySchema) (cp : CompiledProg) :
    (resolveHints ets (Steps.progCode cp)).lits = cp.lits := rfl

/-- Returns the bound on the measure of the program compiler `progMeas ets nres c` from an
    instruction bound `b`, a uid count `u`, an expression depth `d` and an atom measure `a`: the
    maximum of `asmBound b u d a`, `b + 1` and the arena bound `(b + u) * (a + 16)`. -/
def progBound (b u d a : Nat) : Nat := max (asmBound b u d a) (max (b + 1) ((b + u) * (a + 16)))

theorem progBound_mono {b u d a b' u' d' a' : Nat} (hb : b ≤ b') (hu : u ≤ u') (hd : d ≤ d')
    (ha : a ≤ a') : progBound b u d a ≤ progBound b' u' d' a' := by
  have := asmBound_mono hb hu hd ha
  have : (b + u) * (a + 16) ≤ (b' + u') * (a' + 16) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold progBound; omega

/-- For every entity schema `ets`, number of result slots `nres` and code `c`, the measure of
    the program compiler `progMeas ets nres c` is at most
    `progBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c)`. -/
theorem progMeas_le (ets : Cedar.Validation.EntitySchema) (nres : Nat) (c : Code) :
    progMeas ets nres c ≤ progBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) := by
  show progMeasOf asmMeas ets nres c ≤ _
  unfold progMeasOf
  split
  · rename_i cp hcp
    have h1 := asmMeas_le c
    have h2 := assemble_length hcp
    have h3 := isTypeMax_le hcp ets
    rw [resolveHints_progCode_lits]
    have h4 := seedLits_size_le cp.lits
    simp only [IR.assemble] at hcp
    obtain ⟨⟨L, code⟩, h₁, h⟩ := except_bind_ok_iff.1 hcp
    simp only [Except.ok.injEq] at h
    subst h
    have h5 : L.size ≤ IR.bound c + uidCount c := by
      have := asm_lits_size_le h₁; simpa using this
    have h6 : litsAtomMax L ≤ codeAtomMax c :=
      (foldr_max_le litAtomMax _ _).2 (asm_atom_bound c L code h₁).2.1
    have h7 : L.size * (litsAtomMax L + 16) ≤ (IR.bound c + uidCount c) * (codeAtomMax c + 16) :=
      Nat.mul_le_mul h5 (by omega)
    have hP1 : asmBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) ≤
        progBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) :=
      Nat.le_max_left _ _
    have hP2 : IR.bound c + 1 ≤ progBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) := by
      unfold progBound; omega
    have hP3 : (IR.bound c + uidCount c) * (codeAtomMax c + 16) ≤
        progBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) := by
      unfold progBound; omega
    have hP4 : codeAtomMax c ≤ progBound (IR.bound c) (uidCount c) (exprMax mdepth c) (codeAtomMax c) := by
      unfold progBound asmBound; omega
    refine Nat.max_le.2 ⟨Nat.le_trans h1 hP1, Nat.max_le.2 ⟨by omega,
      Nat.max_le.2 ⟨Nat.le_trans h4 (Nat.le_trans h7 hP3), Nat.le_trans h3 hP4⟩⟩⟩
  · exact Nat.zero_le _

end CedarcProofs
