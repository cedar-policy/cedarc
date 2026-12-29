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
import CedarcProofs.Complete.Encoder.Wire
import CedarcProofs.Total.Wire

/-!
# Success of the Lean writer of programs

The Lean writer (`Wire.lean`) fails when a number it writes as a `u32` does not fit, on an
`errhlt` of a CST error and on a `jmpact` on the context. We define, for each writer, a
*wire measure* `w…` that bounds both the numbers it writes as `u32` and the number of bytes it
appends, and prove that the writer returns when the measure is below `2^32` and the program
has the shape the writer accepts (`ProgShape`).
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (Pattern PatElem)
open Cedarx Cedarx.Packed
namespace CedarcProofs

/-- The wire measure of a string: its length and its bytes. -/
def wStr (s : String) : Nat := 4 + s.toUTF8.size

/-- The wire measure of a list of strings. -/
def wStrs (ss : List String) : Nat := 4 + ss.length + (ss.map wStr).sum

def wPatElem : PatElem → Nat
  | .star => 1
  | .justChar _ => 5

/-- The wire measure of a pattern. -/
def wPat (p : Pattern) : Nat := 4 + p.length + (p.map wPatElem).sum

def wOptElem : Option String → Nat
  | none => 1
  | some s => 1 + wStr s

/-- The wire measure of a list of optional strings. -/
def wOpt (ks : List (Option String)) : Nat := 4 + ks.length + (ks.map wOptElem).sum

/-- The wire measure of the table of a `jmpact`: eight bytes per entry. -/
def wEnt (tbl : List (Ref × Nat)) : Nat := (tbl.map fun (_ : Ref × Nat) => 8).sum

/-- The wire measure of an instruction: its opcode, its operands, and the length of each list
    it writes. The numbers it writes as `u32` that are not lengths are bounded by `instrNum`. -/
def wInstr : PInstr → Nat
  | .pshbol _ => 2
  | .pshint _ => 9
  | .pshnum _ _ => 10
  | .pshref _ _ => 6
  | .ldvar_ _ => 2
  | .jmpalw _ => 5
  | .jmpfal _ => 5
  | .jmptru _ => 5
  | .mkset_ _ => 5
  | .iprnge _ => 5
  | .setres _ => 5
  | .seterr _ => 5
  | .trybeg _ => 5
  | .pickst _ => 5
  | .dupcel _ => 5
  | .istype e => 1 + wStr e
  | .strlik p => 1 + wPat p
  | .getatr a _ => 5 + wStr a
  | .hasatr a => 1 + wStr a
  | .hasatc a a2 => 1 + wStrs (a :: a2)
  | .mkrec_ ks => 1 + wOpt ks
  | .errhlt _ => 2
  | .jmpact _ tbl _ => 10 + tbl.length + wEnt tbl
  | _ => 1

/-- Returns the largest number that the Lean writer writes as a `u32` for an operand of the
    instruction `i` that is neither a length nor the word of an attribute hint: a jump target
    (with every target of the table of a `jmpact`), a count, a slot or a depth; 0 if there is
    none. The word of an attribute hint is not a size; `InstrShape` requires it to be below
    `2^32`. -/
def instrNum : PInstr → Nat
  | .jmpalw t | .jmpfal t | .jmptru t | .mkset_ t | .iprnge t | .setres t | .seterr t
  | .trybeg t | .pickst t | .dupcel t => t
  | .jmpact _ tbl d => max d (tbl.foldr (fun e n => max e.2 n) 0)
  | _ => 0

theorem le_foldr_max_of_mem {β : Type} (f : β → Nat) :
    ∀ {l : List β} {x : β}, x ∈ l → f x ≤ l.foldr (fun y n => max (f y) n) 0
  | _ :: _, _, .head _ => by simp only [List.foldr_cons]; omega
  | _ :: l, x, .tail _ h => by
    have := le_foldr_max_of_mem f (l := l) h
    simp only [List.foldr_cons]; omega

/-- An instruction that the Lean writer accepts: an `errhlt` of an AST error, no `jmpact` on
    the context, and a `getatr` whose hint word is below `2^32`. -/
def InstrShape (i : PInstr) : Prop :=
  (∀ e, i = .errhlt e → isAstError e = true) ∧ (∀ tbl d, i ≠ .jmpact .context tbl d) ∧
    (∀ a g, i = .getatr a g → g < 4294967296)

/-- The wire measure of a program and its arena: the bytes of the arena, the number of
    instructions, the sum of their wire measures and the largest of their `instrNum`. -/
def wProgram (prog : PProgram) (a : Arena) : Nat :=
  8 + a.data.size + prog.size + (prog.toList.map wInstr).sum +
    prog.toList.foldr (fun i n => max (instrNum i) n) 0

/-- The wire measure of a packed program. -/
def wProg (p : PProg) : Nat := 4 + p.nres + wProgram p.prog p.arena

/-- Every instruction of the program is accepted by the Lean writer. -/
def ProgShape (p : PProg) : Prop := ∀ i ∈ p.prog.toList, InstrShape i

theorem u32_fit (b : ByteArray) {n : Nat} (h : n < 4294967296) :
    (wire% u32) b n = .ok (pushU32 b n.toUInt32) := by
  wire_delta u32; simp [h]

theorem str_fit (b : ByteArray) {s : String} (h : wStr s < 4294967296) :
    ∃ y, (wire% str) b s = .ok y ∧ y.size = b.size + wStr s := by
  wire_delta str
  dsimp only
  rw [u32_fit _ (by unfold wStr at h; omega)]
  refine ⟨_, rfl, ?_⟩
  simp [size_pushBytes, size_pushU32, wStr]; omega

/-- `foldE f` returns when every step returns and appends at most its measure, and the sum
    of the measures is below `2^32`. -/
theorem foldE_fit_mem {β : Type} (f : ByteArray → β → Except String ByteArray) (W : β → Nat) :
    ∀ (l : List β), (∀ x ∈ l, ∀ b, W x < 4294967296 → ∃ y, f b x = .ok y ∧ y.size ≤ b.size + W x) →
    ∀ b, (l.map W).sum < 4294967296 →
      ∃ y, foldE f b l = .ok y ∧ y.size ≤ b.size + (l.map W).sum
  | [], _, b, _ => ⟨b, rfl, by simp⟩
  | x :: l, hf, b, h => by
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨y1, hy1, e1⟩ := hf x (by simp) b (by omega)
    obtain ⟨y2, hy2, e2⟩ := foldE_fit_mem f W l (fun x hx => hf x (by simp [hx])) y1 (by omega)
    refine ⟨y2, ?_, ?_⟩
    · simp only [foldE, hy1, Except.bind]; exact hy2
    · simp only [List.map_cons, List.sum_cons]; omega

theorem foldE_fit {β : Type} (f : ByteArray → β → Except String ByteArray) (W : β → Nat)
    (hf : ∀ b x, W x < 4294967296 → ∃ y, f b x = .ok y ∧ y.size ≤ b.size + W x)
    (l : List β) (b : ByteArray) (h : (l.map W).sum < 4294967296) :
    ∃ y, foldE f b l = .ok y ∧ y.size ≤ b.size + (l.map W).sum :=
  foldE_fit_mem f W l (fun x _ b hx => hf b x hx) b h

theorem patStep_fit (b : ByteArray) (e : PatElem) (h : wPatElem e < 4294967296) :
    ∃ y, patStep b e = .ok y ∧ y.size ≤ b.size + wPatElem e := by
  cases e with
  | star => exact ⟨_, rfl, by simp [size_pushU8, wPatElem]⟩
  | justChar c =>
    simp only [patStep]
    rw [u32_fit _ c.val.toNat_lt]
    exact ⟨_, rfl, by simp [size_pushU8, size_pushU32, wPatElem]⟩

theorem pattern_fit (b : ByteArray) (p : Pattern) (h : wPat p < 4294967296) :
    ∃ y, (wire% pattern) b p = .ok y ∧ y.size ≤ b.size + wPat p := by
  rw [pattern_eq, u32_fit _ (by unfold wPat at h; omega)]
  obtain ⟨y, hy, e⟩ := foldE_fit patStep wPatElem patStep_fit p _ (by unfold wPat at h; omega)
  refine ⟨y, by simpa [Except.bind] using hy, ?_⟩
  rw [size_pushU32] at e; unfold wPat; omega

theorem strs_fit (b : ByteArray) (ss : List String) (h : wStrs ss < 4294967296) :
    ∃ y, (wire% strs) b ss = .ok y ∧ y.size ≤ b.size + wStrs ss := by
  rw [strs_eq, u32_fit _ (by unfold wStrs at h; omega)]
  obtain ⟨y, hy, e⟩ := foldE_fit (wire% str) wStr (fun b s hs => by
    obtain ⟨y, hy, e⟩ := str_fit b hs; exact ⟨y, hy, by omega⟩) ss _ (by unfold wStrs at h; omega)
  refine ⟨y, by simpa [Except.bind] using hy, ?_⟩
  rw [size_pushU32] at e; unfold wStrs; omega

theorem optStep_fit (b : ByteArray) (k : Option String) (h : wOptElem k < 4294967296) :
    ∃ y, optStep b k = .ok y ∧ y.size ≤ b.size + wOptElem k := by
  cases k with
  | none => exact ⟨_, rfl, by simp [size_pushU8, wOptElem]⟩
  | some s =>
    simp only [optStep]
    obtain ⟨y, hy, e⟩ := str_fit (pushU8 b 1) (s := s) (by simp only [wOptElem] at h; omega)
    exact ⟨y, hy, by rw [e, size_pushU8]; simp only [wOptElem]; omega⟩

theorem optStrs_fit (b : ByteArray) (ks : List (Option String)) (h : wOpt ks < 4294967296) :
    ∃ y, (wire% optStrs) b ks = .ok y ∧ y.size ≤ b.size + wOpt ks := by
  rw [optStrs_eq, u32_fit _ (by unfold wOpt at h; omega)]
  obtain ⟨y, hy, e⟩ := foldE_fit optStep wOptElem optStep_fit ks _ (by unfold wOpt at h; omega)
  refine ⟨y, by simpa [Except.bind] using hy, ?_⟩
  rw [size_pushU32] at e; unfold wOpt; omega

theorem entries_fit (b : ByteArray) (tbl : List (Ref × Nat)) (hn : ∀ e ∈ tbl, e.2 < 4294967296)
    (h : wEnt tbl < 4294967296) :
    ∃ y, Wire.entries b tbl = .ok y ∧ y.size ≤ b.size + wEnt tbl := by
  rw [entries_eq]
  exact foldE_fit_mem entStep (fun (_ : Ref × Nat) => 8) tbl (fun e he b _ => by
    simp only [entStep]
    simp only [hn e he, ↓reduceIte]
    exact ⟨_, rfl, by rw [size_pushU32, size_pushU32]⟩) b h

/-- The Lean `encodeInstr` returns on an instruction of the accepted shape whose measure is below
    `2^32`, and appends at most its measure. -/
theorem encodeInstr_fit (b : ByteArray) (i : PInstr) (hs : InstrShape i)
    (hn : instrNum i < 4294967296) (h : wInstr i < 4294967296) :
    ∃ y, Wire.encodeInstr b i = .ok y ∧ y.size ≤ b.size + wInstr i := by
  cases i with
  | errhlt e =>
    simp only [Wire.encodeInstr, hs.1 e rfl, ↓reduceIte]
    exact ⟨_, rfl, by simp [size_pushU8, wInstr]⟩
  | jmpact v tbl d =>
    have hw : wInstr (.jmpact v tbl d) = 10 + tbl.length + wEnt tbl := rfl
    rw [hw] at h ⊢
    have hnd : d < 4294967296 := by simp only [instrNum] at hn; omega
    have hnt : ∀ e ∈ tbl, e.2 < 4294967296 := fun e he => by
      have := le_foldr_max_of_mem (fun e : Ref × Nat => e.2) he
      simp only [instrNum] at hn; omega
    cases v with
    | context => exact absurd rfl (hs.2.1 tbl d)
    | action =>
      simp only [Wire.encodeInstr]
      rw [u32_fit _ (by omega)]
      simp only [Bind.bind, Except.bind]
      obtain ⟨y1, hy1, e1⟩ := entries_fit (pushU32 (pushU8 b 56) tbl.length.toUInt32) tbl hnt (by omega)
      rw [hy1]; dsimp only
      rw [u32_fit _ (by omega)]
      exact ⟨_, rfl, by simp [size_pushU32, size_pushU8] at e1 ⊢; omega⟩
    | principal =>
      simp only [Wire.encodeInstr]
      rw [u32_fit _ (by omega)]
      simp only [Bind.bind, Except.bind]
      obtain ⟨y1, hy1, e1⟩ := entries_fit (pushU32 (pushU8 (pushU8 b 61) ((wire% varCode) .principal))
        tbl.length.toUInt32) tbl hnt (by omega)
      rw [hy1]; dsimp only
      rw [u32_fit _ (by omega)]
      exact ⟨_, rfl, by simp [size_pushU32, size_pushU8] at e1 ⊢; omega⟩
    | resource =>
      simp only [Wire.encodeInstr]
      rw [u32_fit _ (by omega)]
      simp only [Bind.bind, Except.bind]
      obtain ⟨y1, hy1, e1⟩ := entries_fit (pushU32 (pushU8 (pushU8 b 61) ((wire% varCode) .resource))
        tbl.length.toUInt32) tbl hnt (by omega)
      rw [hy1]; dsimp only
      rw [u32_fit _ (by omega)]
      exact ⟨_, rfl, by simp [size_pushU32, size_pushU8] at e1 ⊢; omega⟩
  | getatr a g =>
    simp only [Wire.encodeInstr]
    have hw : wInstr (.getatr a g) = 5 + wStr a := rfl
    rw [hw] at h ⊢
    obtain ⟨y1, hy1, e1⟩ := str_fit (pushU8 b 25) (s := a) (by omega)
    rw [hy1]; simp only [Bind.bind, Except.bind]
    rw [u32_fit _ (hs.2.2 a g rfl)]
    exact ⟨_, rfl, by simp [size_pushU32, size_pushU8] at e1 ⊢; omega⟩
  | istype e =>
    simp only [Wire.encodeInstr]
    obtain ⟨y1, hy1, e1⟩ := str_fit (pushU8 b 11) (s := e) (by simp only [wInstr] at h; omega)
    exact ⟨y1, hy1, by rw [e1, size_pushU8]; simp only [wInstr]; omega⟩
  | hasatr a =>
    simp only [Wire.encodeInstr]
    obtain ⟨y1, hy1, e1⟩ := str_fit (pushU8 b 26) (s := a) (by simp only [wInstr] at h; omega)
    exact ⟨y1, hy1, by rw [e1, size_pushU8]; simp only [wInstr]; omega⟩
  | strlik p =>
    simp only [Wire.encodeInstr]
    obtain ⟨y1, hy1, e1⟩ := pattern_fit (pushU8 b 12) p (by simp only [wInstr] at h; omega)
    exact ⟨y1, hy1, by rw [size_pushU8] at e1; simp only [wInstr]; omega⟩
  | hasatc a a2 =>
    simp only [Wire.encodeInstr]
    obtain ⟨y1, hy1, e1⟩ := strs_fit (pushU8 b 27) (a :: a2) (by simp only [wInstr] at h; omega)
    exact ⟨y1, hy1, by rw [size_pushU8] at e1; simp only [wInstr]; omega⟩
  | mkrec_ ks =>
    simp only [Wire.encodeInstr]
    obtain ⟨y1, hy1, e1⟩ := optStrs_fit (pushU8 b 29) ks (by simp only [wInstr] at h; omega)
    exact ⟨y1, hy1, by rw [size_pushU8] at e1; simp only [wInstr]; omega⟩
  | jmpalw t | jmpfal t | jmptru t | mkset_ t | iprnge t | setres t | seterr t | trybeg t
  | pickst t | dupcel t =>
    simp only [Wire.encodeInstr]
    simp only [instrNum] at hn
    rw [u32_fit _ hn]
    exact ⟨_, rfl, by simp [size_pushU32, size_pushU8, wInstr]⟩
  | _ =>
    simp only [Wire.encodeInstr]
    exact ⟨_, rfl, by simp [size_pushU8, size_pushI64, size_pushU32, wInstr]⟩

/-- The Lean `encodeProgram` returns on a program of the accepted shape whose measure is below
    `2^32`, and appends at most its measure. -/
theorem encodeProgram_fit (b : ByteArray) (prog : PProgram) (a : Arena)
    (hs : ∀ i ∈ prog.toList, InstrShape i) (h : wProgram prog a < 4294967296) :
    ∃ y, Wire.encodeProgram b prog a = .ok y ∧ y.size ≤ b.size + wProgram prog a := by
  unfold wProgram at h ⊢
  rw [encodeProgram_eq, u32_fit _ (by omega)]
  simp only [Except.bind]
  rw [u32_fit _ (by omega)]
  simp only
  obtain ⟨y, hy, e⟩ := foldE_fit_mem Wire.encodeInstr wInstr prog.toList
    (fun x hx b hw => encodeInstr_fit b x (hs x hx)
      (by have := le_foldr_max_of_mem instrNum hx; omega) hw)
    (pushU32 (pushBytes (pushU32 b a.data.size.toUInt32) a.data) prog.size.toUInt32) (by omega)
  refine ⟨y, hy, ?_⟩
  simp [size_pushU32, size_pushBytes] at e ⊢; omega

/-- The Lean `encodeProg` returns on a packed program of the accepted shape whose measure is
    below `2^32`, and appends at most its measure. -/
theorem encodeProg_fit (b : ByteArray) (p : PProg) (hs : ProgShape p) (h : wProg p < 4294967296) :
    ∃ y, Wire.encodeProg b p = .ok y ∧ y.size ≤ b.size + wProg p := by
  unfold wProg at h ⊢
  unfold Wire.encodeProg
  rw [u32_fit _ (by omega)]
  simp only [Bind.bind, Except.bind]
  obtain ⟨y, hy, e⟩ := encodeProgram_fit (pushU32 b p.nres.toUInt32) p.prog p.arena hs (by omega)
  exact ⟨y, hy, by rw [size_pushU32] at e; omega⟩

end CedarcProofs
