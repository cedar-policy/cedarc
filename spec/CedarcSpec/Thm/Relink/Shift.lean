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

/-
  CedarcSpec.Thm.Relink.Shift — the encoders of the wire format after a prefix.

  A copy of the lemmas of `cedarx/verif/KernelProofs/Shift.lean` (and of the
  recursive forms of `KernelProofs/DecodeInstr.lean` they use) needed here:
  `spec` cannot import `cedarx/verif`. The encoders of `CedarxSpec/Exec/Wire.lean`
  append to a buffer, and what they append does not depend on the buffer:
  `X ++ b` encodes as `b` does, after `X` (`*_shift`).
-/
module

public import CedarxSpec.Exec.Wire
import all CedarxSpec.Exec.Wire
import all CedarxSpec.Exec.Bytes

namespace Cedarc.Proof
open Cedarx.Packed
open Cedar.Spec (Pattern PatElem)

public theorem push_shift (X b : ByteArray) (x : UInt8) : (X ++ b).push x = X ++ b.push x := by
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.data_push, Array.push_append]

public theorem pushU8_shift (X b : ByteArray) (x : UInt8) : pushU8 (X ++ b) x = X ++ pushU8 b x :=
  push_shift X b x

public theorem pushU32_shift (X b : ByteArray) (x : UInt32) :
    pushU32 (X ++ b) x = X ++ pushU32 b x := by
  simp only [pushU32, push_shift]

public theorem pushU64_shift (X b : ByteArray) (x : UInt64) :
    pushU64 (X ++ b) x = X ++ pushU64 b x := by
  simp only [pushU64, push_shift]

public theorem pushI64_shift (X b : ByteArray) (x : Int64) :
    pushI64 (X ++ b) x = X ++ pushI64 b x :=
  pushU64_shift X b _

public theorem pushBytes_shift (X b c : ByteArray) : pushBytes (X ++ b) c = X ++ pushBytes b c := by
  apply ByteArray.ext
  simp [pushBytes, ByteArray.data_append, Array.append_assoc]

theorem u32_shift (X b : ByteArray) (n : Nat) :
    Wire.u32 (X ++ b) n = (X ++ ·) <$> Wire.u32 b n := by
  unfold Wire.u32
  split <;> simp [pushU32_shift, Functor.map, Except.map]

theorem str_shift (X b : ByteArray) (s : String) :
    Wire.str (X ++ b) s = (X ++ ·) <$> Wire.str b s := by
  unfold Wire.str
  dsimp only
  rw [u32_shift]
  cases Wire.u32 b s.toUTF8.size <;> simp [Functor.map, Except.map, Bind.bind, Except.bind,
    pushBytes_shift]

public theorem map_bind_except {α β γ : Type} (x : Except String α) (f : α → Except String β)
    (g : β → γ) : g <$> (x.bind f) = x.bind (fun a => g <$> f a) := by
  cases x <;> rfl

public theorem bind_map_except {α β γ : Type} (x : Except String α) (f : β → Except String γ)
    (g : α → β) : (g <$> x).bind f = x.bind (fun a => f (g a)) := by
  cases x <;> rfl

/-! ### The loop encoders as recursive functions -/

def patL : ByteArray → Pattern → Except String ByteArray
  | b, [] => .ok b
  | b, .star :: p => patL (pushU8 b 0) p
  | b, .justChar c :: p => (Wire.u32 (pushU8 b 1) c.val.toNat).bind (fun b => patL b p)

def strsL : ByteArray → List String → Except String ByteArray
  | b, [] => .ok b
  | b, s :: ss => (Wire.str b s).bind (fun b => strsL b ss)

def optL : ByteArray → List (Option String) → Except String ByteArray
  | b, [] => .ok b
  | b, none :: ks => optL (pushU8 b 0) ks
  | b, some s :: ks => (Wire.str (pushU8 b 1) s).bind (fun b => optL b ks)

def instrsL : ByteArray → List PInstr → Except String ByteArray
  | b, [] => .ok b
  | b, i :: is => (Wire.encodeInstr b i).bind (fun b => instrsL b is)

theorem pattern_eq (b : ByteArray) (p : Pattern) :
    Wire.pattern b p = (Wire.u32 b p.length).bind (fun b => patL b p) := by
  unfold Wire.pattern
  cases Wire.u32 b p.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction p generalizing b with
    | nil => rfl
    | cons e p ih =>
      cases e with
      | star => simp only [List.forIn_cons, patL]; exact ih _
      | justChar c =>
        simp only [List.forIn_cons, patL]
        cases Wire.u32 (pushU8 b 1) c.val.toNat with
        | error e => rfl
        | ok b' => exact ih b'

theorem strs_eq (b : ByteArray) (ss : List String) :
    Wire.strs b ss = (Wire.u32 b ss.length).bind (fun b => strsL b ss) := by
  unfold Wire.strs
  cases Wire.u32 b ss.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction ss generalizing b with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.forIn_cons, strsL]
      cases Wire.str b s with
      | error e => rfl
      | ok b' => exact ih b'

theorem optStrs_eq (b : ByteArray) (ks : List (Option String)) :
    Wire.optStrs b ks = (Wire.u32 b ks.length).bind (fun b => optL b ks) := by
  unfold Wire.optStrs
  cases Wire.u32 b ks.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction ks generalizing b with
    | nil => rfl
    | cons k ks ih =>
      cases k with
      | none => simp only [List.forIn_cons, optL]; exact ih _
      | some s =>
        simp only [List.forIn_cons, optL]
        cases Wire.str (pushU8 b 1) s with
        | error e => rfl
        | ok b' => exact ih b'

theorem encodeProgram_eq (b : ByteArray) (prog : PProgram) (arena : Arena) :
    Wire.encodeProgram b prog arena = (Wire.u32 b arena.data.size).bind (fun b =>
      (Wire.u32 (pushBytes b arena.data) prog.size).bind (fun b => instrsL b prog.toList)) := by
  unfold Wire.encodeProgram
  cases Wire.u32 b arena.data.size with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    cases Wire.u32 (pushBytes b arena.data) prog.size with
    | error e => rfl
    | ok b =>
      simp only
      rw [← Array.forIn_toList]
      generalize prog.toList = l
      induction l generalizing b with
      | nil => rfl
      | cons i is ih =>
        simp only [List.forIn_cons, instrsL]
        cases Wire.encodeInstr b i with
        | error e => rfl
        | ok b' => exact ih b'

/-! ### Shifts -/

theorem patL_shift : ∀ (p : Pattern) (X b : ByteArray), patL (X ++ b) p = (X ++ ·) <$> patL b p
  | [], X, b => rfl
  | .star :: p, X, b => by simp only [patL, pushU8_shift]; exact patL_shift p X _
  | .justChar c :: p, X, b => by
    simp only [patL, pushU8_shift, u32_shift, bind_map_except, map_bind_except]
    congr 1; funext a; exact patL_shift p X a

theorem strsL_shift : ∀ (ss : List String) (X b : ByteArray),
    strsL (X ++ b) ss = (X ++ ·) <$> strsL b ss
  | [], X, b => rfl
  | s :: ss, X, b => by
    simp only [strsL, str_shift, bind_map_except, map_bind_except]
    congr 1; funext a; exact strsL_shift ss X a

theorem optL_shift : ∀ (ks : List (Option String)) (X b : ByteArray),
    optL (X ++ b) ks = (X ++ ·) <$> optL b ks
  | [], X, b => rfl
  | none :: ks, X, b => by simp only [optL, pushU8_shift]; exact optL_shift ks X _
  | some s :: ks, X, b => by
    simp only [optL, pushU8_shift, str_shift, bind_map_except, map_bind_except]
    congr 1; funext a; exact optL_shift ks X a

theorem pattern_shift (X b : ByteArray) (p : Pattern) :
    Wire.pattern (X ++ b) p = (X ++ ·) <$> Wire.pattern b p := by
  rw [pattern_eq, pattern_eq, u32_shift, bind_map_except, map_bind_except]
  congr 1; funext a; exact patL_shift p X a

theorem strs_shift (X b : ByteArray) (ss : List String) :
    Wire.strs (X ++ b) ss = (X ++ ·) <$> Wire.strs b ss := by
  rw [strs_eq, strs_eq, u32_shift, bind_map_except, map_bind_except]
  congr 1; funext a; exact strsL_shift ss X a

theorem optStrs_shift (X b : ByteArray) (ks : List (Option String)) :
    Wire.optStrs (X ++ b) ks = (X ++ ·) <$> Wire.optStrs b ks := by
  rw [optStrs_eq, optStrs_eq, u32_shift, bind_map_except, map_bind_except]
  congr 1; funext a; exact optL_shift ks X a

public theorem entries_shift : ∀ (es : List (Ref × Nat)) (X b : ByteArray),
    Wire.entries (X ++ b) es = (X ++ ·) <$> Wire.entries b es
  | [], X, b => by simp [Wire.entries, Functor.map, Except.map]
  | (r, t) :: es, X, b => by
    simp only [Wire.entries]
    split
    · rw [pushU32_shift, pushU32_shift]; exact entries_shift es X _
    · rfl

theorem ok_shift (X y : ByteArray) : (Except.ok (X ++ y) : Except String ByteArray) =
    (X ++ ·) <$> Except.ok y := rfl

public theorem encodeInstr_shift (X b : ByteArray) (i : PInstr) :
    Wire.encodeInstr (X ++ b) i = (X ++ ·) <$> Wire.encodeInstr b i := by
  by_cases hj : ∃ v tbl d, i = .jmpact v tbl d
  · obtain ⟨v, tbl, d, rfl⟩ := hj
    cases v
    case context => rfl
    all_goals
      simp only [Wire.encodeInstr, pushU8_shift, u32_shift, entries_shift, Bind.bind,
        bind_map_except, map_bind_except]
  · cases i
    case errhlt e =>
      simp only [Wire.encodeInstr, pushU8_shift, ok_shift]
      split <;> rfl
    all_goals
      first
      | exact absurd ⟨_, _, _, rfl⟩ hj
      | simp only [Wire.encodeInstr, pushU8_shift, pushU32_shift, pushI64_shift, u32_shift, str_shift,
          pattern_shift, strs_shift, optStrs_shift, ok_shift, Bind.bind,
          bind_map_except, map_bind_except]

theorem instrsL_shift : ∀ (is : List PInstr) (X b : ByteArray),
    instrsL (X ++ b) is = (X ++ ·) <$> instrsL b is
  | [], X, b => rfl
  | i :: is, X, b => by
    simp only [instrsL, encodeInstr_shift, bind_map_except, map_bind_except]
    congr 1; funext a; exact instrsL_shift is X a

public theorem encodeProgram_shift (X b : ByteArray) (prog : PProgram) (arena : Arena) :
    Wire.encodeProgram (X ++ b) prog arena = (X ++ ·) <$> Wire.encodeProgram b prog arena := by
  rw [encodeProgram_eq, encodeProgram_eq, u32_shift, bind_map_except, map_bind_except]
  congr 1; funext a
  rw [pushBytes_shift, u32_shift, bind_map_except, map_bind_except]
  congr 1; funext c; exact instrsL_shift _ X c

public theorem encodeProg_shift (X b : ByteArray) (p : PProg) :
    Wire.encodeProg (X ++ b) p = (X ++ ·) <$> Wire.encodeProg b p := by
  unfold Wire.encodeProg
  simp only [Bind.bind]
  rw [u32_shift, bind_map_except, map_bind_except]
  congr 1; funext a; exact encodeProgram_shift X a _ _

/-- `X ++ b` encodes to `X ++ b'` if `b` encodes to `b'`. -/
public theorem shift_ok {f : ByteArray → Except String ByteArray}
    (hf : ∀ X b, f (X ++ b) = (X ++ ·) <$> f b)
    {b b' : ByteArray} (h : f b = .ok b') (X : ByteArray) : f (X ++ b) = .ok (X ++ b') := by
  rw [hf, h]; rfl

/-- A program encoded from an empty buffer, appended to `X`, is its encoding
    after `X`; and the encoding after `X` fails if the one from empty does. -/
public theorem encodeProg_of_empty (X : ByteArray) (p : PProg) :
    Wire.encodeProg X p = (pushBytes X ·) <$> Wire.encodeProg ByteArray.empty p := by
  have := encodeProg_shift X ByteArray.empty p
  rw [ByteArray.append_empty] at this
  exact this

end Cedarc.Proof
