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
  CedarcSpec.Thm.Read — the readers of `Exec/Read.lean` read back what the
  writers of `Exec/SchemaCheck.lean` write.

  `Reads w r x`: a write of `x` by `w` from `b` appends to `b`, and on every
  buffer that starts with the output, `r` at `b.size` returns `x` and moves to
  the end of the output. The lemmas give it for `wu32`/`u32`, `wstr`/`str`,
  `pushU8`/`u8`, `pushBytes`/`bytes`, and for lists (`wlist`/`list`) from the
  lemma of the items.
-/
module

public import CedarcSpec.Exec.Read
public import CedarcSpec.Exec.SchemaCheck
import all CedarcSpec.Exec.Read
import all CedarcSpec.Exec.SchemaCheck
import all CedarxSpec.Exec.Bytes
import CedarxSpec.Thm.VM.ByteLemmas

namespace Cedarc.Proof
open Cedarc.Read Cedarc.Schema Cedarx.Packed

/-- `c` is `b` followed by some bytes. -/
public def Ext (b c : ByteArray) : Prop := ∃ d, c = b ++ d

/-- `r` reads back `x` as `w` writes it. -/
public def Reads {α} (w : ByteArray → α → Except String ByteArray) (r : ByteArray → R α) (x : α) :
    Prop :=
  ∀ b c, w b x = .ok c → Ext b c ∧ ∀ rest, (r (c ++ rest)).run b.size = .ok (x, c.size)

public theorem Ext.refl (b : ByteArray) : Ext b b := ⟨.empty, by simp⟩

public theorem Ext.trans {a b c : ByteArray} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c := by
  obtain ⟨d₁, rfl⟩ := h₁; obtain ⟨d₂, rfl⟩ := h₂
  exact ⟨d₁ ++ d₂, ByteArray.append_assoc⟩

public theorem Ext.size_le {b c : ByteArray} (h : Ext b c) : b.size ≤ c.size := by
  obtain ⟨d, rfl⟩ := h; simp

/-- A read on a buffer that starts with `c`, where `c` extends `b`, is a read on
    `b ++ …`. -/
public theorem Ext.append {b c : ByteArray} (h : Ext b c) (rest : ByteArray) :
    ∃ rest', c ++ rest = b ++ rest' := by
  obtain ⟨d, rfl⟩ := h; exact ⟨d ++ rest, ByteArray.append_assoc⟩

public theorem Ext.push (b : ByteArray) (x : UInt8) : Ext b (b.push x) :=
  ⟨⟨#[x]⟩, by apply ByteArray.ext; simp [ByteArray.data_append, ByteArray.data_push]⟩

public theorem Ext.pushU8 (b : ByteArray) (x : UInt8) : Ext b (pushU8 b x) := Ext.push b x

public theorem Ext.pushU32 (b : ByteArray) (x : UInt32) : Ext b (pushU32 b x) := by
  simp only [Cedarx.Packed.pushU32]
  exact ((((Ext.push _ _).trans (Ext.push _ _)).trans (Ext.push _ _)).trans (Ext.push _ _))

public theorem Ext.pushBytes (b c : ByteArray) : Ext b (pushBytes b c) := ⟨c, rfl⟩

/-! ### Sequencing readers -/

public theorem run_bind_ok {α β} {r : R α} {f : α → R β} {p q : Nat} {x : α}
    (h : r.run p = .ok (x, q)) : (r >>= f).run p = (f x).run q := by
  simp only [StateT.run_bind, h]; rfl

public theorem run_pure {α} (x : α) (p : Nat) : (pure x : R α).run p = .ok (x, p) := rfl

public theorem run_get (p : Nat) : (get : R Nat).run p = .ok (p, p) := rfl

/-! ### Scalars -/

public theorem u8_read (b rest : ByteArray) (x : UInt8) :
    (u8 (pushU8 b x ++ rest)).run b.size = .ok (x, (pushU8 b x).size) := by
  have hs : b.size < (pushU8 b x ++ rest).size := by
    simp [size_pushU8]; omega
  simp only [StateT.run, u8, hs, dite_true, size_pushU8]
  congr
  rw [ByteArray.getElem_append_left (by simp [size_pushU8])]
  simp [Cedarx.Packed.pushU8, ByteArray.getElem_eq_getElem_data, ByteArray.push, Array.getElem_push,
    ← ByteArray.size_data]

public theorem wu32_ok {b c : ByteArray} {n : Nat} (h : wu32 b n = .ok c) :
    n < 4294967296 ∧ c = pushU32 b n.toUInt32 := by
  unfold wu32 at h
  split at h
  · exact ⟨‹_›, by injection h with h; exact h.symm⟩
  · cases h

public theorem u32_reads (n : Nat) : Reads wu32 u32 n := by
  intro b c h
  obtain ⟨hn, rfl⟩ := wu32_ok h
  refine ⟨Ext.pushU32 _ _, fun rest => ?_⟩
  have hs : b.size + 4 ≤ (pushU32 b n.toUInt32 ++ rest).size := by simp [size_pushU32]
  simp only [StateT.run, u32, hs, ite_true, size_pushU32]
  rw [readU32_append_lt _ _ _ (by rw [size_pushU32]; omega), readU32_pushU32_at _ _ rfl]
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
  simp; omega

public theorem bytes_read (b c rest : ByteArray) :
    (bytes (pushBytes b c ++ rest) c.size).run b.size = .ok (c, (pushBytes b c).size) := by
  have hs : b.size + c.size ≤ (pushBytes b c ++ rest).size := by simp [size_pushBytes]
  simp only [StateT.run, bytes, hs, ite_true, size_pushBytes]
  congr
  simp only [Cedarx.Packed.pushBytes]
  rw [ByteArray.append_assoc]
  have := @ByteArray.extract_append_size_add b (c ++ rest) 0 c.size
  simp only [Nat.add_zero] at this
  rw [this, ByteArray.extract_append]
  simp

public theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  rw [String.toUTF8_eq_toByteArray]
  unfold String.fromUTF8?
  split
  · rfl
  · exact absurd s.isValidUTF8 ‹_›

public theorem str_reads (s : String) : Reads wstr str s := by
  intro b c h
  simp only [wstr, bind, Except.bind] at h
  split at h
  · cases h
  · next b' hb =>
    injection h with h; subst h
    obtain ⟨he, hr⟩ := u32_reads _ b b' hb
    refine ⟨he.trans (Ext.pushBytes _ _), fun rest => ?_⟩
    have h1 := hr (s.toUTF8 ++ rest)
    rw [← ByteArray.append_assoc] at h1
    have h3 := bytes_read b' s.toUTF8 rest
    simp only [Cedarx.Packed.pushBytes] at h3
    simp only [str, Cedarx.Packed.pushBytes]
    rw [run_bind_ok h1, run_bind_ok (run_get _), run_bind_ok h3,
      fromUTF8?_toUTF8]
    rfl

/-! ### Lists -/

public theorem items_reads {α} {f : ByteArray → α → Except String ByteArray} {r : ByteArray → R α} :
    ∀ (xs : List α), (∀ x ∈ xs, Reads f r x) → ∀ b c, witems f b xs = .ok c →
      Ext b c ∧ ∀ rest, (items (r (c ++ rest)) xs.length).run b.size = .ok (xs, c.size)
  | [], _, b, c, h => by
    simp only [witems, Except.ok.injEq] at h; subst h
    exact ⟨Ext.refl _, fun _ => rfl⟩
  | x :: xs, hx, b, c, h => by
    simp only [witems, bind, Except.bind] at h
    split at h
    · cases h
    · next b' hb =>
      obtain ⟨he₁, hr₁⟩ := hx x List.mem_cons_self b b' hb
      obtain ⟨he₂, hr₂⟩ := items_reads xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) b' c h
      refine ⟨he₁.trans he₂, fun rest => ?_⟩
      obtain ⟨d, rfl⟩ := he₂
      have h1 := hr₁ (d ++ rest)
      rw [← ByteArray.append_assoc] at h1
      simp only [List.length_cons, items]
      rw [run_bind_ok h1, run_bind_ok (hr₂ rest)]
      rfl

public theorem list_reads {α} {f : ByteArray → α → Except String ByteArray} {r : ByteArray → R α}
    (xs : List α) (hx : ∀ x ∈ xs, Reads f r x) :
    Reads (fun b xs => wlist b xs f) (fun B => list B (r B)) xs := by
  intro b c h
  simp only [wlist, bind, Except.bind] at h
  split at h
  · cases h
  · next b' hb =>
    obtain ⟨he₁, hr₁⟩ := u32_reads _ b b' hb
    obtain ⟨he₂, hr₂⟩ := items_reads xs hx b' c h
    refine ⟨he₁.trans he₂, fun rest => ?_⟩
    obtain ⟨d, rfl⟩ := he₂
    have h1 := hr₁ (d ++ rest)
    rw [← ByteArray.append_assoc] at h1
    simp only [list]
    rw [run_bind_ok h1]
    exact hr₂ rest

/-! ### The same, on a buffer that extends the output -/

public theorem Reads.step {α} {w : ByteArray → α → Except String ByteArray} {r : ByteArray → R α}
    {x : α} {b c B : ByteArray} (hR : Reads w r x) (h : w b x = .ok c) (hB : Ext c B) :
    (r B).run b.size = .ok (x, c.size) := by
  obtain ⟨rest, rfl⟩ := hB; exact (hR b c h).2 rest

public theorem Reads.ext {α} {w : ByteArray → α → Except String ByteArray} {r : ByteArray → R α}
    {x : α} {b c : ByteArray} (hR : Reads w r x) (h : w b x = .ok c) : Ext b c :=
  (hR b c h).1

public theorem u8_step {b B : ByteArray} {x : UInt8} (hB : Ext (pushU8 b x) B) :
    (u8 B).run b.size = .ok (x, b.size + 1) := by
  obtain ⟨rest, rfl⟩ := hB; rw [u8_read, size_pushU8]

public theorem bytes_step {b d B : ByteArray} (hB : Ext (pushBytes b d) B) :
    (bytes B d.size).run b.size = .ok (d, b.size + d.size) := by
  obtain ⟨rest, rfl⟩ := hB; rw [bytes_read, size_pushBytes]

public theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {c : β}
    (h : x >>= f = .ok c) : ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

end Cedarc.Proof
