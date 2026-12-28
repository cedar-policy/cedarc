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
import CedarcProofs.Complete.Encoder.LeanOk

/-!
# Size of the bytes of the Lean writer of compiled policy sets

`encodePolicySet_fit` (`Complete/Encoder/LeanSet.lean`) bounds the bytes of `encodePolicySet` by
the wire measure `wSet` when `wSet` is below `2^32`. This file proves the bound without that
hypothesis: whenever a Lean writer returns bytes, it has appended at most its wire measure. The
proofs follow those of the `_fit` lemmas, with the success of each `u32` taken from the result
instead of from the bound. `encodePolicySet_size_le_wireMeasL` states the bound for the call of
`encodePolicySet` in `compilePolicySetEncodedH`, so that the size of its output need not be a
component of the combined measure `cedarcMeas`.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (Pattern PatElem PolicyID Effect EntityUID)
open Cedarx Cedarx.Packed
namespace CedarcProofs

/-- A writer appends at most `W x` bytes whenever it returns. -/
def SizeLe {β : Type} (f : ByteArray → β → Except String ByteArray) (W : β → Nat) : Prop :=
  ∀ b x y, f b x = .ok y → y.size ≤ b.size + W x

theorem ebind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : x.bind f = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error e => simp [Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem u32_size_eq {b : ByteArray} {n : Nat} {y : ByteArray} (h : (wire% u32) b n = .ok y) :
    y.size = b.size + 4 := by
  rw [(wire_u32_size h).2, size_pushU32]

/-- `foldE f` appends at most the sum of the measures of the elements when every step appends at
    most its measure. -/
theorem foldE_size_mem {β : Type} (f : ByteArray → β → Except String ByteArray) (W : β → Nat) :
    ∀ (l : List β), (∀ x ∈ l, ∀ b y, f b x = .ok y → y.size ≤ b.size + W x) →
    ∀ b y, foldE f b l = .ok y → y.size ≤ b.size + (l.map W).sum
  | [], _, b, y, h => by simp only [foldE, Except.ok.injEq] at h; subst h; simp
  | x :: l, hf, b, y, h => by
    simp only [foldE] at h
    obtain ⟨v, hv, h⟩ := ebind_ok h
    have e1 := hf x (by simp) b v hv
    have e2 := foldE_size_mem f W l (fun x hx => hf x (by simp [hx])) v y h
    simp only [List.map_cons, List.sum_cons]; omega

theorem foldE_size {β : Type} {f : ByteArray → β → Except String ByteArray} {W : β → Nat}
    (hf : SizeLe f W) {l : List β} {b y : ByteArray} (h : foldE f b l = .ok y) :
    y.size ≤ b.size + (l.map W).sum :=
  foldE_size_mem f W l (fun x _ b y h => hf b x y h) b y h

theorem str_sizeLe : SizeLe (wire% str) wStr := by
  intro b s y h; rw [wire_str_size h]; unfold wStr; omega

theorem patStep_sizeLe : SizeLe patStep wPatElem := by
  intro b e y h
  cases e with
  | star => simp only [patStep, Except.ok.injEq] at h; subst h; simp [size_pushU8, wPatElem]
  | justChar c =>
    simp only [patStep] at h
    rw [u32_size_eq h, size_pushU8]; simp [wPatElem]

theorem pattern_sizeLe : SizeLe (wire% pattern) wPat := by
  intro b p y h
  rw [pattern_eq] at h
  obtain ⟨v, hv, h⟩ := ebind_ok h
  have e1 := u32_size_eq hv
  have e2 := foldE_size patStep_sizeLe h
  unfold wPat; omega

theorem strs_sizeLe : SizeLe (wire% strs) wStrs := by
  intro b ss y h
  rw [strs_eq] at h
  obtain ⟨v, hv, h⟩ := ebind_ok h
  have e1 := u32_size_eq hv
  have e2 := foldE_size str_sizeLe h
  unfold wStrs; omega

theorem optStep_sizeLe : SizeLe optStep wOptElem := by
  intro b k y h
  cases k with
  | none => simp only [optStep, Except.ok.injEq] at h; subst h; simp [size_pushU8, wOptElem]
  | some s =>
    simp only [optStep] at h
    have := str_sizeLe _ _ _ h
    rw [size_pushU8] at this; simp only [wOptElem]; omega

theorem optStrs_sizeLe : SizeLe (wire% optStrs) wOpt := by
  intro b ks y h
  rw [optStrs_eq] at h
  obtain ⟨v, hv, h⟩ := ebind_ok h
  have e1 := u32_size_eq hv
  have e2 := foldE_size optStep_sizeLe h
  unfold wOpt; omega

theorem entries_sizeLe : SizeLe Wire.entries wEnt := by
  intro b tbl y h
  rw [entries_eq] at h
  exact foldE_size (W := fun (_ : Ref × Nat) => 8) (fun b e y h => by
    simp only [entStep] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; rw [size_pushU32, size_pushU32]; dsimp only; omega
    · simp at h) h

theorem jmpact_ops_sizeLe {b : ByteArray} {tbl : List (Ref × Nat)} {d : Nat} {y : ByteArray}
    (h : (do (wire% u32) (← Wire.entries (← (wire% u32) b tbl.length) tbl) d) = .ok y) :
    y.size ≤ b.size + 8 + wEnt tbl := by
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  have e1 := u32_size_eq hv1
  have e2 := entries_sizeLe _ _ _ hv2
  have e3 := u32_size_eq h
  omega

/-- Whenever the Lean `encodeInstr` returns, it has appended at most the wire measure of the
    instruction. -/
theorem encodeInstr_sizeLe : SizeLe Wire.encodeInstr wInstr := by
  intro b i y h
  cases i with
  | getatr a g =>
    simp only [Wire.encodeInstr] at h
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    have e1 := wire_str_size hv
    have e2 := u32_size_eq h
    rw [size_pushU8] at e1
    simp only [wInstr, wStr]; omega
  | errhlt e =>
    simp only [Wire.encodeInstr] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp [size_pushU8, wInstr]
    · simp at h
  | jmpact v tbl d =>
    have hw : wInstr (.jmpact v tbl d) = 10 + tbl.length + wEnt tbl := rfl
    rw [hw]
    cases v <;> simp only [Wire.encodeInstr] at h <;> first
      | (simp at h)
      | (have := jmpact_ops_sizeLe h; simp only [size_pushU8] at this; omega)
  | istype e =>
    simp only [Wire.encodeInstr] at h
    have := str_sizeLe _ _ _ h; rw [size_pushU8] at this; simp only [wInstr]; omega
  | hasatr a =>
    simp only [Wire.encodeInstr] at h
    have := str_sizeLe _ _ _ h; rw [size_pushU8] at this; simp only [wInstr]; omega
  | strlik p =>
    simp only [Wire.encodeInstr] at h
    have := pattern_sizeLe _ _ _ h; rw [size_pushU8] at this; simp only [wInstr]; omega
  | hasatc a a2 =>
    simp only [Wire.encodeInstr] at h
    have := strs_sizeLe _ _ _ h; rw [size_pushU8] at this; simp only [wInstr]; omega
  | mkrec_ ks =>
    simp only [Wire.encodeInstr] at h
    have := optStrs_sizeLe _ _ _ h; rw [size_pushU8] at this; simp only [wInstr]; omega
  | jmpalw t | jmpfal t | jmptru t | mkset_ t | iprnge t | setres t | seterr t | trybeg t
  | pickst t | dupcel t =>
    simp only [Wire.encodeInstr] at h
    have := u32_size_eq h; rw [size_pushU8] at this; simp only [wInstr]; omega
  | _ =>
    simp only [Wire.encodeInstr, Except.ok.injEq] at h
    subst h
    simp [size_pushU8, size_pushI64, size_pushU32, wInstr]

/-- Whenever the Lean `encodeProgram` returns, it has appended at most `wProgram`. -/
theorem encodeProgram_sizeLe {b : ByteArray} {prog : PProgram} {a : Arena} {y : ByteArray}
    (h : Wire.encodeProgram b prog a = .ok y) : y.size ≤ b.size + wProgram prog a := by
  rw [encodeProgram_eq] at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  obtain ⟨v2, hv2, h⟩ := ebind_ok h
  have e1 := u32_size_eq hv1
  have e2 := u32_size_eq hv2
  have e3 := foldE_size encodeInstr_sizeLe h
  rw [size_pushBytes] at e2
  have : prog.toList.length = prog.size := Array.length_toList
  unfold wProgram; omega

/-- Whenever the Lean `encodeProg` returns, it has appended at most `wProg`. -/
theorem encodeProg_sizeLe : SizeLe Wire.encodeProg wProg := by
  intro b p y h
  unfold Wire.encodeProg at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have e1 := u32_size_eq hv
  have e2 := encodeProgram_sizeLe h
  unfold wProg; omega

theorem secStep_sizeLe : SizeLe secStep wSec := by
  intro b x y h
  simp only [secStep] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h
    simp only [size_pushBytes, size_pushU32, wSec]; omega
  · simp at h

/-- Whenever the Lean `encodeMetadata` returns, it has appended at most `wMeta`. -/
theorem metadata_sizeLe {b : ByteArray} {md : Wire.Metadata} {y : ByteArray}
    (h : Wire.encodeMetadata b md = .ok y) : y.size ≤ b.size + wMeta md := by
  unfold Wire.encodeMetadata at h
  split at h
  · obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
    unfold Wire.encodeSections at h
    obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
    rw [sectionsBody_eq] at h
    have e1 := wire_str_size hv1
    have e2 := u32_size_eq hv2
    have e3 := foldE_size secStep_sizeLe h
    simp only [size_pushBytes, size_pushU32] at e1
    unfold wMeta; unfold wStr; omega
  · simp at h

theorem polStep_sizeLe : SizeLe polStep wPol := by
  intro b x y h
  simp only [polStep] at h
  obtain ⟨v, hv, h⟩ := ebind_ok h
  simp only [Except.ok.injEq] at h; subst h
  have := str_sizeLe _ _ _ hv
  rw [size_pushU8]; unfold wPol; omega

/-- Whenever `setBody md cps` returns, its bytes have at most `wBody md cps` bytes. -/
theorem setBody_sizeLe {md : Wire.Metadata} {cps : PCompiledPolicySet} {y : ByteArray}
    (h : setBody md cps = .ok y) : y.size ≤ wBody md cps := by
  unfold setBody at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  obtain ⟨v2, hv2, h⟩ := ebind_ok h
  obtain ⟨v3, hv3, h⟩ := ebind_ok h
  have e1 := metadata_sizeLe hv1
  have e2 := u32_size_eq hv2
  have e3 := foldE_size polStep_sizeLe hv3
  have e4 := encodeProg_sizeLe _ _ _ h
  have : "CEPA".toUTF8.size = 4 := by decide
  rw [size_pushU8] at e4
  unfold wBody; omega

theorem tplStep_sizeLe : SizeLe tplStep wTpl := by
  intro b t y h
  simp only [tplStep] at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  obtain ⟨v2, hv2, h⟩ := ebind_ok h
  obtain ⟨v3, hv3, h⟩ := ebind_ok h
  simp only [Except.ok.injEq] at h; subst h
  have e1 := str_sizeLe _ _ _ hv1
  have e2 := encodeProg_sizeLe _ _ _ hv2
  have e3 := u32_size_eq hv3
  have he : ByteArray.empty.size = 0 := rfl
  simp only [size_pushU8] at e3
  rw [size_pushBytes]; unfold wTpl; omega

theorem uidStep_sizeLe : SizeLe uidStep wUid := by
  intro b u y h
  simp only [uidStep] at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  have e1 := str_sizeLe _ _ _ hv1
  have e2 := str_sizeLe _ _ _ h
  unfold wUid; omega

theorem linkStep_sizeLe : SizeLe linkStep wLink := by
  intro b l y h
  simp only [linkStep] at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  obtain ⟨v2, hv2, h⟩ := ebind_ok h
  have e1 := str_sizeLe _ _ _ hv1
  have e2 := u32_size_eq hv2
  have e3 := foldE_size uidStep_sizeLe h
  unfold wLink; omega

/-- Whenever the Lean `encodeLinks cps` returns, the links digest of `cps` has `hashSize` bytes
    and the bytes have at most `wLinks cps` bytes. -/
theorem encodeLinks_sizeLe {cps : PCompiledPolicySet} {y : ByteArray}
    (h : Wire.encodeLinks cps = .ok y) :
    cps.linksDigest.size = Wire.hashSize ∧ y.size ≤ wLinks cps := by
  by_cases hd : cps.linksDigest.size = Wire.hashSize
  · refine ⟨hd, ?_⟩
    rw [encodeLinks_eq cps hd] at h
    obtain ⟨v1, hv1, h⟩ := ebind_ok h
    obtain ⟨v2, hv2, h⟩ := ebind_ok h
    obtain ⟨v3, hv3, h⟩ := ebind_ok h
    obtain ⟨v4, hv4, h⟩ := ebind_ok h
    have e1 := u32_size_eq hv1
    have e2 := foldE_size tplStep_sizeLe hv2
    have e3 := u32_size_eq hv3
    have e4 := foldE_size linkStep_sizeLe hv4
    have he : ByteArray.empty.size = 0 := rfl
    rw [size_pushBytes] at e1
    unfold linksTail at h
    unfold wLinks
    cases hk : cps.kind with
    | full =>
      simp only [hk, Except.ok.injEq] at h; subst h; omega
    | decision =>
      cases hF : cps.forbids with
      | none => simp only [hk, hF] at h; simp at h
      | some f =>
        simp only [hk, hF] at h
        have e5 := encodeProg_sizeLe _ _ _ h
        simp only [Option.map_some, Option.getD_some]
        omega
  · unfold Wire.encodeLinks at h
    simp [hd, throw, throwThe, MonadExceptOf.throw] at h

/-- **Size of the bytes of the Lean `encodePolicySet`.** For every metadata `md` and compiled
    policy set `cps`: if `encodePolicySet md cps` returns bytes `b`, then `b` has at most
    `wSet md cps` bytes and, when `cps` has templates, the links digest of `cps` has `hashSize`
    bytes. Unlike `encodePolicySet_fit`, there is no hypothesis on `wSet md cps`. -/
theorem encodePolicySet_sizeLe {md : Wire.Metadata} {cps : PCompiledPolicySet} {b : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok b) :
    b.size ≤ wSet md cps ∧ (cps.templates ≠ [] → cps.linksDigest.size = Wire.hashSize) := by
  cases hnc : md.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) with
  | true =>
    unfold Wire.encodePolicySet at h
    simp [hnc, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
  rw [encodePolicySet_eq md cps hnc] at h
  unfold wSet
  cases hT : cps.templates.isEmpty
  · have hne : cps.templates ≠ [] := by intro e; rw [e] at hT; simp at hT
    simp only [hT, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h, -⟩ := checkPolicySetSize_bind h
    obtain ⟨lb, hlb, h⟩ := ebind_ok h
    obtain ⟨hd, elb⟩ := encodeLinks_sizeLe hlb
    have e := setBody_sizeLe h
    have hm : wBody { md with sections := md.sections ++ [(Wire.sectionLinks, lb)] } cps ≤
        wBody md cps + 9 + wLinks cps := by
      simp only [wBody, wMeta, List.length_append, List.length_singleton, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wSec]
      omega
    simp only [hne, ↓reduceIte]
    exact ⟨by omega, fun _ => hd⟩
  · have he : cps.templates = [] := List.isEmpty_iff.mp hT
    simp only [hT, ↓reduceIte] at h
    obtain ⟨h, -⟩ := checkPolicySetSize_bind h
    simp only [he, ↓reduceIte]
    exact ⟨by have := setBody_sizeLe h; omega, fun h => absurd rfl h⟩

/-- **Size of the bytes of `encodePolicySet` in `compilePolicySetEncodedH`.** For every metadata
    `md`, compiled set `cps`, sections `lt` and links digest `ld`: if `encodePolicySet` returns
    bytes `b` on the metadata `md` with the sections `lt` appended and on `cps` with the links
    digest `ld`, then `b` has at most `wireMeasL md cps lt` bytes. There is no hypothesis on
    `ld`: with templates, the success of `encodeLinks` gives that `ld` has `hashSize` bytes, the
    size of the digest that `wireMeasL` counts. -/
theorem encodePolicySet_size_le_wireMeasL {md : Wire.Metadata} {cps : PCompiledPolicySet}
    {lt : List (UInt32 × ByteArray)} {ld : ByteArray} {b : ByteArray}
    (h : Wire.encodePolicySet { md with sections := md.sections ++ lt }
      { cps with linksDigest := ld } = .ok b) : b.size ≤ wireMeasL md cps lt := by
  obtain ⟨hb, hd⟩ := encodePolicySet_sizeLe h
  have he : wSet { md with sections := md.sections ++ lt } { cps with linksDigest := ld } =
      wireMeasL md cps lt := by
    unfold wireMeasL wSet wLinks
    by_cases ht : cps.templates = []
    · simp [ht]; rfl
    · simp only [ht, ↓reduceIte]
      rw [hd ht]; rfl
  omega

end CedarcProofs
