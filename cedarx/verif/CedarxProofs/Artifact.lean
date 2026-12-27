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

import CedarxProofs.Decode
import CedarcSpec.Thm.Relink.Split
import CedarcSpec.Thm.Authorization.PolicyP
import CedarcSpec.Thm.Authorization.StepsP

/-!
# The kernel decoder on the whole compiled policy set

`cepa.rs` decodes the compiled policy set `Cedarc.compilePolicySetEncoded` writes (format version
1): `CEPA`, the metadata (the version, the 32-byte hash, the payload string and the sections), the
policy table, each entry an id and an effect, the kind byte (0 for the full program, 1 for the
decision program) and the program, its number of result slots followed by the program (decoded with
`decode_program`).

* `compilePolicySetEncoded_ok`: `compilePolicySetEncoded ps schema kind md` assembles the code of
  `kind` (`PathOK`: after the typing pass `typePolicies`), and its bytes are `CEPA` and the metadata
  (`Wire.encodeMetadata`), the policy table (`foldEx polF`, a recursive function in place of the
  `for` loop of `Wire.encodePolicySet`), the kind byte and the program.
* `rd_sections_loop_enc`: the decoder loop on the sections of the metadata.
* `rd_policies_loop_enc`: the decoder loop on the policy table.
* `rd_prog_enc`: `rd_prog` on the bytes of one program: the conclusion of `decode_correct`.
* `decode_gen`: `decode_policy_set` on bytes written as `encodePolicySet` writes them, with or
  without the links section (`lsOf`: where the decoder finds it among the sections); what
  `rd_links_at` returns on that section is a hypothesis, discharged by `rd_links_at_none`
  here and by `LinksDecode.rd_links_enc` for a set with templates.
* `decode_policy_set_correct`: if `decode_policy_set` returns `kps` on the bytes, the hash and
  the payload are those of `md`, the ids and effects are those of `ps`, the kind is the compiled one, and the program satisfies the
  conclusion of `decode_correct` for the assembled code (`ArtifactOK`); `kps` has no template
  and no link. `encodePolicySet` rejects a section of `md` with the critical bit, so the links
  section of a compiled policy set is the one it writes itself.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation

namespace CedarxProofs.Artifact

open CedarxProofs
open CedarxProofs.DecodeInstr
open CedarxProofs.Decode

/-! ### `compilePolicySetEncoded` as recursive functions -/

/-- Run `f` on the elements of a list, threading the buffer. -/
def foldEx {α} (f : α → ByteArray → Except String ByteArray) :
    List α → ByteArray → Except String ByteArray
  | [], b => .ok b
  | a :: l, b => (f a b).bind (foldEx f l)

/-- A `for` loop whose body only yields is `foldEx` of the body. -/
theorem foldEx_of_forIn {α} (f : α → ByteArray → Except String ByteArray)
    (g : α → ByteArray → Except String (ForInStep ByteArray))
    (hg : ∀ a s r, g a s = .ok r → ∃ x, r = .yield x ∧ f a s = .ok x) :
    ∀ (l : List α) (b b' : ByteArray), forIn l b g = .ok b' → foldEx f l b = .ok b'
  | [], b, b', h => h
  | a :: l, b, b', h => by
    rw [List.forIn_cons] at h
    cases hga : g a b with
    | error e => rw [hga] at h; cases h
    | ok r =>
      obtain ⟨x, rfl, hf⟩ := hg a b r hga
      rw [hga] at h
      simp only [foldEx, hf, Except.bind]
      exact foldEx_of_forIn f g hg l x b' h

/-- One entry of the policy table: the id and the effect of the policy. -/
def polF (p : Policy) (b : ByteArray) : Except String ByteArray :=
  ((wire% str) b p.id).bind (fun b => .ok (pushU8 b ((wire% effectCode) p.effect)))

/-- The same entry, from the pair `encodePolicySet` iterates over. -/
def pairF (x : PolicyID × Effect) (b : ByteArray) : Except String ByteArray :=
  ((wire% str) b x.1).bind (fun b => .ok (pushU8 b ((wire% effectCode) x.2)))

theorem foldEx_pairF : ∀ (ps : List Policy) (b : ByteArray),
    foldEx pairF (ps.map fun p => (p.id, p.effect)) b = foldEx polF ps b
  | [], _ => rfl
  | p :: ps, b => by
    simp only [List.map_cons, foldEx]
    have : pairF (p.id, p.effect) b = polF p b := rfl
    rw [this]
    cases polF p b with
    | error e => rfl
    | ok x => exact foldEx_pairF ps x

/-- The number of result slots of the program of `kind`: one per policy, or one. -/
def nresOf (ps : Policies) : Kind → Nat
  | .full => ps.length
  | .decision => 1

/-- The code of `kind` for `ps` assembles to `cp`: the typing pass `typePolicies` gives the merged
    typing of each policy, the compiler runs the fixed sequence of level 0 steps on each policy
    with its typing (`CedarcSpec/Exec/Steps.lean`: `fullPolicy` or `decisionPolicy`), and
    assembles the full code (`.dispatch`) of the result for `.full`, or the decision code
    (`Steps.decisionCode`: the sequence of level 1 steps on the items, then
    `CedarcSpec/Exec/DecisionPath.lean`) for `.decision`. -/
def PathOK (schema : Schema) (ps : Policies) : Kind → CompiledProg → Prop
  | .full, cp => ∃ ms, typePolicies ps schema = .ok ms ∧
      assembleProg ps.length (Steps.fullCode schema.environments .dispatch ps ms) = .ok cp
  | .decision, cp => ∃ ms, typePolicies ps schema = .ok ms ∧
      assembleProg 1 (Steps.decisionCode schema.environments ps ms) = .ok cp

/-- What the level 0 sequence of the full program returns on the typed policies: the policies `qs`
    the compiler uses (`PolicySim .status` to `ps`) and their merged typings. -/
theorem stepsFull_facts {schema : Schema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (h : typePolicies ps schema = .ok ms) :
    ∃ qs ms', List.Forall₂ (OptPasses.PolicySim .status schema.environments) ps qs ∧
      List.Forall₂ (fun q m => mergedIn q schema.environments = .ok m) qs ms' ∧
      Steps.policiesAll Steps.fullPolicy schema.environments ps ms = qs.zip ms' := by
  obtain ⟨h1, h2, h3⟩ := OptPasses.policiesAll_inv OptPasses.fullPolicySteps
    (fun envs a => (congrFun (congrFun OptPasses.fullPolicySteps_run envs) a).symm)
    (Proof.typePolicies_inv h).2.2
  exact ⟨_, _, h1, h2, h3⟩

/-- The sections `encodePolicySet md cps` writes: those of `md`, then, with templates, the links
    section. -/
def SecsOf (md : Wire.Metadata) (cps : PCompiledPolicySet) (secs : List (UInt32 × ByteArray)) :
    Prop :=
  (cps.templates.isEmpty = true ∧ secs = md.sections) ∨
  (cps.templates.isEmpty = false ∧ ∃ s, Wire.encodeLinks cps = .ok s ∧
    secs = md.sections ++ [(Wire.sectionLinks, s)])

/-- The bytes after the links section is chosen: the metadata, the policy table, the kind byte
    and the program. -/
theorem encodeTail_ok {md' : Wire.Metadata} {cps : PCompiledPolicySet} {bytes : ByteArray}
    (h : (do
      let b ← Wire.encodeMetadata "CEPA".toUTF8 md'
      let __x ← (wire% u32) b cps.policies.length
      let __s ← forIn cps.policies __x fun x __s => do
        let __x ← (wire% str) __s x.1
        pure (ForInStep.yield (pushU8 __x ((wire% effectCode) x.2)))
      Wire.encodeProg (pushU8 __s (Wire.kindCode cps.kind)) cps.prog >>= Wire.checkPolicySetSize :
        Except String ByteArray) = .ok bytes) :
    ∃ b0 b2, Wire.encodeMetadata "CEPA".toUTF8 md' = .ok b0 ∧
      cps.policies.length < 2^32 ∧
      foldEx pairF cps.policies (pushU32 b0 cps.policies.length.toUInt32) = .ok b2 ∧
      Wire.encodeProg (pushU8 b2 (Wire.kindCode cps.kind)) cps.prog = .ok bytes := by
  obtain ⟨b0, hb0, h⟩ := except_bind_ok h
  obtain ⟨b1, hb1, h⟩ := except_bind_ok h
  obtain ⟨hl1, rfl⟩ := u32_ok hb1
  obtain ⟨b2, hb2, h⟩ := except_bind_ok h
  have hb2' := foldEx_of_forIn pairF _ (by
    intro x s r hr
    obtain ⟨id, eff⟩ := x
    obtain ⟨y, hy, hr⟩ := except_bind_ok hr
    cases hr
    exact ⟨_, rfl, by simp only [pairF, hy, Except.bind]⟩) _ _ _ hb2
  obtain ⟨b3, hb3, hck⟩ := except_bind_ok h
  obtain ⟨rfl, -⟩ := Cedarc.Proof.checkPolicySetSize_ok.1 hck
  exact ⟨b0, b2, hb0, hl1, hb2', hb3⟩

/-- `encodePolicySet md cps` writes `CEPA` and the metadata with the sections `secs` (`SecsOf`),
    the policy table, the kind byte and the program; no section of `md` is critical. -/
theorem encodePolicySet_ok {md : Wire.Metadata} {cps : PCompiledPolicySet} {bytes : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok bytes) :
    (∀ x ∈ md.sections, x.1 < Wire.sectionCritical) ∧ ∃ secs b0 b2, SecsOf md cps secs ∧
      Wire.encodeMetadata "CEPA".toUTF8 { md with sections := secs } = .ok b0 ∧
      cps.policies.length < 2^32 ∧
      foldEx pairF cps.policies (pushU32 b0 cps.policies.length.toUInt32) = .ok b2 ∧
      Wire.encodeProg (pushU8 b2 (Wire.kindCode cps.kind)) cps.prog = .ok bytes := by
  unfold Wire.encodePolicySet at h
  by_cases hc : md.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = true
  · simp only [hc, ↓reduceIte] at h; cases h
  have hcrit : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical := by
    intro x hx
    by_contra hlt
    exact hc (List.any_eq_true.2 ⟨x, hx, by simpa using (UInt32.not_lt.1 hlt)⟩)
  refine ⟨hcrit, ?_⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i ht
    simp only [pure_bind] at h
    obtain ⟨b0, b2, h1, h2, h3, h4⟩ := encodeTail_ok h
    exact ⟨md.sections, b0, b2, .inl ⟨ht, rfl⟩, h1, h2, h3, h4⟩
  · rename_i ht
    obtain ⟨s, hs, h⟩ := except_bind_ok h
    simp only [pure_bind] at h
    obtain ⟨b0, b2, h1, h2, h3, h4⟩ := encodeTail_ok h
    exact ⟨_, b0, b2, .inr ⟨by simpa using ht, s, hs, rfl⟩, h1, h2, h3, h4⟩

theorem compilePolicySetEncoded_ok {schema : Schema} {ps : Policies} {kind : Kind}
    {md : Wire.Metadata} {bytes : ByteArray}
    (h : Cedarc.compilePolicySetEncoded ps schema kind md = .ok bytes) :
    ∃ cp b2, PathOK schema ps kind cp ∧
      ps.length < 2^32 ∧
      (∃ b0, Wire.encodeMetadata "CEPA".toUTF8 md = .ok b0 ∧
        foldEx polF ps (pushU32 b0 ps.length.toUInt32) = .ok b2) ∧
      Wire.encodeProgram (pushU32 (pushU8 b2 (Wire.kindCode kind)) (nresOf ps kind).toUInt32)
        (toPacked ⟨(Cedarc.resolveHints schema.ets cp).instrs, cp.lits⟩).1
        (toPacked ⟨(Cedarc.resolveHints schema.ets cp).instrs, cp.lits⟩).2 = .ok bytes ∧
      (∀ x ∈ md.sections, x.1 < Wire.sectionCritical) := by
  unfold Cedarc.compilePolicySetEncoded at h
  obtain ⟨cps, hcps, h⟩ := except_bind_ok h
  obtain ⟨hk, hpol, ms, hms, hprog⟩ := Proof.compilePolicySet_inv hcps
  obtain ⟨cp, hpath, hcpeq⟩ : ∃ cp, PathOK schema ps kind cp ∧
      cps.prog = { prog := (toPackedProg (resolveHints schema.ets cp)).1,
                   arena := (toPackedProg (resolveHints schema.ets cp)).2,
                   nres := nresOf ps kind } := by
    cases kind with
    | full =>
      obtain ⟨cpF, hasF, -, hFeq⟩ := Proof.compileProg_inv (Proof.fullProg_det hprog)
      exact ⟨cpF, ⟨ms, hms, hasF⟩, hFeq⟩
    | decision =>
      obtain ⟨cpD, hasD, -, hDeq⟩ := Proof.compileProg_inv (Proof.decisionProg_det hprog)
      exact ⟨cpD, ⟨ms, hms, hasD⟩, hDeq⟩
  obtain ⟨hcrit, secs, b0, b2, hsecs, hb0, hl1, hb2', h⟩ := encodePolicySet_ok h
  have ht : cps.templates = [] := Proof.compilePolicySet_templates hcps
  obtain ⟨-, rfl⟩ | ⟨hne, -⟩ := hsecs
  swap
  · rw [ht] at hne; cases hne
  rw [hpol, foldEx_pairF] at hb2'
  rw [hpol] at hl1
  simp only [List.length_map] at hl1 hb2'
  unfold Wire.encodeProg at h
  rw [hcpeq, hk] at h
  obtain ⟨c1, hc1, h⟩ := except_bind_ok h
  obtain ⟨-, rfl⟩ := u32_ok hc1
  exact ⟨cp, b2, hpath, hl1, ⟨b0, hb0, hb2'⟩, h, hcrit⟩

/-! ### The encoders only append -/

theorem foldEx_ext {α} {f : α → ByteArray → Except String ByteArray}
    (hf : ∀ a b b', f a b = .ok b' → BExt b b') :
    ∀ {l : List α} {b b' : ByteArray}, foldEx f l b = .ok b' → BExt b b'
  | [], b, b', h => by cases h; exact BExt.refl _
  | a :: l, b, b', h => by
    obtain ⟨x, hx, hr⟩ := except_bind_ok h
    exact (hf a b x hx).trans (foldEx_ext hf hr)

theorem pairF_ext (x : PolicyID × Effect) (b b' : ByteArray) (h : pairF x b = .ok b') :
    BExt b b' := by
  unfold pairF at h
  obtain ⟨y, hy, hr⟩ := except_bind_ok h
  cases hr
  exact (str_ext hy).trans (BExt.pushU8 _ _)

theorem encodeProgram_ext {b b' : ByteArray} {prog : PProgram} {arena : Arena}
    (h : Wire.encodeProgram b prog arena = .ok b') : BExt b b' := by
  rw [encodeProgram_eq] at h
  obtain ⟨x, hx, h⟩ := except_bind_ok h
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  exact ((u32_ext hx).trans (BExt.pushBytes _ _)).trans ((u32_ext hy).trans (instrsL_ext h))

/-! ### The policy table -/

/-- The effect byte `encodePolicySet` writes. -/
def effNat : Effect → Nat
  | .permit => 0
  | .forbid => 1

theorem effectCode_toNat (e : Effect) : ((wire% effectCode) e).toNat = effNat e := by
  cases e <;> rfl

theorem rd_policies_loop_enc (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    ∀ (qs : List (PolicyID × Effect)) (b b' : ByteArray) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
      (effs : alloc.vec.Vec Std.U8) (pp i : Std.Usize),
    foldEx pairF qs b = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + qs.length → ids.length = i.val → effs.length = i.val →
    cepa.rd_policies_loop v n ids effs pp i ⦃ r => ∀ ids' effs' q,
      r = .Ok (ids', effs', q) →
      ids'.val.map (fun x => x.val.map toU8) =
        ids.val.map (fun x => x.val.map toU8) ++ qs.map (fun p => utf8 p.1) ∧
      effs'.val.map (fun x => x.val) = effs.val.map (fun x => x.val) ++ qs.map (fun p => effNat p.2) ∧
      q.val = b'.size ⦄
  | [], b, b', ids, effs, pp, i, henc, h, hp, hn, hids, heffs => by
    cases henc
    unfold cepa.rd_policies_loop
    ite_else
    simp only [WP.spec_ok]
    intro ids' effs' q hq; cases hq
    exact ⟨by simp, by simp, hp⟩
  | p :: qs, b, b', ids, effs, pp, i, henc, h, hp, hn, hids, heffs => by
    obtain ⟨b1, hb1, hr⟩ := except_bind_ok henc
    have h1 : Pre b1 v := h.of_ext (foldEx_ext pairF_ext hr)
    unfold pairF at hb1
    obtain ⟨b0, hb0, hb1'⟩ := except_bind_ok hb1
    cases hb1'
    simp at hn
    unfold cepa.rd_policies_loop
    ite_then
    apply WP.spec_bind (rd_string_enc hb0 (h1.of_ext (BExt.pushU8 _ _)) pp hp)
    rintro r hr1
    rcases r with ⟨bs, q⟩ | e
    · obtain ⟨hbs, hq⟩ := hr1 _ _ rfl
      rsimp
      apply WP.spec_bind (rd_byte_enc h1 q hq)
      rintro r ⟨y, q2, rfl, hy, hq2⟩
      rsimp
      have hyv : y.val = effNat p.2 := by
        rw [toU8_val hy, effectCode_toNat]
      have hle : effNat p.2 ≤ 1 := by cases p.2 <;> simp [effNat]
      ite_else
      have hl1 : ids.length < Usize.max := by scalar_tac
      have hl2 : effs.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec ids _ hl1 as ⟨ids1, hids1⟩
      step with alloc.vec.Vec.push_spec effs _ hl2 as ⟨effs1, heffs1⟩
      step as ⟨i1, hi1⟩
      apply spec_mono (rd_policies_loop_enc v n qs _ b' ids1 effs1 q2 i1 hr h
        (by rw [hq2, size_pushU8]) (by scalar_tac)
        (by have : ids1.length = ids.length + 1 := by simp [alloc.vec.Vec.length, hids1]
            scalar_tac)
        (by have : effs1.length = effs.length + 1 := by simp [alloc.vec.Vec.length, heffs1]
            scalar_tac))
      intro r hr' ids' effs' q' hq'
      obtain ⟨e1, e2, e5⟩ := hr' ids' effs' q' hq'
      refine ⟨?_, ?_, e5⟩
      · rw [e1, hids1]; simp [hbs]
      · rw [e2, heffs1]; simp [hyv]
    · rsimp
      intro ids' effs' q h; cases h

/-! ### The compiled policy set -/

theorem header_bytes :
    (pushU32 "CEPA".toUTF8 Wire.version).data.toList = [67, 69, 80, 65, 1, 0, 0, 0] := by decide

/-- `encodeMetadata` writes the version, the hash of `hashSize` bytes, the payload, then the
    number of sections and the sections. -/
theorem encodeMetadata_ok {b b' : ByteArray} {md : Wire.Metadata}
    (h : Wire.encodeMetadata b md = .ok b') :
    md.hash.size = Wire.hashSize ∧ md.schemaId.size = Wire.hashSize ∧ ∃ b1,
      (wire% str) (pushBytes (pushBytes (pushU32 b Wire.version) md.hash) md.schemaId)
        md.payload = .ok b1 ∧
      md.sections.length < 2^32 ∧
      Wire.sectionsBody (pushU32 b1 md.sections.length.toUInt32) md.sections = .ok b' := by
  unfold Wire.encodeMetadata at h
  split at h
  · rename_i hh
    obtain ⟨b1, hb1, h⟩ := except_bind_ok h
    unfold Wire.encodeSections at h
    obtain ⟨b2, hb2, h⟩ := except_bind_ok h
    obtain ⟨hl, rfl⟩ := u32_ok hb2
    exact ⟨hh.1, hh.2, b1, hb1, hl, h⟩
  · cases h

/-! ### The sections -/

/-- `sectionsBody` only appends. -/
theorem sectionsBody_ext : ∀ {ss : List (UInt32 × ByteArray)} {b b' : ByteArray},
    Wire.sectionsBody b ss = .ok b' → BExt b b'
  | [], b, b', h => by simp only [Wire.sectionsBody] at h; cases h; exact BExt.refl _
  | (i, s) :: ss, b, b', h => by
    simp only [Wire.sectionsBody] at h
    split at h
    · exact (((BExt.pushU32 _ _).trans (BExt.pushU32 _ _)).trans (BExt.pushBytes _ _)).trans
        (sectionsBody_ext h)
    · cases h

/-- The sections the decoder returns, as ids and the bytes of their spans in the input `v`. -/
def secL (v : alloc.vec.Vec Std.U8) (ss : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)) :
    List (Nat × List UInt8) :=
  ss.val.map fun x => (x.1.val, ((v.val.drop x.2.1.val).take x.2.2.val).map toU8)

/-- The sections `encodeMetadata` writes, as ids and bytes. -/
def secW (ss : List (UInt32 × ByteArray)) : List (Nat × List UInt8) :=
  ss.map fun x => (x.1.toNat, x.2.data.toList)

/-- The offset and the length of the links section among the sections `qs` written from `b`
    (`sectionsBody`), or `ls` if there is none: the last section of id `sectionLinks`. -/
def lsOf : ByteArray → List (UInt32 × ByteArray) → Option (Nat × Nat) → Option (Nat × Nat)
  | _, [], ls => ls
  | b, (i, s) :: qs, ls =>
    lsOf (pushBytes (pushU32 (pushU32 b i) s.size.toUInt32) s) qs
      (if i = Wire.sectionLinks then some ((pushU32 (pushU32 b i) s.size.toUInt32).size, s.size)
       else ls)

/-- An optional span as numbers. -/
def lsN (ls : Option (Std.Usize × Std.Usize)) : Option (Nat × Nat) :=
  ls.map fun x => (x.1.val, x.2.val)

theorem section_links_iff {y : Std.U32} {id : UInt32} (hy : toU32 y = id) :
    y = cepa.SECTION_LINKS ↔ id = Wire.sectionLinks := by
  have hv : y.val = id.toNat := by rw [← hy]; exact (toU32_toNat y).symm
  have hL : cepa.SECTION_LINKS.val = 2147483649 := by unfold cepa.SECTION_LINKS; rfl
  constructor
  · intro h
    have : id.toNat = Wire.sectionLinks.toNat := by rw [← hv, h, hL]; rfl
    exact UInt32.toNat_inj.1 this
  · intro h
    apply UScalar.eq_of_val_eq
    rw [hv, h, hL]; rfl

theorem rd_sections_loop_enc (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    ∀ (qs : List (UInt32 × ByteArray)) (b b' : ByteArray)
      (ss : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)) (ls : Option (Std.Usize × Std.Usize))
      (pp : Std.Usize) (last : Std.U32) (i : Std.Usize),
    Wire.sectionsBody b qs = .ok b' → Pre b' v → pp.val = b.size →
    n.val = i.val + qs.length → ss.length ≤ i.val →
    cepa.rd_sections_loop v n ss ls pp last i ⦃ r => ∀ ss' ls' q, r = .Ok (ss', ls', q) →
      secL v ss' = secL v ss ++ secW (qs.filter (fun x => x.1 ≠ Wire.sectionLinks)) ∧
      q.val = b'.size ∧ lsN ls' = lsOf b qs (lsN ls) ⦄
  | [], b, b', ss, ls, pp, last, i, henc, h, hp, hn, hss => by
    simp only [Wire.sectionsBody] at henc
    cases henc
    unfold cepa.rd_sections_loop
    ite_else
    simp only [WP.spec_ok]
    intro ss' ls' q hq; cases hq
    exact ⟨by simp [secW], hp, rfl⟩
  | (id, s) :: qs, b, b', ss, ls, pp, last, i, henc, h, hp, hn, hss => by
    simp only [Wire.sectionsBody] at henc
    split at henc
    · rename_i hsz
      have h1 : Pre (pushBytes (pushU32 (pushU32 b id) s.size.toUInt32) s) v :=
        h.of_ext (sectionsBody_ext henc)
      simp only [List.length_cons] at hn
      unfold cepa.rd_sections_loop
      ite_then
      apply WP.spec_bind (rd_word_enc (h1.of_ext ((BExt.pushU32 _ _).trans (BExt.pushBytes _ _)))
        pp hp)
      rintro r ⟨y, q, rfl, hy, hq⟩
      rsimp
      have hlinks := section_links_iff hy
      split
      · simp only [WP.spec_ok]; intro _ _ _ h; cases h
      have hl1 := h1.size_le
      simp only [size_pushBytes, size_pushU32] at hl1
      have hq2' : ∀ q2 : Std.Usize, q2.val = (pushU32 b id).size + 4 →
          q2.val = (pushU32 (pushU32 b id) s.size.toUInt32).size := by
        intro q2 h2; simp only [h2, size_pushU32]
      -- the rest of the body, the same after both checks of the id
      have body : ∀ (hid : y = cepa.SECTION_LINKS ∨ ¬ y = cepa.SECTION_LINKS),
          (do
            let r1 ← decode.rd_word v q
            match r1 with
            | core.result.Result.Ok x1 =>
              let (len, q1) := x1
              let len1 ← lift (UScalar.cast .Usize len)
              let i1 := alloc.vec.Vec.len v
              let i2 ← i1 - q1
              if len1 > i2
              then
                ok (core.result.Result.Err (cepa.CepaError.Decode
                  (decode.DecodeError.End q1)))
              else
                let (ss1, ls1) ←
                  if y = cepa.SECTION_LINKS
                  then ok (ss, some (q1, len1))
                  else
                    do
                    let ss2 ← alloc.vec.Vec.push ss (y, q1, len1)
                    ok (ss2, ls)
                let p1 ← q1 + len1
                let i3 ← i + 1#usize
                cepa.rd_sections_loop v n ss1 ls1 p1 y i3
            | core.result.Result.Err e =>
              ok (core.result.Result.Err (cepa.CepaError.Decode e))) ⦃ r =>
            ∀ ss' ls' q, r = .Ok (ss', ls', q) →
              secL v ss' = secL v ss ++
                secW (((id, s) :: qs).filter (fun x => x.1 ≠ Wire.sectionLinks)) ∧
              q.val = b'.size ∧ lsN ls' = lsOf b ((id, s) :: qs) (lsN ls) ⦄ := by
        intro _
        apply WP.spec_bind (rd_word_enc (h1.of_ext (BExt.pushBytes _ _)) q
          (by rw [hq, size_pushU32]))
        rintro r ⟨y2, q2, rfl, hy2, hq2⟩
        rsimp
        have hy2v : y2.val = s.size := by
          rw [toU32_val hy2]; exact UInt32.toNat_ofNat_of_lt' hsz
        have hq2'' := hq2' q2 hq2
        simp only [lift, Std.bind_ok]
        have hqv : q2.val ≤ (alloc.vec.Vec.len v).val := by
          simp only [alloc.vec.Vec.len_val]; simp only [size_pushU32] at hq2''; scalar_tac
        step as ⟨i2, hi2⟩
        split
        · exfalso
          have : (UScalar.cast .Usize y2 : Std.Usize).val = y2.val := U32.cast_Usize_val_eq y2
          simp only [size_pushU32] at hq2''
          scalar_tac
        have hcast : (UScalar.cast .Usize y2 : Std.Usize).val = s.size := by
          rw [U32.cast_Usize_val_eq, hy2v]
        have hbs := h1.bytes_append
        split
        · rename_i hyl
          have hidl : id = Wire.sectionLinks := hlinks.1 hyl
          simp only [Std.bind_ok]
          step as ⟨p1, hp1⟩
          step as ⟨i3, hi3⟩
          apply spec_mono (rd_sections_loop_enc v n qs _ b' ss _ p1 y i3 henc h
            (by simp only [hp1, hq2'', hcast, size_pushBytes]) (by scalar_tac) (by scalar_tac))
          intro r hr' ss' ls' q' hq'
          obtain ⟨e1, e2, e3⟩ := hr' ss' ls' q' hq'
          refine ⟨?_, e2, ?_⟩
          · rw [e1]; simp [hidl]
          · rw [e3]; simp only [lsOf, hidl, ↓reduceIte, lsN, Option.map_some, hq2'', hcast]
        · rename_i hyl
          have hidl : ¬ id = Wire.sectionLinks := fun e => hyl (hlinks.2 e)
          have hl : ss.length < Usize.max := by scalar_tac
          step with alloc.vec.Vec.push_spec ss _ hl as ⟨ss1, hss1⟩
          step as ⟨p1, hp1⟩
          step as ⟨i3, hi3⟩
          apply spec_mono (rd_sections_loop_enc v n qs _ b' ss1 ls p1 y i3 henc h
            (by simp only [hp1, hq2'', hcast, size_pushBytes]) (by scalar_tac)
            (by have : ss1.length = ss.length + 1 := by simp [alloc.vec.Vec.length, hss1]
                scalar_tac))
          intro r hr' ss' ls' q' hq'
          obtain ⟨e1, e2, e3⟩ := hr' ss' ls' q' hq'
          refine ⟨?_, e2, ?_⟩
          · rw [e1, secL, secL, hss1]
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, secW,
              List.singleton_append, List.filter_cons, hidl, ne_eq, not_false_eq_true,
              decide_true, ↓reduceIte]
            congr 2
            rw [hq2'', hcast, toU32_val hy]
            rw [← hbs, List.map_take, List.map_drop]
          · rw [e3]; simp only [lsOf, hidl, ↓reduceIte]
      split
      · split
        · simp only [WP.spec_ok]; intro _ _ _ h; cases h
        · rename_i hc hne
          exact body (.inl (UScalar.eq_of_val_eq (by simpa using hne)))
      · exact body (by tauto)
    · cases henc

/-- The kind byte `encodePolicySet` writes. -/
def kindNat : Kind → Nat
  | .full => 0
  | .decision => 1

theorem kindCode_toNat (k : Kind) : (Wire.kindCode k).toNat = kindNat k := by
  cases k <;> rfl

theorem cepa_size : "CEPA".toUTF8.size = 4 := by decide

/-- The conclusion of `Decode.decode_correct` for the program `rp` decoded from the bytes of
    the assembled program `cp`: `rp` is `WfP`, pairs with `cp` (`ProgSim`) for the literal table
    of `cp`, holds the literals of `cp` at that table in every memory whose literal segment is
    `rp.lits` (`LitsEnv`). -/
def ProgOK (cp : CompiledProg) (rp : prog.Program) : Prop :=
  Heights.WfP rp ∧ ProgSim ⟨cp.instrs, cp.lits⟩ rp (DecodeInstr.litAddrs (seedLits cp.lits).2) ∧
    (∀ st rq wk : alloc.vec.Vec Std.U8, LitsEnv (Mem.ofVecs st rq rp.lits wk) cp.lits
      (DecodeInstr.litAddrs (seedLits cp.lits).2))

/-- The program of a decoded compiled policy set for `compilePolicySet ps schema kind`: the code of
    `kind` assembles to `cp` (`PathOK`), and the decoded program satisfies `ProgOK` for it. -/
def ArtifactOK (schema : Schema) (ps : Policies) (kind : Kind) (prog : prog.Program) : Prop :=
  ∃ cp, PathOK schema ps kind cp ∧ ProgOK (Cedarc.resolveHints schema.ets cp) prog

/-- `rd_prog` on the bytes of one program of the compiled policy set: the count of result slots,
    then the program. -/
theorem rd_prog_enc (hplat : System.Platform.numBits = 64) {cp : CompiledProg} {nres : Nat} {b b' : ByteArray}
    (hk : ∀ i ∈ cp.instrs.toList, LitKind cp.lits i)
    (henc : Wire.encodeProgram (pushU32 b nres.toUInt32) (toPacked ⟨cp.instrs, cp.lits⟩).1
      (toPacked ⟨cp.instrs, cp.lits⟩).2 = .ok b') (hn : nres < 2^32)
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (nresU : Std.Usize) (hnu : nresU.val = nres) :
    cepa.rd_prog v pos nresU ⦃ r => ∀ rp q, r = .Ok (rp, q) →
      q.val = b'.size ∧ ProgOK cp rp ⦄ := by
  unfold cepa.rd_prog
  apply WP.spec_bind (rd_word_enc (h.of_ext (encodeProgram_ext henc)) pos hp)
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  have hyv : y.val = nres := by rw [toU32_val hy]; exact UInt32.toNat_ofNat_of_lt' hn
  have hc : (UScalar.cast .Usize y : Std.Usize) = nresU := by
    apply UScalar.eq_of_val_eq; rw [U32.cast_Usize_val_eq, hyv, hnu]
  simp only [lift, Std.bind_ok, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (decode_correct hplat (c := ⟨cp.instrs, cp.lits⟩) hk henc h q
    (by rw [hq, size_pushU32]))
  rintro r hr
  rcases r with ⟨rp, p3⟩ | e
  · obtain ⟨hp3, hwf, hsim, hlits⟩ := hr rp p3 rfl
    rsimp
    intro rp' q' h'
    cases h'
    exact ⟨hp3, hwf, hsim, hlits⟩
  · rsimp
    intro rp' q' h'; cases h'

/-- The code of a `PathOK` assembles. -/
theorem PathOK.assemble {schema : Schema} {ps : Policies} {kind : Kind} {cp : CompiledProg}
    (h : PathOK schema ps kind cp) : ∃ n c, assembleProg n c = .ok cp := by
  cases kind with
  | full => obtain ⟨_, _, ha⟩ := h; exact ⟨_, _, ha⟩
  | decision => obtain ⟨_, _, ha⟩ := h; exact ⟨_, _, ha⟩

/-- `rd_links_at` on no links section. -/
theorem rd_links_at_none (v : alloc.vec.Vec Std.U8) (kind : Std.U8)
    (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (effs : alloc.vec.Vec Std.U8) :
    cepa.rd_links_at v none kind ids effs ⦃ r => ∀ lk, r = .Ok lk →
      lk.templates.val = [] ∧ lk.links.val = [] ⦄ := by
  unfold cepa.rd_links_at links.no_links
  simp only [Std.bind_ok, WP.spec_ok]
  intro lk h; cases h
  exact ⟨rfl, rfl⟩

/-- No section of `qs` is the links section: `lsOf` keeps `ls`. -/
theorem lsOf_noLinks : ∀ (b : ByteArray) (qs : List (UInt32 × ByteArray)) (ls : Option (Nat × Nat)),
    (∀ x ∈ qs, x.1 < Wire.sectionCritical) → lsOf b qs ls = ls
  | _, [], _, _ => rfl
  | b, (i, s) :: qs, ls, h => by
    have hi : i ≠ Wire.sectionLinks := by
      intro e; have := h (i, s) (by simp); rw [e] at this
      simp only at this
      exact absurd this (by decide)
    simp only [lsOf, hi, ↓reduceIte]
    exact lsOf_noLinks _ qs ls (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem filter_noLinks (qs : List (UInt32 × ByteArray))
    (h : ∀ x ∈ qs, x.1 < Wire.sectionCritical) :
    qs.filter (fun x => x.1 ≠ Wire.sectionLinks) = qs := by
  apply List.filter_eq_self.2
  intro x hx
  have := h x hx
  have hne : x.1 ≠ Wire.sectionLinks := by
    intro e; rw [e] at this; exact absurd this (by decide)
  simpa using hne

/-- The number of result slots of the main program of a set whose header has `n` entries, `nl`
    of them links. -/
def slotsOf (n nl : Nat) : Kind → Nat
  | .full => n - nl
  | .decision => 1

-- The sections add one more level of reads to a long proof; the default heartbeats do not
-- cover it.
set_option maxHeartbeats 400000 in
/-- `decode_policy_set` on bytes written as `encodePolicySet` writes them, with the sections
    `secs` (those of `md`, then possibly the links section), the policy table `hdr`, the kind
    `kind` and a program `cp` with `nres` result slots; `hlinks` is what `rd_links_at` returns on
    the links section found in `secs` (`lsOf`), a set of links satisfying `Q` with `nl` links.
    Then `decode_policy_set` returns, and if it returns a policy set `kps`, its fields are those
    of the bytes and `Q kps.links`. -/
theorem decode_gen (hplat : System.Platform.numBits = 64) {md : Wire.Metadata}
    {secs : List (UInt32 × ByteArray)} {hdr : List (PolicyID × Effect)} {kind : Kind}
    {cp : CompiledProg} {nres nl : Nat} {b0 b2 bytes : ByteArray}
    (hmd : Wire.encodeMetadata "CEPA".toUTF8 { md with sections := secs } = .ok b0)
    (hcrit : ∀ x ∈ secs, x.1 < Wire.sectionCritical ∨ x.1 = Wire.sectionLinks)
    (hl1 : hdr.length < 2^32)
    (hb2 : foldEx pairF hdr (pushU32 b0 hdr.length.toUInt32) = .ok b2)
    (hlk : ∀ i ∈ cp.instrs.toList, LitKind cp.lits i)
    (hb3 : Wire.encodeProgram (pushU32 (pushU8 b2 (Wire.kindCode kind)) nres.toUInt32)
      (toPacked ⟨cp.instrs, cp.lits⟩).1 (toPacked ⟨cp.instrs, cp.lits⟩).2 = .ok bytes)
    (hnres : nres = slotsOf hdr.length nl kind)
    (hnl : nl ≤ hdr.length)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    (Q : links.KLinks → Prop)
    (hlinks : ∀ b1, (wire% str) (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash)
        md.schemaId) md.payload = .ok b1 →
      ∀ (lsec : Option (Std.Usize × Std.Usize)) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
        (effs : alloc.vec.Vec Std.U8),
      lsN lsec = lsOf (pushU32 b1 secs.length.toUInt32) secs none →
      ids.val.map (fun x => x.val.map toU8) = hdr.map (fun x => utf8 x.1) →
      effs.val.map (fun x => x.val) = hdr.map (fun x => effNat x.2) →
      cepa.rd_links_at v lsec ⟨BitVec.ofNat 8 (kindNat kind)⟩ ids effs ⦃ r =>
        ∀ lk, r = .Ok lk → Q lk ∧ lk.links.length = nl ⦄) :
    cepa.decode_policy_set v ⦃ r => ∀ kps, r = .Ok kps →
      ((v.val.drop 8).take 32).map toU8 = md.hash.data.toList ∧
      ((v.val.drop 40).take 32).map toU8 = md.schemaId.data.toList ∧
      kps.payload.val.map toU8 = utf8 md.payload ∧
      kps.version.val = Wire.version.toNat ∧
      secL v kps.sections = secW (secs.filter (fun x => x.1 ≠ Wire.sectionLinks)) ∧
      kps.ids.val.map (fun x => x.val.map toU8) = hdr.map (fun x => utf8 x.1) ∧
      kps.effects.val.map (fun x => x.val) = hdr.map (fun x => effNat x.2) ∧
      kps.kind.val = kindNat kind ∧
      ProgOK cp kps.prog ∧ Q kps.links ⦄ := by
  obtain ⟨hhs, hsid, b1, hpay, hsl, hsec⟩ := encodeMetadata_ok hmd
  simp only at hhs hsid hpay hsl hsec
  have hpre : Pre bytes v := by rw [DecodeInstr.Pre, hv]
  have e4 : BExt (pushU8 b2 (Wire.kindCode kind)) bytes :=
    (BExt.pushU32 _ _).trans (encodeProgram_ext hb3)
  have e2 : BExt b2 bytes := (BExt.pushU8 _ _).trans e4
  have e1 : BExt (pushU32 b0 hdr.length.toUInt32) bytes :=
    (foldEx_ext pairF_ext hb2).trans e2
  have eP : BExt b0 bytes := (BExt.pushU32 _ _).trans e1
  have eS : BExt (pushU32 b1 secs.length.toUInt32) bytes :=
    (sectionsBody_ext hsec).trans eP
  have eB1 : BExt b1 bytes := (BExt.pushU32 _ _).trans eS
  have eI : BExt (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) md.schemaId)
      bytes := (str_ext hpay).trans eB1
  have eH : BExt (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) bytes :=
    (BExt.pushBytes _ _).trans eI
  have e0 : BExt (pushU32 "CEPA".toUTF8 Wire.version) bytes := (BExt.pushBytes _ _).trans eH
  have hvlen : v.length = bytes.size := by
    have := congrArg List.length hv
    simp only [List.length_map] at this
    rw [DecodeLits.size_eq_length]; exact this
  -- The first 8 bytes of the input.
  have hhead : (v.val.map toU8).take 8 = [67, 69, 80, 65, 1, 0, 0, 0] := by
    obtain ⟨t, ht⟩ := e0
    rw [hv, ← ht, header_bytes]; rfl
  have hbyte : ∀ (i : Nat) (x : UInt8), i < 8 →
      ([67, 69, 80, 65, 1, 0, 0, 0] : List UInt8)[i]? = some x →
      ∃ hi : i < v.val.length, v.val[i].val = x.toNat := by
    intro i x hi hx
    have hlen : 8 ≤ v.val.length := by
      have := congrArg List.length hhead; simp at this; omega
    refine ⟨by omega, ?_⟩
    have := congrArg (fun l => l[i]?) hhead
    simp only [List.getElem?_take, hi, ite_true, List.getElem?_map,
      List.getElem?_eq_getElem (show i < v.val.length by omega), Option.map_some] at this
    rw [hx] at this
    exact toU8_val (Option.some.inj this)
  obtain ⟨_, h0⟩ := hbyte 0 67 (by omega) rfl
  obtain ⟨_, h1⟩ := hbyte 1 69 (by omega) rfl
  obtain ⟨_, h2⟩ := hbyte 2 80 (by omega) rfl
  obtain ⟨_, h3⟩ := hbyte 3 65 (by omega) rfl
  unfold cepa.decode_policy_set
  dsimp only
  by_cases hmx : alloc.vec.Vec.len v > cepa.POLICY_SET_MAX
  · simp only [hmx, ↓reduceIte]
    rsimp
    intro kps h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hmx)]
  have hn4 : ¬ (alloc.vec.Vec.len v < 4#usize) := by scalar_tac
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn4)]
  simp only [UInt8.toNat_ofNat] at h0 h1 h2 h3
  step as ⟨i1, hi1⟩
  split
  · exfalso
    have := ‹(i1 != 67#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  step as ⟨i2, hi2⟩
  split
  · exfalso
    have := ‹(i2 != 69#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  step as ⟨i3, hi3⟩
  split
  · exfalso
    have := ‹(i3 != 80#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  step as ⟨i4, hi4⟩
  split
  · exfalso
    have := ‹(i4 != 65#u8) = true›
    simp only [bne_iff_ne, ne_eq] at this
    scalar_tac
  -- The version.
  apply WP.spec_bind (rd_word_enc (hpre.of_ext e0) 4#usize (by rw [cepa_size]; rfl))
  rintro r ⟨y, q, rfl, hy, hq⟩
  rsimp
  have hy1 : y.val = 1 := by rw [toU32_val hy]; rfl
  have hA : cepa.CEPA_VERSION.val = 1 := by unfold cepa.CEPA_VERSION; rfl
  have hM : cepa.CEPA_MIN_VERSION.val = 1 := by unfold cepa.CEPA_MIN_VERSION; rfl
  split
  · exfalso; scalar_tac
  split
  · exfalso; scalar_tac
  -- The hash and the payload.
  have hH : (pushU32 "CEPA".toUTF8 Wire.version).size = 8 := by
    rw [size_pushU32, cepa_size]
  have hAt : cepa.SCHEMA_ID_AT.val = 40 := by unfold cepa.SCHEMA_ID_AT; rfl
  have hLn : cepa.HASH_LEN.val = 32 := by unfold cepa.HASH_LEN; rfl
  have hhs' : md.hash.size = 32 := hhs
  have hsid' : md.schemaId.size = 32 := hsid
  have hhash : ((v.val.drop 8).take 32).map toU8 = md.hash.data.toList := by
    have := (hpre.of_ext eH).bytes_append
    rw [hH, hhs'] at this
    exact this
  have hsidb : ((v.val.drop 40).take 32).map toU8 = md.schemaId.data.toList := by
    have := (hpre.of_ext eI).bytes_append
    rw [size_pushBytes, hH, hhs', hsid'] at this
    exact this
  have hlH := (hpre.of_ext eI).size_le
  simp only [size_pushBytes, hH, hhs', hsid'] at hlH
  step as ⟨i6, hi6⟩
  split
  · exfalso; scalar_tac
  have hqh : i6.val =
      (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) md.schemaId).size := by
    rw [hi6, size_pushBytes, size_pushBytes, hH, hhs', hsid', hAt, hLn]
  apply WP.spec_bind (rd_string_enc hpay (hpre.of_ext eB1) i6 hqh)
  rintro r hr
  rcases r with ⟨pl, qp⟩ | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hpl, hqp⟩ := hr _ _ rfl
  rsimp
  -- The sections.
  apply WP.spec_bind (rd_count_enc (hpre.of_ext eS) qp hqp)
  rintro r hr
  rcases r with ⟨ns, qs⟩ | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hns, hqs⟩ := hr _ _ rfl
  rsimp
  have hns' : ns.val = secs.length := by rw [hns]; exact UInt32.toNat_ofNat_of_lt' hsl
  apply WP.spec_bind (rd_sections_loop_enc v ns secs _ b0 (alloc.vec.Vec.new _) none qs 0#u32
    0#usize hsec (hpre.of_ext eP) (by rw [hqs, size_pushU32]) (by simp [hns'])
    (by simp [alloc.vec.Vec.length]))
  rintro r hr
  rcases r with ⟨secs', lsec, qs2⟩ | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hsecs, hqs2, hlsec⟩ := hr _ _ _ rfl
  rsimp
  -- The policy table.
  apply WP.spec_bind (rd_count_enc (hpre.of_ext e1) qs2 hqs2)
  rintro r hr
  rcases r with ⟨n, q1⟩ | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hn, hq1⟩ := hr _ _ rfl
  rsimp
  have hn' : n.val = hdr.length := by rw [hn]; exact UInt32.toNat_ofNat_of_lt' hl1
  apply WP.spec_bind (rd_policies_loop_enc v n hdr _ b2
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) q1 0#usize hb2 (hpre.of_ext e2)
    (by rw [hq1]; simp only [size_pushU32])
    (by simp [hn']) (by simp [alloc.vec.Vec.length]) (by simp [alloc.vec.Vec.length]))
  rintro r hr
  rcases r with ⟨ids, effs, p2⟩ | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hids, heffs, hp2⟩ := hr _ _ _ rfl
  simp only [alloc.vec.Vec.new] at hids heffs
  rsimp
  -- The kind byte.
  apply WP.spec_bind (rd_byte_enc (hpre.of_ext e4) p2 hp2)
  rintro r ⟨y, p3, rfl, hy, hp3⟩
  rsimp
  have hyv : y.val = kindNat kind := by rw [toU8_val hy, kindCode_toNat]
  have hyk : y = ⟨BitVec.ofNat 8 (kindNat kind)⟩ := by
    apply UScalar.eq_of_val_eq; rw [hyv]
    show kindNat kind = (BitVec.ofNat 8 (kindNat kind)).toNat
    rw [BitVec.toNat_ofNat]; cases kind <;> rfl
  have hp3' : p3.val = (pushU8 b2 (Wire.kindCode kind)).size := by
    rw [hp3, size_pushU8]
  have hkok : cepa.kind_ok y = Result.ok true := by
    unfold cepa.kind_ok
    have hF : cepa.KIND_FULL.val = 0 := by unfold cepa.KIND_FULL; rfl
    have hD : cepa.KIND_DECISION.val = 1 := by unfold cepa.KIND_DECISION; rfl
    cases kind with
    | full =>
      have : y = cepa.KIND_FULL := UScalar.eq_of_val_eq (by rw [hyv, hF]; rfl)
      simp [this]
    | decision =>
      have h1 : ¬ y = cepa.KIND_FULL := by
        intro e; have := congrArg UScalar.val e; rw [hyv, hF] at this; simp [kindNat] at this
      have h2 : y = cepa.KIND_DECISION := UScalar.eq_of_val_eq (by rw [hyv, hD]; rfl)
      simp [h2]
  rw [hkok, Std.bind_ok]
  simp only [↓reduceIte]
  -- The links section.
  rw [hyk]
  apply WP.spec_bind (hlinks b1 hpay lsec ids effs (by rw [hlsec]; rfl) hids heffs)
  rintro r hr
  rcases r with lk | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hQ, hnlk⟩ := hr lk rfl
  rsimp
  -- The number of result slots of the program.
  have hslots : cepa.prog_slots ⟨BitVec.ofNat 8 (kindNat kind)⟩ n (alloc.vec.Vec.len lk.links)
      ⦃ r => r.val = nres ⦄ := by
    unfold cepa.prog_slots
    have hF : cepa.KIND_FULL.val = 0 := by unfold cepa.KIND_FULL; rfl
    cases kind with
    | full =>
      have : (⟨BitVec.ofNat 8 (kindNat .full)⟩ : Std.U8) = cepa.KIND_FULL :=
        UScalar.eq_of_val_eq (by rw [hF]; rfl)
      simp only [this, ↓reduceIte]
      have hle : (alloc.vec.Vec.len lk.links).val ≤ n.val := by
        simp only [alloc.vec.Vec.len_val]; rw [hn']; exact hnlk ▸ hnl
      step as ⟨z, hz⟩
      rw [hz, hnres, hn']; simp only [alloc.vec.Vec.len_val, hnlk, slotsOf]
    | decision =>
      have : ¬ (⟨BitVec.ofNat 8 (kindNat .decision)⟩ : Std.U8) = cepa.KIND_FULL := by
        intro e; have := congrArg UScalar.val e; rw [hF] at this; exact absurd this (by decide)
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [hnres]; rfl
  apply WP.spec_bind hslots
  rintro nresU hnu
  have hnr : nres < 2^32 := by
    rw [hnres]; cases kind <;> simp only [slotsOf] <;> omega
  -- The program, then no trailing bytes.
  apply WP.spec_bind (rd_prog_enc hplat (cp := cp) hlk hb3 hnr hpre p3 hp3' nresU hnu)
  rintro r hr
  rcases r with ⟨rp, p4⟩ | e
  swap
  · rsimp
    intro kps h; cases h
  obtain ⟨hp4, hrp⟩ := hr rp p4 rfl
  rsimp
  split
  · exfalso
    have := ‹(p4 != alloc.vec.Vec.len v) = true›
    simp only [bne_iff_ne, ne_eq] at this
    clear * - this hp4 hvlen
    scalar_tac
  · simp only [WP.spec_ok]
    intro kps hk
    cases hk
    refine ⟨hhash, hsidb, hpl, hy1, by simpa [secL] using hsecs, hids, heffs, ?_, hrp, hQ⟩
    show (⟨BitVec.ofNat 8 (kindNat kind)⟩ : Std.U8).val = kindNat kind
    rw [← hyk]; exact hyv

/-- `decode_policy_set` on the bytes of `compilePolicySetEncoded ps schema kind md` returns (no
    panic, no divergence), and if it returns a policy set `kps`:

    * the 32 bytes at 8 and at 40 of the input (`HASH_AT`, `SCHEMA_ID_AT`) are the hash and
      the schema id of `md`, and `kps.payload` the UTF-8 bytes of its payload;
    * `kps.version` is `Wire.version`, and the spans of `kps.sections` hold the sections of
      `md`;
    * `kps.ids` are the UTF-8 bytes of the policy ids, and `kps.effects` their effects (0 for
      permit, 1 for forbid), in the order of `ps`;
    * `kps.kind` is the kind byte of `kind` (0 for `.full`, 1 for `.decision`);
    * `kps.prog` satisfies the conclusion of `Decode.decode_correct` for the assembled code of
      `kind` (`ArtifactOK`);
    * `kps.links` has no template and no link (the compiled policy set has no links section). -/
theorem decode_policy_set_correct (hplat : System.Platform.numBits = 64) {schema : Schema}
    {ps : Policies} {kind : Kind} {md : Wire.Metadata} {bytes : ByteArray}
    (h : Cedarc.compilePolicySetEncoded ps schema kind md = .ok bytes) (v : alloc.vec.Vec Std.U8)
    (hv : v.val.map toU8 = bytes.data.toList) :
    cepa.decode_policy_set v ⦃ r => ∀ kps, r = .Ok kps →
      ((v.val.drop 8).take 32).map toU8 = md.hash.data.toList ∧
      ((v.val.drop 40).take 32).map toU8 = md.schemaId.data.toList ∧
      kps.payload.val.map toU8 = utf8 md.payload ∧
      kps.version.val = Wire.version.toNat ∧
      secL v kps.sections = secW md.sections ∧
      kps.ids.val.map (fun x => x.val.map toU8) = ps.map (fun p => utf8 p.id) ∧
      kps.effects.val.map (fun x => x.val) = ps.map (fun p => effNat p.effect) ∧
      kps.kind.val = kindNat kind ∧
      ArtifactOK schema ps kind kps.prog ∧
      kps.links.templates.val = [] ∧ kps.links.links.val = [] ⦄ := by
  obtain ⟨cp, b2, hpath, hl1, ⟨b0, hmd, hb2⟩, hb3, hcrit⟩ := compilePolicySetEncoded_ok h
  obtain ⟨_, _, hasm⟩ := hpath.assemble
  have hlk := resolveHints_litKind (ets := schema.ets) (assembleProg_litKind hasm)
  rw [← foldEx_pairF] at hb2
  have hmd' : Wire.encodeMetadata "CEPA".toUTF8 { md with sections := md.sections } = .ok b0 := hmd
  have H := decode_gen hplat (secs := md.sections) (hdr := ps.map fun p => (p.id, p.effect))
    (nl := 0) hmd' (fun x hx => .inl (hcrit x hx)) (by simpa using hl1)
    (by simpa using hb2) hlk hb3 (by cases kind <;> simp [nresOf, slotsOf]) (Nat.zero_le _) v hv
    (fun lk => lk.templates.val = [] ∧ lk.links.val = [])
    (fun b1 _ lsec ids effs hls _ _ => by
      rw [lsOf_noLinks _ _ _ hcrit] at hls
      cases lsec with
      | some x => cases hls
      | none =>
        apply WP.spec_mono (rd_links_at_none v _ ids effs)
        intro r hr lk hlk
        obtain ⟨h1, h2⟩ := hr lk hlk
        exact ⟨⟨h1, h2⟩, by simp [alloc.vec.Vec.length, h2]⟩)
  apply WP.spec_mono H
  intro r hr kps hk
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hr kps hk
  refine ⟨e1, e2, e3, e4, ?_, by simpa [Function.comp_def] using e6,
    by simpa [Function.comp_def] using e7, e8, ⟨cp, hpath, e9⟩, e10⟩
  rw [e5, filter_noLinks _ hcrit]

end CedarxProofs.Artifact
