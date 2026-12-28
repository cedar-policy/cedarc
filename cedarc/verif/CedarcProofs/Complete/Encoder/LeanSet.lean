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
import CedarcProofs.Complete.Encoder.LeanWire

/-!
# Success of the Lean writer of compiled policy sets

`Wire.encodePolicySet` returns when the metadata has a 32-byte hash and schema id and no
critical section, a set with templates has a 32-byte links digest and, on the decision kind,
a forbids program, every program has the shape the writer accepts (`SetShape`), and the wire
measure `wSet` of the metadata and the set is below `2^32` (`encodePolicySet_fit`).
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (PolicyID Effect EntityUID)
open Cedarx Cedarx.Packed
namespace CedarcProofs

def wSec (x : UInt32 × ByteArray) : Nat := 8 + x.2.size

/-- The wire measure of the metadata. -/
def wMeta (md : Wire.Metadata) : Nat :=
  4 + md.hash.size + md.schemaId.size + wStr md.payload + 4 + md.sections.length +
    (md.sections.map wSec).sum

def wPol (x : PolicyID × Effect) : Nat := wStr x.1 + 1

/-- The wire measure of the part of a policy set after its links section. -/
def wBody (md : Wire.Metadata) (cps : PCompiledPolicySet) : Nat :=
  4 + wMeta md + 4 + cps.policies.length + (cps.policies.map wPol).sum + 1 + wProg cps.prog

def wTpl (t : PTemplate) : Nat := wStr t.id + 7 + wProg t.prog

def wUid (u : EntityUID) : Nat := wStr (encName u.ty) + wStr u.eid

def wLink (l : PLink) : Nat := wStr l.id + 4 + l.tpl + (l.uids.map wUid).sum

/-- The wire measure of the links section. -/
def wLinks (cps : PCompiledPolicySet) : Nat :=
  cps.linksDigest.size + 4 + cps.templates.length + (cps.templates.map wTpl).sum + 4 +
    cps.links.length + (cps.links.map wLink).sum + (cps.forbids.map wProg).getD 0

/-- The wire measure of a compiled policy set with its metadata: its body, and with templates
    its links section. -/
def wSet (md : Wire.Metadata) (cps : PCompiledPolicySet) : Nat :=
  wBody md cps + (if cps.templates = [] then 0 else 9 + wLinks cps)

/-- Every program of the set has the shape the Lean writer accepts. -/
def SetShape (cps : PCompiledPolicySet) : Prop :=
  ProgShape cps.prog ∧ (∀ t ∈ cps.templates, ProgShape t.prog) ∧
    (∀ f, cps.forbids = some f → ProgShape f)

theorem metadata_fit (b : ByteArray) (md : Wire.Metadata) (hh : md.hash.size = Wire.hashSize)
    (hs : md.schemaId.size = Wire.hashSize) (h : wMeta md < 4294967296) :
    ∃ y, Wire.encodeMetadata b md = .ok y ∧ y.size ≤ b.size + wMeta md := by
  unfold wMeta at h
  unfold Wire.encodeMetadata
  simp only [hh, hs, and_self, ↓reduceIte]
  obtain ⟨y1, hy1, e1⟩ := str_fit (pushBytes (pushBytes (pushU32 b Wire.version) md.hash) md.schemaId)
    (s := md.payload) (by omega)
  rw [hy1]
  simp only [Bind.bind, Except.bind]
  unfold Wire.encodeSections
  rw [u32_fit _ (by omega)]
  simp only [Bind.bind, Except.bind]
  rw [sectionsBody_eq]
  obtain ⟨y2, hy2, e2⟩ := foldE_fit secStep wSec (fun b x hx => by
    simp only [secStep]
    simp only [show x.2.size < 4294967296 by unfold wSec at hx; omega, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [size_pushBytes, size_pushU32, wSec]; omega) md.sections _ (by omega)
  refine ⟨y2, hy2, ?_⟩
  simp only [size_pushU32, size_pushBytes] at e1 e2
  unfold wMeta; omega

theorem setBody_fit (md : Wire.Metadata) (cps : PCompiledPolicySet)
    (hh : md.hash.size = Wire.hashSize) (hs : md.schemaId.size = Wire.hashSize)
    (hp : ProgShape cps.prog) (h : wBody md cps < 4294967296) :
    ∃ y, setBody md cps = .ok y ∧ y.size ≤ wBody md cps := by
  unfold wBody at h
  unfold setBody
  obtain ⟨y1, hy1, e1⟩ := metadata_fit "CEPA".toUTF8 md hh hs (by omega)
  rw [hy1]
  simp only [Except.bind]
  rw [u32_fit _ (by omega)]
  simp only
  obtain ⟨y2, hy2, e2⟩ := foldE_fit polStep wPol (fun b x hx => by
    simp only [polStep]
    obtain ⟨y, hy, e⟩ := str_fit b (s := x.1) (by unfold wPol at hx; omega)
    rw [hy]
    exact ⟨_, rfl, by simp only [size_pushU8, wPol]; omega⟩) cps.policies _ (by omega)
  rw [hy2]
  simp only
  obtain ⟨y3, hy3, e3⟩ := encodeProg_fit (pushU8 y2 (Wire.kindCode cps.kind)) cps.prog hp (by omega)
  refine ⟨y3, hy3, ?_⟩
  have : "CEPA".toUTF8.size = 4 := by decide
  simp only [size_pushU32, size_pushU8] at e2 e3
  unfold wBody; omega

theorem tplStep_fit (b : ByteArray) (t : PTemplate) (hp : ProgShape t.prog) (h : wTpl t < 4294967296) :
    ∃ y, tplStep b t = .ok y ∧ y.size ≤ b.size + wTpl t := by
  unfold wTpl at h
  unfold tplStep
  obtain ⟨y1, hy1, e1⟩ := str_fit b (s := t.id) (by omega)
  rw [hy1]
  simp only [Except.bind]
  obtain ⟨y2, hy2, e2⟩ := encodeProg_fit ByteArray.empty t.prog hp (by omega)
  rw [hy2]
  simp only
  rw [u32_fit _ (by simp at e2; omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [size_pushBytes, size_pushU32, size_pushU8] at e2 ⊢
  simp at e2
  unfold wTpl; omega

theorem uidStep_fit (b : ByteArray) (u : EntityUID) (h : wUid u < 4294967296) :
    ∃ y, uidStep b u = .ok y ∧ y.size ≤ b.size + wUid u := by
  unfold wUid at h
  unfold uidStep
  obtain ⟨y1, hy1, e1⟩ := str_fit b (s := encName u.ty) (by omega)
  rw [hy1]
  simp only [Except.bind]
  obtain ⟨y2, hy2, e2⟩ := str_fit y1 (s := u.eid) (by omega)
  exact ⟨y2, hy2, by unfold wUid; omega⟩

theorem linkStep_fit (b : ByteArray) (l : PLink) (h : wLink l < 4294967296) :
    ∃ y, linkStep b l = .ok y ∧ y.size ≤ b.size + wLink l := by
  unfold wLink at h
  unfold linkStep
  obtain ⟨y1, hy1, e1⟩ := str_fit b (s := l.id) (by omega)
  rw [hy1]
  simp only [Except.bind]
  rw [u32_fit _ (by omega)]
  simp only
  obtain ⟨y2, hy2, e2⟩ := foldE_fit uidStep wUid uidStep_fit l.uids _ (by omega)
  refine ⟨y2, hy2, ?_⟩
  simp only [size_pushU32] at e2
  unfold wLink; omega

theorem encodeLinks_fit (cps : PCompiledPolicySet) (hd : cps.linksDigest.size = Wire.hashSize)
    (hfb : cps.kind = .decision → cps.forbids.isSome) (hsh : SetShape cps)
    (h : wLinks cps < 4294967296) :
    ∃ y, Wire.encodeLinks cps = .ok y ∧ y.size ≤ wLinks cps := by
  unfold wLinks at h
  rw [encodeLinks_eq cps hd]
  rw [u32_fit _ (by omega)]
  simp only [Except.bind]
  obtain ⟨y2, hy2, e2⟩ := foldE_fit_mem tplStep wTpl cps.templates
    (fun t ht b hw => tplStep_fit b t (hsh.2.1 t ht) hw) _ (by omega)
  rw [hy2]
  simp only
  rw [u32_fit _ (by omega)]
  simp only
  obtain ⟨y4, hy4, e4⟩ := foldE_fit linkStep wLink linkStep_fit cps.links _ (by omega)
  rw [hy4]
  simp only
  simp only [size_pushU32, size_pushBytes] at e2 e4
  have he : ByteArray.empty.size = 0 := rfl
  unfold linksTail
  cases hk : cps.kind with
  | full => exact ⟨y4, rfl, by unfold wLinks; omega⟩
  | decision =>
    have hf := hfb hk
    cases hF : cps.forbids with
    | none => rw [hF] at hf; simp at hf
    | some f =>
      simp only
      have hfw : (cps.forbids.map wProg).getD 0 = wProg f := by rw [hF]; rfl
      obtain ⟨y5, hy5, e5⟩ := encodeProg_fit y4 f (hsh.2.2 f hF) (by omega)
      exact ⟨y5, hy5, by unfold wLinks; omega⟩

/-- **Success of the Lean `encodePolicySet`.** For every metadata `md` and compiled policy set
    `cps`: if `md` has a hash and a schema id of `hashSize` bytes and no section with the
    critical bit, `cps` with templates has a links digest of `hashSize` bytes and, on the
    decision kind, a forbids program, every program of `cps` has the shape the writer accepts,
    and `wSet md cps ≤ policySetMax`, then `encodePolicySet md cps` returns bytes of at most
    `wSet md cps` bytes. -/
theorem encodePolicySet_fit (md : Wire.Metadata) (cps : PCompiledPolicySet)
    (hcrit : ∀ s ∈ md.sections, s.1 < Wire.sectionCritical)
    (hh : md.hash.size = Wire.hashSize) (hs : md.schemaId.size = Wire.hashSize)
    (hd : cps.templates ≠ [] → cps.linksDigest.size = Wire.hashSize)
    (hfb : cps.templates ≠ [] → cps.kind = .decision → cps.forbids.isSome)
    (hsh : SetShape cps) (hmax : wSet md cps ≤ policySetMax) :
    ∃ b, Wire.encodePolicySet md cps = .ok b ∧ b.size ≤ wSet md cps := by
  have h : wSet md cps < 4294967296 := by unfold policySetMax at hmax; omega
  have hck : ∀ y : ByteArray, y.size ≤ wSet md cps →
      (Except.ok y : Except String ByteArray).bind Wire.checkPolicySetSize = .ok y := by
    intro y hy
    have : y.size ≤ policySetMax := by omega
    simp [Except.bind, Wire.checkPolicySetSize, this]
  have hnc : md.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = false := by
    rw [List.any_eq_false]
    intro x hx
    have := hcrit x hx
    simp only [decide_eq_true_eq]
    intro hle
    exact absurd (UInt32.lt_of_lt_of_le this hle) (UInt32.lt_irrefl _)
  rw [encodePolicySet_eq md cps hnc]
  have hw := h
  unfold wSet at h
  cases hT : cps.templates.isEmpty
  · have hne : cps.templates ≠ [] := by intro e; rw [e] at hT; simp at hT
    simp only [hne, ↓reduceIte] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨lb, hlb, elb⟩ := encodeLinks_fit cps (hd hne) (hfb hne) hsh (by omega)
    rw [hlb]
    simp only [Except.bind]
    have hm : wBody { md with sections := md.sections ++ [(Wire.sectionLinks, lb)] } cps ≤
        wBody md cps + 9 + wLinks cps := by
      simp only [wBody, wMeta, List.length_append, List.length_singleton, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wSec]
      omega
    obtain ⟨y, hy, e⟩ := setBody_fit { md with sections := md.sections ++ [(Wire.sectionLinks, lb)] } cps
      hh hs hsh.1 (by omega)
    have ey : y.size ≤ wSet md cps := by unfold wSet; simp only [hne, ↓reduceIte]; omega
    exact ⟨y, by rw [hy]; exact hck y ey, ey⟩
  · simp only [↓reduceIte]
    have he : cps.templates = [] := List.isEmpty_iff.mp hT
    simp only [he, ↓reduceIte, Nat.add_zero] at h
    obtain ⟨y, hy, e⟩ := setBody_fit md cps hh hs hsh.1 (by omega)
    have ey : y.size ≤ wSet md cps := by unfold wSet; simp only [he, ↓reduceIte]; omega
    exact ⟨y, by rw [hy]; exact hck y ey, ey⟩

end CedarcProofs
