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
import CedarcProofs.Complete.Encoder.LeanSet
import CedarcProofs.Complete.Encoder.ShapeCode
import CedarcProofs.Total.RelinkFinal
import CedarcSpec.Thm.Template.Compile

/-!
# Success of the Lean writers on a compiled policy set

Facts about the result of `compileSetT` (its kind, its forbids program, the template index of
each link, and the shape of its programs, `compileSetT_setShape`), and the success of the Lean
`linksDigestInput` (`linksDigestInput_ok`) and `encodePolicySet` (`encodePolicySet_ok`) on it.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (PolicyID Effect EntityUID Policies)
open Cedar.Validation (Schema)
open Cedarx Cedarx.Packed
open Cedarc
open Cedarc.Compiler (except_bind_ok_iff)
namespace CedarcProofs

theorem mapM_ok_out {α β : Type} {F : α → Except String β} :
    ∀ {l : List α} {ys : List β}, l.mapM F = .ok ys → ∀ y ∈ ys, ∃ x ∈ l, F x = .ok y
  | [], ys, h, y, hy => by
    have h' : (Except.ok [] : Except String (List β)) = .ok ys := h
    cases h'; simp at hy
  | a :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨bs, hbs, h⟩ := except_bind_ok_iff.1 h
    have h' : (Except.ok (b :: bs) : Except String (List β)) = .ok ys := h
    cases h'
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_ok_out hbs y hy
      exact ⟨x, by simp [hx], hfx⟩

theorem compileTyped_shape {ps : Policies} {ms} {s : Schema} {kind : Kind} {mode} {cps}
    (h : compileTyped ps ms s kind mode = .ok cps) :
    cps.kind = kind ∧ cps.templates = [] ∧ cps.links = [] := by
  unfold compileTyped at h
  dsimp only at h
  split at h <;>
  · obtain ⟨prog, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl⟩

theorem linkRow_tpl {ts : List (Cedar.Spec.TemplateID × Cedar.Spec.Template)}
    {l : Cedar.Spec.TemplateLinkedPolicy} {r : PLink} (h : linkRow ts l = .ok r) : r.tpl < ts.length := by
  unfold linkRow at h
  split at h
  · rename_i i hi
    split at h
    · rename_i p t ht
      split at h
      split at h
      obtain ⟨uids, -, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact (List.getElem?_eq_some_iff.mp ht).1
    · simp at h
  · simp at h

/-- The kind, the forbids program and the template indices of a set that `compileSetT`
    returns. -/
theorem compileSetT_shape {inp : TInput} {s : Schema} {kind : Kind} {mode} {cps}
    (h : compileSetT inp s kind mode = .ok cps) :
    cps.kind = kind ∧ (cps.templates ≠ [] → kind = .decision → cps.forbids.isSome) ∧
      ∀ l ∈ cps.links, l.tpl < cps.templates.length := by
  unfold compileSetT at h
  obtain ⟨ms, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨hk0, ht0, hl0⟩ := compileTyped_shape hc0
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  split at h
  · have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    exact ⟨hk0, fun hne => absurd ht0 hne, by rw [hl0]; simp⟩
  · obtain ⟨templates, htm, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, hlk, h⟩ := except_bind_ok_iff.1 h
    have htl := mapM_length_ok htm
    have hin : ∀ l ∈ links, l.tpl < templates.length := by
      intro l hl
      obtain ⟨x, -, hx⟩ := mapM_ok_out hlk l hl
      have := linkRow_tpl hx
      omega
    split at h
    · obtain ⟨f, hf, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hk0, (fun _ hd => by cases hd), hin⟩
    · obtain ⟨f, hf, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨hk0, fun _ _ => ?_, hin⟩
      obtain ⟨g, -, rfl⟩ := Cedarc.Compiler.except_map_ok_iff.1 hf
      rfl

/-- The wire measure of a row of the links digest input. -/
def wRow (r : String × String × List EntityUID) : Nat :=
  wStr r.1 + wStr r.2.1 + 4 + r.2.2.length + (r.2.2.map wUid).sum

/-- The row of a link in the links digest input, with `""` for a template index out of range. -/
def rowOf (cps : PCompiledPolicySet) (l : PLink) : String × String × List EntityUID :=
  (l.id, ((cps.templates[l.tpl]?).map (·.id)).getD "", l.uids)

/-- The wire measure of the links digest input: the sum of the measures of its rows. -/
def wDigest (cps : PCompiledPolicySet) : Nat := (cps.links.map fun l => wRow (rowOf cps l)).sum

theorem rowStep_fit (b : ByteArray) (r : String × String × List EntityUID) (h : wRow r < 4294967296) :
    ∃ y, rowStep b r = .ok y ∧ y.size ≤ b.size + wRow r := by
  unfold wRow at h
  unfold rowStep
  obtain ⟨y1, hy1, e1⟩ := str_fit b (s := r.1) (by omega)
  rw [hy1]; simp only [Except.bind]
  obtain ⟨y2, hy2, e2⟩ := str_fit y1 (s := r.2.1) (by omega)
  rw [hy2]; simp only
  rw [u32_fit _ (by omega)]; simp only
  obtain ⟨y3, hy3, e3⟩ := foldE_fit uidStep wUid uidStep_fit r.2.2 _ (by omega)
  refine ⟨y3, hy3, ?_⟩
  simp only [size_pushU32] at e3
  unfold wRow; omega

theorem mapM_digestRowOf {cps : PCompiledPolicySet} :
    ∀ (ls : List PLink), (∀ l ∈ ls, l.tpl < cps.templates.length) →
      ls.mapM (digestRowOf cps) = .ok (ls.map (rowOf cps))
  | [], _ => rfl
  | l :: ls, h => by
    have hl := h l (by simp)
    have e : digestRowOf cps l = .ok (rowOf cps l) := by
      simp only [digestRowOf, rowOf, List.getElem?_eq_getElem hl]; rfl
    rw [List.mapM_cons, e, mapM_digestRowOf ls (fun x hx => h x (by simp [hx]))]
    rfl

/-- **Success of the Lean `linksDigestInput`.** For every compiled policy set `cps` whose links
    name templates of `cps`, with `wDigest cps < 2^32`, `linksDigestInput cps` returns bytes of
    at most `wDigest cps` bytes. -/
theorem linksDigestInput_fit (cps : PCompiledPolicySet)
    (hin : ∀ l ∈ cps.links, l.tpl < cps.templates.length) (h : wDigest cps < 4294967296) :
    ∃ y, Wire.linksDigestInput cps = .ok y ∧ y.size ≤ wDigest cps := by
  have e : Wire.linksDigestInput cps =
      (cps.links.mapM (digestRowOf cps)).bind Wire.linksDigestInputRows := rfl
  rw [e, mapM_digestRowOf _ hin]
  simp only [Except.bind]
  rw [linksDigestInputRows_eq]
  have hs : ((cps.links.map (rowOf cps)).map wRow).sum = wDigest cps := by
    unfold wDigest; rw [List.map_map]; rfl
  obtain ⟨y, hy, ey⟩ := foldE_fit rowStep wRow rowStep_fit (cps.links.map (rowOf cps)) ByteArray.empty
    (by rw [hs]; exact h)
  refine ⟨y, hy, ?_⟩
  rw [hs] at ey
  have : ByteArray.empty.size = 0 := rfl
  omega

/-- **Success of `linksDigestInput` on a compiled set**: for every set `cps` that `compileSetT`
    returns with `wDigest cps < 2^32`, `linksDigestInput cps` returns. -/
theorem linksDigestInput_ok {inp : TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (hc : compileSetT inp s kind mode = .ok cps)
    (hfit : wDigest cps ≤ 2^32 - 1) :
    ∃ y, Wire.linksDigestInput cps = .ok y := by
  obtain ⟨y, hy, -⟩ := linksDigestInput_fit cps (compileSetT_shape hc).2.2 (by omega)
  exact ⟨y, hy⟩

/-- The program of a set that `compileTyped` returns has the shape the Lean writer accepts. -/
theorem compileTyped_progShape {ps : Policies} {ms} {s : Schema} {kind : Kind} {mode} {cps}
    (h : compileTyped ps ms s kind mode = .ok cps) : ProgShape cps.prog := by
  unfold compileTyped at h
  dsimp only at h
  split at h
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    exact compileProg_shape (fullCode_noCtx _ _ _ _) hp
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    exact compileProg_shape (decisionCode_noCtx _ _ _) hp

/-- The block of a template that `compileTemplate` returns has the shape the Lean writer
    accepts. -/
theorem compileTemplate_progShape {id : String} {t : Cedar.Spec.Template} {s : Schema} {kind : Kind}
    {mode} {pt : PTemplate} (h : compileTemplate id t s kind mode = .ok pt) : ProgShape pt.prog := by
  unfold compileTemplate at h
  dsimp only at h
  split at h
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    unfold templateBlock at hp
    obtain ⟨m, -, hp⟩ := except_bind_ok_iff.1 hp
    exact compileProg_shape (fullCodeOf_noCtx _ _ _) hp
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    unfold templateDecisionBlock at hp
    obtain ⟨m, -, hp⟩ := except_bind_ok_iff.1 hp
    exact compileProg_shape (decisionCodeOf_noCtx _ _) hp

/-- **Shape of a compiled set.** For every set `cps` that `compileSetT` returns, every program
    of `cps` (its program, the block of each template and the forbids program) has the shape
    the Lean writer accepts: no `errhlt` of a CST error and no `jmpact` on the context. -/
theorem compileSetT_setShape {inp : TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok cps) : SetShape cps := by
  unfold compileSetT at h
  obtain ⟨ms, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  have hp0 := compileTyped_progShape hc0
  obtain ⟨-, ht0, -⟩ := compileTyped_shape hc0
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  split at h
  · have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    refine ⟨hp0, by simp [ht0], fun f hf => ?_⟩
    unfold compileTyped at hc0
    dsimp only at hc0
    split at hc0 <;>
    · obtain ⟨prog, -, hc0⟩ := except_bind_ok_iff.1 hc0
      simp only [Except.ok.injEq] at hc0; subst hc0
      cases hf
  · obtain ⟨templates, htm, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, -, h⟩ := except_bind_ok_iff.1 h
    have htp : ∀ t ∈ templates, ProgShape t.prog := fun t ht => by
      obtain ⟨x, -, hx⟩ := mapM_ok_out htm t ht
      exact compileTemplate_progShape hx
    split at h
    · obtain ⟨f, hf, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hp0, htp, fun f' hf' => by cases hf; cases hf'⟩
    · obtain ⟨f, hf, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨hp0, htp, fun f' hf' => ?_⟩
      obtain ⟨g, hg, rfl⟩ := Cedarc.Compiler.except_map_ok_iff.1 hf
      cases hf'
      exact compileProg_shape (decisionCodeOf_noCtx _ _) hg

/-- Thirty-two zero bytes: a links digest of `hashSize` bytes. -/
def digest0 : ByteArray := ByteArray.mk (Array.replicate 32 0)

/-- Returns the wire measure of the policy set that `cedarc` writes: the set `cps` with a links
    digest of `hashSize` bytes and the metadata `md` with the sections `lt` inserted into its
    sections (`withLinkTypes`). -/
def wireMeasL (md : Wire.Metadata) (cps : PCompiledPolicySet) (lt : List (UInt32 × ByteArray)) : Nat :=
  wSet { md with sections := withLinkTypes md.sections lt } { cps with linksDigest := digest0 }

/-- The sections that `linkTypesSection` returns have no critical bit. -/
theorem linkTypesSection_noncrit {inp : TInput} {s : Schema} {lt : List (UInt32 × ByteArray)}
    (h : linkTypesSection inp s = .ok lt) : ∀ x ∈ lt, x.1 < Wire.sectionCritical := by
  unfold linkTypesSection at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp
  · obtain ⟨bytes, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    show Wire.sectionLinkTypes < Wire.sectionCritical
    decide

/-- **Success of `encodePolicySet` on a compiled set.** For every set `cps` that `compileSetT`
    returns, every list of sections `lt` that `linkTypesSection` returns, every metadata `md`
    with a hash and a schema id of `hashSize` bytes and no critical section, and every links
    digest `ld` of `hashSize` bytes when `cps` has templates: if
    `wireMeasL md cps lt ≤ policySetMax`, then `encodePolicySet` returns on the metadata with `lt`
    inserted into its sections (`withLinkTypes`) and the set with the digest `ld`. -/
theorem encodePolicySet_ok {inp : TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (hc : compileSetT inp s kind mode = .ok cps)
    {md : Wire.Metadata} {lt : List (UInt32 × ByteArray)} (hlt : linkTypesSection inp s = .ok lt)
    (hcrit : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical)
    (hh : md.hash.size = Wire.hashSize) (hs : md.schemaId.size = Wire.hashSize)
    (ld : ByteArray) (hld : cps.templates ≠ [] → ld.size = Wire.hashSize)
    (hfit : wireMeasL md cps lt ≤ policySetMax) :
    ∃ b, Wire.encodePolicySet { md with sections := withLinkTypes md.sections lt }
      { cps with linksDigest := ld } = .ok b := by
  obtain ⟨hk, hfb, -⟩ := compileSetT_shape hc
  have hsh := compileSetT_setShape hc
  have hcrit' : ∀ x ∈ withLinkTypes md.sections lt, x.1 < Wire.sectionCritical := by
    intro x hx
    rcases List.mem_append.1 (Cedarc.Proof.withLinkTypes_mem.1 hx) with hx | hx
    · exact hcrit x hx
    · exact linkTypesSection_noncrit hlt x hx
  have he : wSet { md with sections := withLinkTypes md.sections lt }
      { cps with linksDigest := ld } = wireMeasL md cps lt := by
    unfold wireMeasL wSet wLinks
    by_cases ht : cps.templates = []
    · simp [ht]; rfl
    · simp only [ht, ↓reduceIte]
      rw [hld ht]; rfl
  obtain ⟨b, hb, -⟩ := encodePolicySet_fit { md with sections := withLinkTypes md.sections lt }
    { cps with linksDigest := ld } hcrit' hh hs (fun ht => hld ht)
    (fun ht hk' => hfb ht (by rw [← hk]; exact hk')) ⟨hsh.1, hsh.2.1, hsh.2.2⟩ (by rw [he]; omega)
  exact ⟨b, hb⟩

end CedarcProofs
