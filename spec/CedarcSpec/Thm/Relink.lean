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
  CedarcSpec.Thm.Relink — top-level theorems: `cedarc relink` writes the bytes
  that a compile of the relinked input writes.

  `compileRelink H art cesc A R` (`Exec/Relink.lean`) takes a compiled policy set `art`
  that `cedarc` wrote (`compilePolicySetEncodedH`) for an input `I` with templates, and
  the compiled schema `cesc` of its schema (`cedarc --schema`). It removes the
  links whose ids are in `R` and adds the links `A` after the others, without
  compiling the policies again. `I.relinked A R` is the input with those links.

  * `compileRelink_eq`: when the removed ids are links of `I` and the added ids
    are fresh (`FreshIds`), the relink succeeds with the bytes `out` iff the
    compile of `I.relinked A R` does, for every hash `H` of the links digest.
  * `relinked_ok_iff`: that compile's set compiles iff every added link has a
    template of `I`, binds its slots and is valid (`linkValid`).
  * `compileRelink_unknown`, `compileRelink_collision`, `compileRelink_schemaId`,
    `compileRelink_noLinkTypes`: the relink fails if a removed id is not a link of
    `I`, if an added id is not fresh, if the compiled schema is for another
    schema, or if the compiled policy set has no link types section.
  * `compileRelink_compiles`: the output of a relink is the output of
    `compilePolicySetEncodedT` on the relinked input, so the theorems about
    `compilePolicySetEncodedT` apply to it.

  Lemmas: `Thm/Relink/`.
-/
import CedarcSpec.Thm.Relink.Compile

open Cedarx

namespace Cedarc
open Cedar.Spec Cedar.Validation

/-- The ids `R` to remove are ids of links of `I`. -/
abbrev RemovesLinks (I : TInput) (R : List PolicyID) : Prop :=
  ∀ r ∈ R, ∃ l ∈ I.links, l.id = r

/-- The link `a` is acceptable for the input `I`: it names a template `x` of `I`
    (the first of its template id), it binds the slots of `x`, and it is valid
    (`linkValid`). -/
abbrev LinkAcceptable (I : TInput) (schema : Schema) (a : TemplateLinkedPolicy) : Prop :=
  ∃ x ∈ I.templates.find? (·.1 == a.templateId),
    (∃ p, x.2.link? a.id a.slotEnv = .ok p) ∧ linkValid x.2 a.slotEnv schema = true

end Cedarc

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedarx.Packed

/-- Relinking gives the bytes of a fresh compile. Let `art` be what `cedarc`
    writes for the input `I` with templates and the metadata `md` with no
    section (`hc`), and `cesc` the compiled schema of the same schema with the
    schema id of the compiled policy set (`hcs`, `hk`). If every removed id is the id of a link
    of `I` (`hR`) and the added links have fresh ids (`hA`), then the relink
    returns `out` iff `compilePolicySetEncodedH` returns `out` on the relinked input, the
    same `md` and the same hash `H` of the links digest. -/
theorem compileRelink_eq {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {cs : Schema.CompiledSchema}
    {A : TemplateLinkedPolicies} {R : List PolicyID}
    (hmd : md.sections = []) (hc : compilePolicySetEncodedH I schema kind md H = .ok art)
    (ht : I.templates ≠ [])
    (hcs : Schema.compileSchema schema = .ok cs) (hk : Schema.encodeSchema md.schemaId cs = .ok cesc)
    (hR : RemovesLinks I R) (hA : FreshIds I R A) :
    ∀ out, compileRelink H art cesc A R = .ok out ↔
      compilePolicySetEncodedH (I.relinked A R) schema kind md H = .ok out :=
  Proof.relink_eq hmd hc ht hcs hk hR hA

/-- When `I` compiles, the set of the relinked input compiles iff every added
    link is acceptable (`LinkAcceptable`: it has a template `x` of `I`, binds the
    slots of `x`, and is valid, `linkValid`, which is `validatePolicy` on the
    linked policy, `linkValid_iff`). These are the conditions on the links
    only: the static policies and the templates are those of `I`. -/
theorem relinked_ok_iff {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art : ByteArray} {A : TemplateLinkedPolicies} {R : List PolicyID}
    (hc : compilePolicySetEncodedH I schema kind md H = .ok art) :
    (∃ cps, compileSetT (I.relinked A R) schema kind = .ok cps) ↔
      ∀ a ∈ A, LinkAcceptable I schema a := by
  have hc := Proof.compilePolicySetEncodedH_body hc
  obtain ⟨cps, hcps, -⟩ := Proof.bind_ok hc
  rw [Proof.relinked_ok hcps]
  simp only [LinkAcceptable, Option.mem_def]

/-- A relink fails if an id to remove is not the id of a link of the input. -/
theorem compileRelink_unknown {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {A : TemplateLinkedPolicies}
    {R : List PolicyID}
    (hc : compilePolicySetEncodedH I schema kind md H = .ok art) (hR : ¬ RemovesLinks I R) :
    ∀ out, compileRelink H art cesc A R ≠ .ok out :=
  fun _ h => hR (Proof.relink_ok_facts hc h).1

/-- A relink fails if the added ids are not fresh: two are equal, or one is the
    id of a static policy, a template or a kept link of the input. -/
theorem compileRelink_collision {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {A : TemplateLinkedPolicies}
    {R : List PolicyID}
    (hc : compilePolicySetEncodedH I schema kind md H = .ok art) (hA : ¬ FreshIds I R A) :
    ∀ out, compileRelink H art cesc A R ≠ .ok out :=
  fun _ h => hA (Proof.relink_ok_facts hc h).2.1

/-- A relink fails on a compiled policy set without the link types section (section 2):
    any compiled policy set `Wire.encodePolicySet` writes with metadata that has no section
    of that id. -/
theorem compileRelink_noLinkTypes {md : Wire.Metadata} {cps : PCompiledPolicySet} {art : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok art)
    (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes) :
    ∀ H cesc A R out, compileRelink H art cesc A R ≠ .ok out :=
  Proof.relink_noLinkTypes h hno

/-- A relink fails if the compiled schema holds another schema id than the
    compiled policy set. -/
theorem compileRelink_schemaId {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc : ByteArray} {A : TemplateLinkedPolicies}
    {R : List PolicyID} {id : ByteArray} {cs' : Schema.CompiledSchema}
    (hc : compilePolicySetEncodedH I schema kind md H = .ok art)
    (hd : Schema.decodeSchema cesc = .ok (id, cs')) (hid : id ≠ md.schemaId) :
    ∀ out, compileRelink H art cesc A R ≠ .ok out := by
  intro out h
  obtain ⟨cs, hcs⟩ := (Proof.relink_ok_facts hc h).2.2
  rw [hd] at hcs
  cases hcs
  exact hid rfl

/-- The output of a relink, under the hypotheses of `compileRelink_eq`, is what
    `compilePolicySetEncodedT` writes for the relinked input with the link types section
    `lt` as the metadata's sections and some links digest `ld`. So the theorems
    about `compilePolicySetEncodedT` apply to it: `authorization_correct_t` and
    `decision_correct_t` (`Thm/Authorization.lean`), the checked variants
    (`Thm/CheckedAuthorization.lean`), `compileSetT_main`, and in `cedarx/verif`
    `end_to_end_t`, `end_to_end_decision_t` and their checked and protobuf
    variants. -/
theorem compileRelink_compiles {I : TInput} {schema : Schema} {kind : Kind} {md : Wire.Metadata}
    {H : ByteArray → ByteArray} {art cesc out : ByteArray} {cs : Schema.CompiledSchema}
    {A : TemplateLinkedPolicies} {R : List PolicyID}
    (hmd : md.sections = []) (hc : compilePolicySetEncodedH I schema kind md H = .ok art)
    (ht : I.templates ≠ [])
    (hcs : Schema.compileSchema schema = .ok cs) (hk : Schema.encodeSchema md.schemaId cs = .ok cesc)
    (hR : RemovesLinks I R) (hA : FreshIds I R A)
    (h : compileRelink H art cesc A R = .ok out) :
    ∃ lt ld, linkTypesSection (I.relinked A R) schema = .ok lt ∧
      compilePolicySetEncodedT (I.relinked A R) schema kind { md with sections := lt } ld = .ok out := by
  obtain ⟨lt, ld, hlt, h'⟩ :=
    Proof.compilePolicySetEncodedH_T ((Proof.relink_eq hmd hc ht hcs hk hR hA out).1 h)
  rw [hmd, Proof.withLinkTypes_nil_left] at h'
  exact ⟨lt, ld, hlt, h'⟩

end Cedarc.Thm
