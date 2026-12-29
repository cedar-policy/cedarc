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
  CedarcSpec.Thm.Template.Compile — what `compileSetT` does: it compiles the
  static policies with `compilePolicySet`, checks the templates
  (`hasValidLink`) and the links (`TInput.linked`, `linkValid`), and, with
  templates, adds one compiled template per template, one row per link and the
  links to the header (`compileSetT_inv`). Without templates and links it is
  `compilePolicySet` (`compileSetT_static`).

  Not a `module`: it uses the lemmas of `Thm/Template/Link.lean`.
-/
import CedarcSpec.Thm.Template.Blocks

open Cedarx

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation Cedar.Data
open Cedarx.Packed Cedarc.IR Cedarc.Pass Cedarc.FullPath

/-! ### Lists -/

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {j : Nat} {x : α}, xs[j]? = some x →
      ∃ y, ys[j]? = some y ∧ R x y
  | [], [], .nil, _, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, j, x, h => by
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨b, rfl, hab⟩
    | succ j => simpa using forall₂_getElem? hr (by simpa using h)

theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {j : Nat} {y : β}, ys[j]? = some y →
      ∃ x, xs[j]? = some x ∧ R x y
  | [], [], .nil, _, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, j, y, h => by
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨a, rfl, hab⟩
    | succ j => simpa using forall₂_getElem?_right hr (by simpa using h)

/-- Two lists related to a third one map alike, if the maps agree on related
    elements. -/
theorem forall₂_map_eq {α β γ δ : Type} {R : α → β → Prop} {S : α → γ → Prop}
    {f : β → δ} {g : γ → δ} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, List.Forall₂ R xs ys → List.Forall₂ S xs zs →
      (∀ x y z, x ∈ xs → R x y → S x z → f y = g z) → ys.map f = zs.map g
  | [], [], [], .nil, .nil, _ => rfl
  | x :: xs, y :: ys, z :: zs, .cons hr hrs, .cons hs hss, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h x y z (by simp) hr hs,
      forall₂_map_eq hrs hss (fun x' y' z' hx => h x' y' z' (List.mem_cons_of_mem _ hx))⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, R x y
  | [], [], .nil, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨x, hx, hxy⟩ := forall₂_mem_right hr h
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x : α}, x ∈ xs → ∃ y ∈ ys, R x y
  | [], [], .nil, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hr h
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- `find?` returns the element at the index `findIdx?` returns. -/
theorem find?_of_findIdx? {α : Type} {xs : List α} {p : α → Bool} {i : Nat}
    (h : xs.findIdx? p = some i) : xs[i]? = xs.find? p := by
  obtain ⟨hi, hp, hj⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem hi]
  symm
  refine List.find?_eq_some_iff_getElem.2 ⟨hp, i, hi, rfl, fun j hji => ?_⟩
  simpa using hj j hji

/-! ### The parts of `compileSetT` -/

/-- A link links to the first template of its template id. -/
theorem linkWith_inv {ts : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {p : Policy}
    (h : linkWith ts l = .ok p) :
    ∃ x, ts.find? (·.1 == l.templateId) = some x ∧ x.2.link? l.id l.slotEnv = .ok p := by
  unfold linkWith at h
  split at h
  · rename_i id t hf; exact ⟨(id, t), hf, h⟩
  · cases h

/-- A compiled template: its effect, its slot tests and its block. -/
theorem compileTemplate_inv {id : String} {t : Template} {schema : Schema} {kind : Kind}
    {mode : FullPath.Mode} {ct : PTemplate} (h : compileTemplate id t schema kind mode = .ok ct) :
    ct.effect = t.effect ∧ ∃ ps rs, t.principalScope = .principalScope ps ∧
      t.resourceScope = .resourceScope rs ∧ ct.ptest = slotTestOf ps ∧ ct.rtest = slotTestOf rs ∧
      (match kind with
       | .full => templateBlock id t schema mode
       | .decision => templateDecisionBlock id t schema) = .ok ct.prog := by
  unfold compileTemplate at h
  simp only [bind, Except.bind] at h
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  cases kind with
  | full =>
    simp only at h ⊢
    cases hb : templateBlock id ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ schema mode with
    | error => rw [hb] at h; cases h
    | ok prog =>
      rw [hb] at h; simp only [Except.ok.injEq] at h; subst h
      exact ⟨rfl, ps, rs, rfl, rfl, rfl, rfl, rfl⟩
  | decision =>
    simp only at h ⊢
    cases hb : templateDecisionBlock id ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ schema with
    | error => rw [hb] at h; cases h
    | ok prog =>
      rw [hb] at h; simp only [Except.ok.injEq] at h; subst h
      exact ⟨rfl, ps, rs, rfl, rfl, rfl, rfl, rfl⟩

/-- A row: the link's id, the index of the first template of its template id,
    and the uids of the template's slots. -/
theorem linkRow_inv {ts : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {row : PLink}
    (h : linkRow ts l = .ok row) :
    row.id = l.id ∧ ∃ x, ts.find? (·.1 == l.templateId) = some x ∧ ts[row.tpl]? = some x ∧
      ∃ ps rs, x.2.principalScope = .principalScope ps ∧ x.2.resourceScope = .resourceScope rs ∧
        row.uids = ((scopeSlot ps).bind l.slotEnv.find?).toList ++
          ((scopeSlot rs).bind l.slotEnv.find?).toList ∧
        (∀ s, scopeSlot ps = some s → (l.slotEnv.find? s).isSome) ∧
        (∀ s, scopeSlot rs = some s → (l.slotEnv.find? s).isSome) := by
  unfold linkRow at h
  simp only [bind, Except.bind] at h
  cases hi : ts.findIdx? (·.1 == l.templateId) with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    simp only at h
    cases hx : ts[i]? with
    | none => rw [hx] at h; cases h
    | some x =>
      obtain ⟨id, ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩⟩ := x
      rw [hx] at h
      simp only at h
      split at h
      · cases h
      · rename_i uids huids
        simp only [Except.ok.injEq] at h
        subst h
        have hf := find?_of_findIdx? hi
        rw [hx] at hf
        obtain ⟨hu, hbp, hbr⟩ := slot_uids (σ := l.slotEnv) (fun s => by
          constructor
          · intro u hu; simp [hu]
          · intro hn; simp [hn]) huids
        exact ⟨rfl, _, hf.symm, hx, ps, rs, rfl, rfl, hu, hbp, hbr⟩


/-! ### `compileSetT` -/

theorem find?_infos (ts : List (TemplateID × Template)) (schema : Schema) (k : TemplateID) :
    (ts.map fun (x : TemplateID × Template) => match x with
      | (id, t) => (id, t, templateInfo t schema)).find? (·.1 == k) =
      (ts.find? (·.1 == k)).map fun x => (x.1, x.2, templateInfo x.2 schema) := by
  rw [List.find?_map]
  rfl

/-- `compileSetT` compiles the static policies with `compilePolicySet`, accepts
    only templates with a valid link and links that link and are valid, and,
    with templates, adds the compiled templates, the rows, the links to the
    header and, on the decision kind, the forbids program. -/
theorem compileSetT_inv {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    ∃ c, compilePolicySet inp.statics schema kind mode = .ok c ∧
      (∀ x ∈ inp.templates, hasValidLink x.2 schema = true) ∧
      (∃ lps, inp.linked = .ok lps) ∧
      (∀ l ∈ inp.links, ∃ x, inp.templates.find? (·.1 == l.templateId) = some x ∧
        linkValid x.2 l.slotEnv schema = true) ∧
      ((inp.templates = [] ∧ cps = c) ∨
       (inp.templates ≠ [] ∧ ∃ tps rows fb,
          List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind mode = .ok ct)
            inp.templates tps ∧
          List.Forall₂ (fun l row => linkRow inp.templates l = .ok row) inp.links rows ∧
          (match kind with
           | .full => fb = none
           | .decision => ∃ ms f, typePolicies inp.statics schema = .ok ms ∧
               forbidsProg inp.statics ms schema = .ok f ∧ fb = some f) ∧
          cps = { c with
            policies := c.policies ++ rows.map fun l => (l.id, (tps[l.tpl]?.map (·.effect)).getD .permit),
            templates := tps, links := rows, forbids := fb })) := by
  unfold compileSetT at h
  simp only [bind, Except.bind] at h
  cases hty : typePolicies inp.statics schema with
  | error e => rw [hty] at h; cases h
  | ok ms =>
   rw [hty] at h
   simp only at h
   cases hc' : compileTyped inp.statics ms schema kind mode with
   | error e => rw [hc'] at h; cases h
   | ok c =>
    have hc : compilePolicySet inp.statics schema kind mode = .ok c := by
      unfold compilePolicySet; simp only [hty, hc', bind, Except.bind]
    rw [hc'] at h
    simp only at h
    split at h
    · cases h
    · rename_i u hfor
      split at h
      · cases h
      · rename_i lps hlps
        split at h
        · cases h
        · rename_i u' hlfor
          refine ⟨c, hc, fun x hx => ?_, ⟨lps, hlps⟩, fun l hl => ?_, ?_⟩
          · have := Merged.forM_ok_mem hfor _ (List.mem_map.2 ⟨x, hx, rfl⟩)
            obtain ⟨id, t⟩ := x
            simp only at this
            unfold hasValidLink
            split at this
            · cases this
            · split at this
              · cases this
              · split at this
                · assumption
                · cases this
          · have := Merged.forM_ok_mem hlfor _ hl
            simp only [find?_infos] at this
            cases hx : inp.templates.find? (·.1 == l.templateId) with
            | none => simp [hx] at this
            | some x =>
              simp only [hx, Option.map_some] at this
              refine ⟨x, rfl, ?_⟩
              unfold linkValid
              split at this
              · assumption
              · cases this
          · split at h
            · rename_i he
              left
              simp only [pure, Except.pure, Except.ok.injEq] at h
              exact ⟨List.isEmpty_iff.1 he, h.symm⟩
            · rename_i hne
              right
              refine ⟨fun h' => hne (List.isEmpty_iff.2 h'), ?_⟩
              split at h
              · cases h
              · rename_i tps htps
                split at h
                · cases h
                · rename_i rows hrows
                  have hF1 := List.mapM_ok_iff_forall₂.1 htps
                  have hF2 := List.mapM_ok_iff_forall₂.1 hrows
                  cases kind with
                  | full =>
                    simp only [pure, Except.pure, Except.ok.injEq] at h
                    exact ⟨tps, rows, none, hF1, hF2, rfl, h.symm⟩
                  | decision =>
                    simp only at h
                    cases hf : forbidsProg inp.statics ms schema with
                    | error e => rw [hf] at h; cases h
                    | ok f =>
                      rw [hf] at h
                      simp only [Functor.map, Except.map, Except.ok.injEq] at h
                      exact ⟨tps, rows, some f, hF1, hF2, ⟨ms, f, rfl, hf, rfl⟩, h.symm⟩

/-- `compileSetT` accepts only templates with a slot. -/
theorem compileSetT_hasSlot {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    ∀ x ∈ inp.templates, hasSlot x.2 = true := by
  unfold compileSetT at h
  simp only [bind, Except.bind] at h
  cases hty : typePolicies inp.statics schema with
  | error e => rw [hty] at h; cases h
  | ok ms =>
   rw [hty] at h
   simp only at h
   cases hc : compileTyped inp.statics ms schema kind mode with
   | error e => rw [hc] at h; cases h
   | ok c =>
    rw [hc] at h
    simp only at h
    split at h
    · cases h
    · rename_i u hfor
      intro x hx
      have := Merged.forM_ok_mem hfor _ (List.mem_map.2 ⟨x, hx, rfl⟩)
      obtain ⟨id, t⟩ := x
      simp only at this
      cases hs : hasSlot t
      · simp [hs] at this
      · rfl

/-- `compileSetT` accepts only templates that have fewer than two slots or whose schema has at
    most `slotCandidatesMax` slot candidates. -/
theorem compileSetT_slotCandidatesFit {inp : TInput} {schema : Schema} {kind : Kind}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    ∀ x ∈ inp.templates, slotCandidatesFit x.2 schema = true := by
  unfold compileSetT at h
  simp only [bind, Except.bind] at h
  cases hty : typePolicies inp.statics schema with
  | error e => rw [hty] at h; cases h
  | ok ms =>
   rw [hty] at h
   simp only at h
   cases hc : compileTyped inp.statics ms schema kind mode with
   | error e => rw [hc] at h; cases h
   | ok c =>
    rw [hc] at h
    simp only at h
    split at h
    · cases h
    · rename_i u hfor
      intro x hx
      have := Merged.forM_ok_mem hfor _ (List.mem_map.2 ⟨x, hx, rfl⟩)
      obtain ⟨id, t⟩ := x
      simp only at this
      cases hf : slotCandidatesFit t schema
      · cases hs : hasSlot t <;> simp [hs, hf] at this
      · rfl

/-- Without templates, no link links. -/
theorem linked_noTemplates {inp : TInput} {lps : Policies} (ht : inp.templates = [])
    (hl : inp.linked = .ok lps) : inp.links = [] ∧ lps = [] := by
  unfold TInput.linked at hl
  cases hls : inp.links with
  | nil => rw [hls] at hl; cases hl; exact ⟨rfl, rfl⟩
  | cons l ls =>
    rw [hls, List.mapM_cons] at hl
    simp [linkWith, ht, bind, Except.bind] at hl

/-- Without templates and links, `compileSetT` is `compilePolicySet`. -/
theorem compileSetT_static {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    (ht : inp.templates = []) (hl : inp.links = []) :
    compileSetT inp schema kind mode = compilePolicySet inp.statics schema kind mode := by
  unfold compileSetT compilePolicySet
  simp only [ht, hl, TInput.linked, bind, Except.bind]
  cases typePolicies inp.statics schema with
  | error e => rfl
  | ok ms =>
    simp only
    cases compileTyped inp.statics ms schema kind mode <;> rfl

/-- Without templates and links, `compilePolicySetEncodedT` is `compilePolicySetEncoded`. -/
theorem compilePolicySetEncodedT_static {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {ld : ByteArray} (ht : inp.templates = []) (hl : inp.links = []) :
    compilePolicySetEncodedT inp schema kind md ld = compilePolicySetEncoded inp.statics schema kind md := by
  unfold compilePolicySetEncodedT compilePolicySetEncoded
  rw [compileSetT_static ht hl]
  simp only [bind, Except.bind]
  cases hc : compilePolicySet inp.statics schema kind with
  | error e => rfl
  | ok c => simp [compilePolicySet_templates hc]

/-! ### The sections of the metadata -/

theorem withLinkTypes_nil_left (lt : List (UInt32 × ByteArray)) : withLinkTypes [] lt = lt := by
  simp [withLinkTypes]

theorem withLinkTypes_nil_right (ss : List (UInt32 × ByteArray)) : withLinkTypes ss [] = ss := by
  simp [withLinkTypes]

theorem withLinkTypes_perm (ss lt : List (UInt32 × ByteArray)) :
    (withLinkTypes ss lt).Perm (ss ++ lt) := by
  unfold withLinkTypes
  conv => rhs; rw [← List.takeWhile_append_dropWhile (p := (·.1 < Wire.sectionLinkTypes)) (l := ss)]
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem withLinkTypes_mem {ss lt : List (UInt32 × ByteArray)} {x : UInt32 × ByteArray} :
    x ∈ withLinkTypes ss lt ↔ x ∈ ss ++ lt :=
  (withLinkTypes_perm ss lt).mem_iff

theorem withLinkTypes_length (ss lt : List (UInt32 × ByteArray)) :
    (withLinkTypes ss lt).length = ss.length + lt.length := by
  rw [(withLinkTypes_perm ss lt).length_eq, List.length_append]

/-! ### The limits on the input -/

private theorem product_length {α β : Type} (a : List α) (b : List β) :
    (a.product b).length = a.length * b.length := by
  induction a with
  | nil => simp [List.product]
  | cons x xs ih => simp [List.product, List.flatMap_cons] at ih ⊢; rw [ih, Nat.succ_mul]; omega

/-- The number of request environments of the schema `s` (`Limits.environmentCount`) is the
    length of `s.environments`. -/
theorem environmentCount_eq (s : Schema) : Limits.environmentCount s = s.environments.length := by
  have : s.environments = (s.acts.toList.flatMap fun x =>
      (x.2.appliesToPrincipal.toList.product x.2.appliesToResource.toList).map (fun (p, r) =>
        ({ principal := p, action := x.1, resource := r, context := x.2.context } : RequestType))).map
      (fun rt => ({ ets := s.ets, acts := s.acts, reqty := rt } : TypeEnv)) := by
    unfold Schema.environments; rfl
  rw [this, List.length_map, List.length_flatMap]
  unfold Limits.environmentCount
  simp only [List.length_map, product_length]

/-- If `compilePolicySetEncodedH` returns bytes, the input is within the limits of
    `cedarc --policies` (`Limits.withinLimits`). -/
theorem compilePolicySetEncodedH_limits {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    Limits.withinLimits inp schema = true := by
  unfold compilePolicySetEncodedH at h
  unfold Limits.withinLimits
  by_cases h1 : Limits.inputSize inp schema > Limits.inputSizeMax
  · simp [h1, bind, Except.bind] at h
  · by_cases h2 : Limits.environmentCount schema > Limits.environmentsMax
    · simp [h1, h2, bind, Except.bind] at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- If `compilePolicySetEncodedH` returns bytes, the ids of the sections of `md` are strictly
    increasing from 1 and none is the id of the link types section. -/
theorem compilePolicySetEncodedH_sections {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    sectionsIncreasing md.sections = true ∧ ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes := by
  have hl := compilePolicySetEncodedH_limits h
  simp only [Limits.withinLimits, Bool.and_eq_true, decide_eq_true_eq] at hl
  have h1 : ¬ Limits.inputSize inp schema > Limits.inputSizeMax := by omega
  have h2 : ¬ Limits.environmentCount schema > Limits.environmentsMax := by omega
  unfold compilePolicySetEncodedH at h
  simp only [h1, h2, ↓reduceIte] at h
  cases hi : sectionsIncreasing md.sections
  · simp [hi, bind, Except.bind] at h
  · cases ha : md.sections.any (·.1 == Wire.sectionLinkTypes)
    · refine ⟨rfl, fun x hx he => ?_⟩
      have : md.sections.any (·.1 == Wire.sectionLinkTypes) = true :=
        List.any_eq_true.2 ⟨x, hx, by simp [he]⟩
      rw [ha] at this; cases this
    · simp [hi, ha, bind, Except.bind] at h

/-- When the input is within the limits of `cedarc --policies`, the ids of the sections of `md`
    are strictly increasing from 1 and none is the id of the link types section,
    `compilePolicySetEncodedH` compiles the set and inserts the link types section. -/
theorem compilePolicySetEncodedH_eq_of {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray}
    (hlim : Limits.withinLimits inp schema = true)
    (hinc : sectionsIncreasing md.sections = true)
    (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes) :
    compilePolicySetEncodedH inp schema kind md H = (do
      let cps ← compileSetT inp schema kind
      let lt ← linkTypesSection inp schema
      let md := { md with sections := withLinkTypes md.sections lt }
      if cps.templates.isEmpty then Wire.encodePolicySet md cps
      else Wire.encodePolicySet md { cps with linksDigest := H (← Wire.linksDigestInput cps) }) := by
  simp only [Limits.withinLimits, Bool.and_eq_true, decide_eq_true_eq] at hlim
  have h1 : ¬ Limits.inputSize inp schema > Limits.inputSizeMax := by omega
  have h2 : ¬ Limits.environmentCount schema > Limits.environmentsMax := by omega
  have ha : md.sections.any (·.1 == Wire.sectionLinkTypes) = false := by
    rw [List.any_eq_false]; intro x hx; simpa using hno x hx
  unfold compilePolicySetEncodedH
  simp only [h1, h2, hinc, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- If `compilePolicySetEncodedH` returns `b`, the compile of the set with the link types section
    inserted returns `b`. -/
theorem compilePolicySetEncodedH_body {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    (do
      let cps ← compileSetT inp schema kind
      let lt ← linkTypesSection inp schema
      let md := { md with sections := withLinkTypes md.sections lt }
      if cps.templates.isEmpty then Wire.encodePolicySet md cps
      else Wire.encodePolicySet md { cps with linksDigest := H (← Wire.linksDigestInput cps) }) =
      Except.ok (ε := String) b := by
  obtain ⟨hinc, hno⟩ := compilePolicySetEncodedH_sections h
  rw [← compilePolicySetEncodedH_eq_of (compilePolicySetEncodedH_limits h) hinc hno]; exact h

/-- Without templates and links, when the input is within the limits of `cedarc --policies` and
    the ids of the sections of `md` are strictly increasing from 1 and none is the id of the link
    types section, `compilePolicySetEncodedH` is `compilePolicySetEncoded`. -/
theorem compilePolicySetEncodedH_static {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} (ht : inp.templates = []) (hl : inp.links = [])
    (hlim : Limits.withinLimits inp schema = true)
    (hinc : sectionsIncreasing md.sections = true)
    (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes) :
    compilePolicySetEncodedH inp schema kind md H = compilePolicySetEncoded inp.statics schema kind md := by
  rw [compilePolicySetEncodedH_eq_of hlim hinc hno]
  unfold compilePolicySetEncoded linkTypesSection
  rw [compileSetT_static ht hl]
  simp only [ht, ↓reduceIte, withLinkTypes_nil_right, bind, Except.bind]
  cases hc : compilePolicySet inp.statics schema kind with
  | error e => rfl
  | ok c => simp [compilePolicySet_templates hc]

/-- `compilePolicySetEncodedH` is `compilePolicySetEncodedT` with the link types section inserted
    into the sections of the metadata, for some links digest. -/
theorem compilePolicySetEncodedH_T {inp : TInput} {schema : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp schema kind md H = .ok b) :
    ∃ lt ld, linkTypesSection inp schema = .ok lt ∧
      compilePolicySetEncodedT inp schema kind
        { md with sections := withLinkTypes md.sections lt } ld = .ok b := by
  have h := compilePolicySetEncodedH_body h
  unfold compilePolicySetEncodedT
  cases hc : compileSetT inp schema kind with
  | error e => rw [hc] at h; cases h
  | ok cps =>
    cases hlt : linkTypesSection inp schema with
    | error e => simp [hc, hlt, bind, Except.bind] at h
    | ok lt =>
      simp only [hc, hlt, bind, Except.bind] at h ⊢
      by_cases hte : cps.templates.isEmpty = true
      · simp only [hte, ↓reduceIte] at h ⊢
        exact ⟨lt, ByteArray.empty, rfl, h⟩
      · simp only [hte, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hd : Wire.linksDigestInput cps with
        | error e => simp [hd] at h
        | ok d =>
          simp only [hd] at h
          exact ⟨lt, H d, rfl, h⟩

/-- The main program of a set compiled with templates is that of the static
    policies, and its header lists the static policies, then the linked policies. -/
theorem compileSetT_main {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    ∃ c lps, compilePolicySet inp.statics schema kind mode = .ok c ∧ inp.linked = .ok lps ∧
      cps.kind = c.kind ∧ cps.prog = c.prog ∧
      cps.policies = c.policies ++ lps.map fun p => (p.id, p.effect) := by
  obtain ⟨c, hc, -, ⟨lps, hlps⟩, -, hcases⟩ := compileSetT_inv h
  refine ⟨c, lps, hc, hlps, ?_⟩
  rcases hcases with ⟨ht, rfl⟩ | ⟨-, tps, rows, fb, hF1, hF2, -, rfl⟩
  · obtain ⟨-, rfl⟩ := linked_noTemplates ht hlps
    simp
  · refine ⟨rfl, rfl, ?_⟩
    simp only [List.append_cancel_left_eq]
    have hF3 := List.mapM_ok_iff_forall₂.1 hlps
    refine forall₂_map_eq hF2 hF3 fun l row p _ hrow hp => ?_
    obtain ⟨hid, x, hx, hxi, -⟩ := linkRow_inv hrow
    obtain ⟨x', hx', hlink⟩ := linkWith_inv hp
    rw [hx] at hx'
    cases hx'
    obtain ⟨ct, hct, hcomp⟩ := forall₂_getElem? hF1 hxi
    obtain ⟨_, _, _, _, -, -, -, -, -, -, hpid, -, -⟩ := link_scopes hlink
    rw [hid, hpid, hct, link_effect hlink]
    simp [(compileTemplate_inv hcomp).1]

/-! ### Acceptance -/

theorem forM_ne_error {α ε : Type} {f : α → Except ε Unit} {xs : List α}
    (h : ∀ x ∈ xs, f x = .ok ()) {e : ε} : xs.forM f ≠ .error e := by
  rw [forM_ok_of_all h]; simp

theorem mapM_ne_error {α β ε : Type} {f : α → Except ε β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) {e : ε} : xs.mapM f ≠ .error e := by
  obtain ⟨ys, hys⟩ := mapM_ok_of_all h
  rw [hys]; simp

/-- A set compiles with templates only if its schema is well formed, its static
    policies pass `validatePolicies`, every template has a slot and a valid link,
    and every link links to a policy that passes `validatePolicy`. -/
theorem compileSetT_accepted {inp : TInput} {schema : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp schema kind mode = .ok cps) :
    schema.validateWellFormed = .ok () ∧ validatePolicies inp.statics schema = .ok () ∧
      (∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true) ∧
      ∃ lps, inp.linked = .ok lps ∧ ∀ p ∈ lps, validatePolicy p schema = .ok () := by
  obtain ⟨c, hc, hvl, ⟨lps, hlps⟩, hlv, -⟩ := compileSetT_inv h
  obtain ⟨hw, hv⟩ := compilePolicySet_accepted hc
  refine ⟨hw, hv, fun x hx => ⟨compileSetT_hasSlot h x hx, hvl x hx⟩, lps, hlps,
    fun p hp => ?_⟩
  obtain ⟨l, hl, hlp⟩ := forall₂_mem_right (List.mapM_ok_iff_forall₂.1 hlps) hp
  obtain ⟨x, hx, hlink⟩ := linkWith_inv hlp
  obtain ⟨x', hx', hvalid⟩ := hlv l hl
  rw [hx] at hx'
  cases hx'
  exact (linkValid_ok_iff hlink).1 hvalid

/-- `typecheckPolicy` succeeds or not by the policy's expression only. -/
theorem typecheckPolicy_ok_congr {p q : Policy} (h : p.toExpr = q.toExpr) (env : TypeEnv) :
    (∃ tx, typecheckPolicy p env = .ok tx) ↔ (∃ tx, typecheckPolicy q env = .ok tx) := by
  rw [typecheckPolicy_ok_iff, typecheckPolicy_ok_iff, h]

/-- The trueified template typechecks in every environment of `envsLive`. -/
theorem envsLive_typechecks (id : PolicyID) (t : Template) (schema : Schema) :
    ∀ env ∈ envsLive t schema, ∃ tx, typecheckPolicy (trueified id t) env = .ok tx := fun env h =>
  (typecheckPolicy_ok_congr (p := trueified default t) (q := trueified id t) rfl env).1
    ((envsLive_mem_iff t schema env).1 h).2

/-- The block of every template compiles. -/
theorem templateBlock_total (id : PolicyID) (t : Template) (schema : Schema) (mode : FullPath.Mode) :
    ∃ prog, templateBlock id t schema mode = .ok prog := by
  obtain ⟨m₀, hm₀, -⟩ := mergedIn_ok_of_typechecks (envsLive_typechecks id t schema)
  -- The block compiles the normalized template, which has its own merged typing (`normMerged_inv`).
  obtain ⟨-, hq⟩ := normMerged_inv hm₀
  have hnorm : Normalize.normMerged (trueified id t) m₀ =
      ((Normalize.normMerged (trueified id t) m₀).1, (Normalize.normMerged (trueified id t) m₀).2) :=
    rfl
  generalize (Normalize.normMerged (trueified id t) m₀).1 = q at hq hnorm
  generalize (Normalize.normMerged (trueified id t) m₀).2 = m at hq hnorm
  obtain ⟨m', hm', hc⟩ := mergedIn_ok_of_typechecks (Merged.mergedIn_typechecks hq)
  rw [hq] at hm'
  cases hm'
  have hitems : ∀ it ∈ index 0 [(q, m)], Compilable it.2.1.toExpr it.2.2 := by
    intro it hit
    simp only [index, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    exact hc
  obtain ⟨prog, hprog⟩ := compileProg_total (ets := schema.ets) (nres := 1)
    (c := FullPath.codeOf (envsLive t schema) mode [(q, m)])
    ⟨compiles_arrange _ mode _ _ _
      (fun it h => compiles_fullBlock (hitems it (List.mem_filter.1 h).1))
      (fun us it h => compiles_classBlock (hitems it (List.mem_filter.1 h).1)
        (by
          rw [show it = (0, q, m) by simpa [index] using (List.mem_filter.1 h).1]
          exact classTyping_compiles (mergedIn_inv hq) (Merged.mergedIn_typechecks hq) us)),
      trivial⟩
  refine ⟨prog, ?_⟩
  unfold templateBlock
  simp only [hm₀, bind, Except.bind, hnorm]
  exact hprog

/-- The decision block of every template compiles. -/
theorem templateDecisionBlock_total (id : PolicyID) (t : Template) (schema : Schema) :
    ∃ prog, templateDecisionBlock id t schema = .ok prog := by
  obtain ⟨m₀, hm₀, -⟩ := mergedIn_ok_of_typechecks (p := { trueified id t with effect := .permit })
    (envs := envsLive t schema) (envsLive_typechecks id t schema)
  obtain ⟨-, hq⟩ := normMerged_inv hm₀
  obtain ⟨prog, hprog⟩ := compileProg_total (ets := schema.ets) (nres := 1)
    (DecisionPath.codeOf_ok
      (ps := [(Normalize.normMerged { trueified id t with effect := .permit } m₀).1])
      (ms := [(Normalize.normMerged { trueified id t with effect := .permit } m₀).2])
      (.cons hq .nil)).2.2
  exact ⟨prog, by unfold templateDecisionBlock; simp only [hm₀, bind, Except.bind]; exact hprog⟩

/-- The policies of `ps` with effect `forbid`, with effect `permit`, have the merged typings of
    the forbids among the typed policies `ps.zip ms`: the pairs `forbidsProg` compiles. -/
theorem forbids_typed {envs : List TypeEnv} :
    ∀ {ps : Policies} {ms : List Merged.MTypedExpr},
      List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms →
      ∃ ms', List.Forall₂ (fun q m => mergedIn q envs = .ok m)
          ((ps.filter (·.effect == .forbid)).map fun p => { p with effect := .permit }) ms' ∧
        ((ps.zip ms).filter (·.1.effect == .forbid)).map
            (fun pm => ({ pm.1 with effect := .permit }, pm.2)) =
          ((ps.filter (·.effect == .forbid)).map fun p => { p with effect := .permit }).zip ms'
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | p :: ps, m :: ms, .cons hpm hrest => by
    obtain ⟨ms', hF, hz⟩ := forbids_typed hrest
    by_cases hf : p.effect = .forbid
    · refine ⟨m :: ms', ?_, ?_⟩
      · simp only [List.filter_cons, hf, beq_self_eq_true, ↓reduceIte, List.map_cons]
        exact .cons hpm hF
      · simp only [List.zip_cons_cons, List.filter_cons, hf, beq_self_eq_true, ↓reduceIte,
          List.map_cons, hz]
    · refine ⟨ms', ?_, ?_⟩
      · simpa [List.filter_cons, hf] using hF
      · simpa [List.zip_cons_cons, List.filter_cons, hf] using hz

/-- The forbids program of a typed set compiles. -/
theorem forbidsProg_total {ps : Policies} {ms : List Merged.MTypedExpr} {schema : Schema}
    (hty : typePolicies ps schema = .ok ms) : ∃ prog, forbidsProg ps ms schema = .ok prog := by
  obtain ⟨ms', hF, hz⟩ := forbids_typed (typePolicies_inv hty).2.2
  obtain ⟨prog, hprog⟩ := compileProg_total (ets := schema.ets) (nres := 1) (DecisionPath.codeOf_ok hF).2.2
  exact ⟨prog, by unfold forbidsProg; rw [hz]; exact hprog⟩

/-- Every template compiles. -/
theorem compileTemplate_total (id : PolicyID) (t : Template) (schema : Schema) (kind : Kind)
    (mode : FullPath.Mode) : ∃ ct, compileTemplate id t schema kind mode = .ok ct := by
  unfold compileTemplate
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  cases kind with
  | full =>
    obtain ⟨prog, hp⟩ := templateBlock_total id ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ schema mode
    simp only [hp, bind, Except.bind]
    exact ⟨_, rfl⟩
  | decision =>
    obtain ⟨prog, hp⟩ := templateDecisionBlock_total id ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ schema
    simp only [hp, bind, Except.bind]
    exact ⟨_, rfl⟩

/-- A link binds the slots of its template. -/
theorem link_bound {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) :
    ∃ ps rs, t.principalScope = .principalScope ps ∧ t.resourceScope = .resourceScope rs ∧
      (∀ s, scopeSlot ps = some s → (σ.find? s).isSome) ∧
      (∀ s, scopeSlot rs = some s → (σ.find? s).isSome) := by
  obtain ⟨ps, rs, _, _, htp, htr, -, -, -, -, -, hlp, hlr⟩ := link_scopes hp
  have one : ∀ {st s'}, ScopeLink σ st s' → ∀ s, scopeSlot st = some s → (σ.find? s).isSome := by
    intro st s' hl s hs
    cases hl <;> simp_all [scopeSlot]
  exact ⟨ps, rs, htp, htr, one hlp, one hlr⟩

/-- The first element `find?` returns has an index `findIdx?` returns. -/
theorem findIdx?_of_find? {α : Type} {xs : List α} {p : α → Bool} {x : α}
    (h : xs.find? p = some x) : ∃ i, xs.findIdx? p = some i ∧ xs[i]? = some x := by
  obtain ⟨hp, i, hi, hx, hj⟩ := List.find?_eq_some_iff_getElem.1 h
  refine ⟨i, List.findIdx?_eq_some_iff_getElem.2 ⟨hi, by rw [hx]; exact hp, fun j hji => ?_⟩, ?_⟩
  · simpa using hj j hji
  · rw [List.getElem?_eq_getElem hi, hx]

/-- The row of a link that links compiles. -/
theorem linkRow_total {ts : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {p : Policy}
    (h : linkWith ts l = .ok p) : ∃ row, linkRow ts l = .ok row := by
  obtain ⟨x, hx, hlink⟩ := linkWith_inv h
  obtain ⟨ps, rs, htp, htr, hbp, hbr⟩ := link_bound hlink
  obtain ⟨i, hi, hxi⟩ := findIdx?_of_find? hx
  unfold linkRow
  simp only [hi, hxi, bind, Except.bind]
  obtain ⟨id, ⟨e, ⟨ps'⟩, a, ⟨rs'⟩, c⟩⟩ := x
  simp only [PrincipalScopeTemplate.principalScope.injEq,
    ResourceScopeTemplate.resourceScope.injEq] at htp htr
  subst htp htr
  simp only
  split
  · rename_i err herr
    refine absurd herr (mapM_ne_error fun s hs => ?_)
    have hb : (l.slotEnv.find? s).isSome := by
      have e : [scopeSlot ps', scopeSlot rs'].filterMap _root_.id =
          (scopeSlot ps').toList ++ (scopeSlot rs').toList := by
        cases scopeSlot ps' <;> cases scopeSlot rs' <;> rfl
      rw [e] at hs
      rcases List.mem_append.1 hs with h | h
      · exact hbp s (by simpa using h)
      · exact hbr s (by simpa using h)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hb
    exact ⟨u, by simp [hu]⟩
  · exact ⟨_, rfl⟩

/-- A set compiles with templates, to either kind and in every mode, if its
    schema is well formed and non-vacuous, its static policies pass `validatePolicies`, every
    template has a slot and a valid link, every template with two slots has a schema with at
    most `slotCandidatesMax` slot candidates (`slotCandidatesFit`), and every link links to a
    policy that passes `validatePolicy`. -/
theorem compileSetT_ok_of_accepted {inp : TInput} {schema : Schema} {kind : Kind}
    {mode : FullPath.Mode} {lps : Policies} (hw : schema.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous schema) (hs : validatePolicies inp.statics schema = .ok ())
    (ht : ∀ x ∈ inp.templates, hasSlot x.2 = true ∧ hasValidLink x.2 schema = true)
    (hcand : ∀ x ∈ inp.templates, slotCandidatesFit x.2 schema = true)
    (hl : inp.linked = .ok lps)
    (hv : ∀ p ∈ lps, validatePolicy p schema = .ok ()) :
    ∃ cps, compileSetT inp schema kind mode = .ok cps := by
  obtain ⟨ms, hms⟩ := typePolicies_ok_of_accepted hw hnv hs
  obtain ⟨c, hc⟩ := compilePolicySet_ok_of_accepted (kind := kind) (mode := mode) hw hnv hs
  have hc' : compileTyped inp.statics ms schema kind mode = .ok c := by
    unfold compilePolicySet at hc
    simp only [hms, bind, Except.bind] at hc
    exact hc
  have hF := List.mapM_ok_iff_forall₂.1 hl
  unfold compileSetT
  simp only [hms, hc', bind, Except.bind]
  split
  · rename_i err herr
    refine absurd herr (forM_ne_error fun x hx => ?_)
    obtain ⟨⟨id, t⟩, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨hslot, this⟩ := ht _ hx'
    have hf := hcand _ hx'
    unfold hasValidLink at this
    simp [this, hslot, hf]
  · rw [hl]
    try simp only
    split
    · rename_i err herr
      refine absurd herr (forM_ne_error fun l hl' => ?_)
      obtain ⟨p, hp, hlp⟩ := forall₂_mem_left hF hl'
      obtain ⟨x, hx, hlink⟩ := linkWith_inv hlp
      have hvalid := (linkValid_ok_iff hlink).2 (hv p hp)
      unfold linkValid at hvalid
      rw [find?_infos, hx]
      simp [hvalid]
    · split
      · exact ⟨_, rfl⟩
      · split
        · rename_i err herr
          exact absurd herr (mapM_ne_error fun ⟨id, t⟩ _ => compileTemplate_total id t schema kind mode)
        · try simp only
          split
          · rename_i err herr
            refine absurd herr (mapM_ne_error fun l hl' => ?_)
            obtain ⟨p, -, hlp⟩ := forall₂_mem_left hF hl'
            exact linkRow_total hlp
          · cases kind with
            | full => exact ⟨_, rfl⟩
            | decision =>
              obtain ⟨f, hf⟩ := forbidsProg_total hms
              simp only [hf, Functor.map, Except.map]
              exact ⟨_, rfl⟩

end Cedarc.Proof
