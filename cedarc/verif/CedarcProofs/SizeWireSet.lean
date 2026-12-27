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
import CedarcProofs.SizeWire
import CedarcProofs.CompleteEncoderLeanSize

/-!
# Size of the wire encoding of a compiled policy set

We bound the wire measure `wireMeasL md cps lt` of every set `cps` that `compileSetT` returns by
the wire measure of the metadata `md`, the sections `lt`, an explicit function `wireInput inp`
of the ids of the policies, templates and links of the input, and the sum `progSum cps` of the
wire measures of the programs of `cps` (`wireMeasL_le_input`). The programs of `cps` are the
program that `compileTyped` returns, one block per template (`compileTemplate`) and, on the
decision kind with templates, the forbids program (`forbidsProg`) (`compileSetT_progs`); each is
the result of `compileProg` on a code given by `fullProg_code`, `decisionProg_code`,
`templateBlock_code`, `templateDecisionBlock_code` and `forbidsProg_code`. The number of bytes that `compilePolicySetEncodedH` returns is at most the same bound
(`compilePolicySetEncodedH_size_le_input`).
-/
open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs
namespace SzW

/-! ### Lists computed by `mapM` -/

theorem mapM_forall₂ {α β : Type} {F : α → Except String β} :
    ∀ {l : List α} {ys : List β}, l.mapM F = .ok ys → List.Forall₂ (fun x y => F x = .ok y) l ys
  | [], ys, h => by
    have h' : (Except.ok [] : Except String (List β)) = .ok ys := h
    cases h'; exact .nil
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨bs, hbs, h⟩ := except_bind_ok_iff.1 h
    have h' : (Except.ok (b :: bs) : Except String (List β)) = .ok ys := h
    cases h'
    exact .cons hb (mapM_forall₂ hbs)

theorem sum_forall₂_le {α β : Type} {R : α → β → Prop} (f : α → Nat) (g : β → Nat)
    (hR : ∀ x y, R x y → g y ≤ f x) :
    ∀ {l : List α} {ys : List β}, List.Forall₂ R l ys → (ys.map g).sum ≤ (l.map f).sum
  | [], [], .nil => by simp
  | _ :: _, _ :: _, .cons h hs => by
    have := hR _ _ h
    have := sum_forall₂_le f g hR hs
    simp only [List.map_cons, List.sum_cons]; omega

theorem pol_sum {α : Type} (g : α → PolicyID × Effect) :
    ∀ (l : List α), l.length + ((l.map g).map wPol).sum = (l.map fun x => wStr (g x).1 + 2).sum
  | [] => rfl
  | x :: l => by
    have := pol_sum g l
    simp only [List.map_cons, List.length_cons, List.sum_cons, wPol] at this ⊢
    omega

/-! ### The parts of a compiled set -/

/-- For every set `cps` that `compileTyped ps ms s kind mode` returns, the header of `cps` lists
    the ids and effects of `ps`, `cps` has no template, link or forbids program, and its program
    is the program that `fullProg` (on the full kind) or `decisionProg` (on the decision kind)
    returns. -/
theorem compileTyped_parts {ps : Policies} {ms : List Merged.MTypedExpr} {s : Schema} {kind : Kind}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} (h : compileTyped ps ms s kind mode = .ok cps) :
    cps.policies = ps.map (fun p => (p.id, p.effect)) ∧ cps.templates = [] ∧ cps.links = [] ∧
      cps.forbids = none ∧ (kind = .full → fullProg ps ms s mode = .ok cps.prog) ∧
      (kind = .decision → decisionProg ps ms s = .ok cps.prog) := by
  unfold compileTyped at h
  dsimp only at h
  split at h
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> intro hk <;> first | exact hp | cases hk
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> intro hk <;> first | exact hp | cases hk

/-- For every link `l` and row `r` that `linkRow ts l` returns, `r` has the id of `l`, a template
    index below the length of `ts`, at most two uids, and each uid of `r` is the value of a slot
    of `l`. -/
theorem linkRow_parts {ts : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {r : PLink}
    (h : linkRow ts l = .ok r) :
    r.id = l.id ∧ r.tpl < ts.length ∧ r.uids.length ≤ 2 ∧
      ∀ u ∈ r.uids, ∃ sl, l.slotEnv.find? sl = some u := by
  unfold linkRow at h
  split at h
  · rename_i i hi
    split at h
    · rename_i p t ht
      split at h
      split at h
      obtain ⟨uids, hu, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨rfl, (List.getElem?_eq_some_iff.mp ht).1, ?_, fun u hu' => ?_⟩
      · have := mapM_length_ok hu
        have h2 : ∀ (a b : Option SlotID), ([a, b].filterMap id).length ≤ 2 := fun a b => by
          cases a <;> cases b <;> simp
        show uids.length ≤ 2
        rw [this]; exact h2 _ _
      · obtain ⟨sl, -, hsl⟩ := mapM_ok_out hu u hu'
        refine ⟨sl, ?_⟩
        split at hsl
        · rename_i u' hf; cases hsl; exact hf
        · cases hsl
    · simp at h
  · simp at h

/-- For every link `l` and row `r` that `linkRow ts l` returns, the wire measure of `r` is at
    most `wStr l.id + 4 + ts.length + 2 * linkAtom l`. -/
theorem wLink_le {ts : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {r : PLink}
    (h : linkRow ts l = .ok r) : wLink r ≤ wStr l.id + 4 + ts.length + 2 * linkAtom l := by
  obtain ⟨hid, htpl, hlen, hu⟩ := linkRow_parts h
  have hs := sum_le_mul wUid (linkAtom l) r.uids (fun u hmem => by
    obtain ⟨sl, hf⟩ := hu u hmem
    have hm := Cedar.Data.Map.find?_mem_toList hf
    have h1 := le_foldr_max_of_mem (fun x : SlotID × EntityUID => uidAtom x.2) hm
    have h2 : wUid u = uidAtom u := by simp only [wUid, wStr, uidAtom]; omega
    simp only [linkAtom]
    simp only at h1
    omega)
  have := Nat.mul_le_mul_right (linkAtom l) hlen
  unfold wLink
  rw [hid]
  omega

/-- For every template `t` and compiled template `pt` that `compileTemplate id t s kind mode`
    returns, `pt` has the id `id`, and its program is the block that `templateBlock` (on the full
    kind) or `templateDecisionBlock` (on the decision kind) returns. -/
theorem compileTemplate_parts {id : String} {t : Template} {s : Schema} {kind : Kind}
    {mode : FullPath.Mode} {pt : PTemplate} (h : compileTemplate id t s kind mode = .ok pt) :
    pt.id = id ∧ (kind = .full → templateBlock id t s mode = .ok pt.prog) ∧
      (kind = .decision → templateDecisionBlock id t s = .ok pt.prog) := by
  unfold compileTemplate at h
  dsimp only at h
  split at h <;>
  · obtain ⟨prog, hp, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    refine ⟨rfl, ?_, ?_⟩ <;> intro hk <;> first | exact hp | cases hk

/-! ### The programs of a compiled set -/

/-- **Programs of a compiled set.** For every set `cps` that `compileSetT inp s kind mode`
    returns, there are merged typings `ms` that `typePolicies inp.statics s` returns such that:
    the program of `cps` is the program that `fullProg inp.statics ms s mode` (on the full kind)
    or `decisionProg inp.statics ms s` (on the decision kind) returns; every template of `cps` is
    the result of `compileTemplate` on a template of `inp`; and the forbids program of `cps`, if
    any, is the program that `forbidsProg inp.statics ms s` returns. -/
theorem compileSetT_progs {inp : TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok cps) :
    ∃ ms, typePolicies inp.statics s = .ok ms ∧
      (kind = .full → fullProg inp.statics ms s mode = .ok cps.prog) ∧
      (kind = .decision → decisionProg inp.statics ms s = .ok cps.prog) ∧
      (∀ pt ∈ cps.templates, ∃ x ∈ inp.templates, compileTemplate x.1 x.2 s kind mode = .ok pt) ∧
      (∀ f, cps.forbids = some f → forbidsProg inp.statics ms s = .ok f) := by
  unfold compileSetT at h
  obtain ⟨ms, hms, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨-, ht0, -, hf0, hfu, hde⟩ := compileTyped_parts hc0
  refine ⟨ms, hms, ?_⟩
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  split at h
  · have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    refine ⟨hfu, hde, fun pt hpt => ?_, fun f hf => ?_⟩
    · rw [ht0] at hpt; cases hpt
    · rw [hf0] at hf; cases hf
  · obtain ⟨templates, htm, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, -, h⟩ := except_bind_ok_iff.1 h
    have htp : ∀ pt ∈ templates, ∃ x ∈ inp.templates, compileTemplate x.1 x.2 s kind mode = .ok pt :=
      fun pt hpt => mapM_ok_out htm pt hpt
    split at h
    · obtain ⟨f, hf, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨hfu, hde, htp, fun f' hf' => by cases hf; cases hf'⟩
    · obtain ⟨f, hf, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨hfu, hde, htp, fun f' hf' => ?_⟩
      obtain ⟨g, hg, rfl⟩ := Cedarc.Compiler.except_map_ok_iff.1 hf
      cases hf'
      exact hg

/-- For every program `pp` that `fullProg ps ms s mode` returns, `compileProg` returns `pp` on
    the entity schema of `s`, `ps.length` result slots and the code `Steps.fullCode`. -/
theorem fullProg_code {ps : Policies} {ms : List Merged.MTypedExpr} {s : Schema}
    {mode : FullPath.Mode} {pp : PProg} (h : fullProg ps ms s mode = .ok pp) :
    compileProg s.ets ps.length (Steps.fullCode s.environments mode ps ms) = .ok pp := h

/-- For every program `pp` that `decisionProg ps ms s` returns, `compileProg` returns `pp` on the
    entity schema of `s`, one result slot and the code `Steps.decisionCode`. -/
theorem decisionProg_code {ps : Policies} {ms : List Merged.MTypedExpr} {s : Schema} {pp : PProg}
    (h : decisionProg ps ms s = .ok pp) :
    compileProg s.ets 1 (Steps.decisionCode s.environments ps ms) = .ok pp := h

/-- For every program `pp` that `forbidsProg ps ms s` returns, `compileProg` returns `pp` on the
    entity schema of `s`, one result slot and the decision code of the forbids of `ps` with effect
    `permit` over the environments of `s`. -/
theorem forbidsProg_code {ps : Policies} {ms : List Merged.MTypedExpr} {s : Schema} {pp : PProg}
    (h : forbidsProg ps ms s = .ok pp) :
    compileProg s.ets 1 (DecisionPath.codeOf s.environments
      (((ps.zip ms).filter (·.1.effect == .forbid)).map fun (p, m) => ({ p with effect := .permit }, m)))
      = .ok pp := h

/-- For every block `pp` that `templateBlock id t s mode` returns, there is a merged typing `m`
    that `mergedIn` returns on the trueified template over `envsLive t s`, and `compileProg`
    returns `pp` on the entity schema of `s`, one result slot and the full code of the trueified
    template with `m` over `envsLive t s`. -/
theorem templateBlock_code {id : String} {t : Template} {s : Schema} {mode : FullPath.Mode}
    {pp : PProg} (h : templateBlock id t s mode = .ok pp) :
    ∃ m, mergedIn (trueified id t) (envsLive t s) = .ok m ∧
      compileProg s.ets 1 (FullPath.codeOf (envsLive t s) mode
        [Normalize.normMerged (trueified id t) m]) = .ok pp := by
  unfold templateBlock at h
  obtain ⟨m, hm, h⟩ := except_bind_ok_iff.1 h
  exact ⟨m, hm, h⟩

/-- For every block `pp` that `templateDecisionBlock id t s` returns, there is a merged typing
    `m` that `mergedIn` returns on the trueified template with effect `permit` over
    `envsLive t s`, and `compileProg` returns `pp` on the entity schema of `s`, one result slot
    and the decision code of that template with `m` over `envsLive t s`. -/
theorem templateDecisionBlock_code {id : String} {t : Template} {s : Schema} {pp : PProg}
    (h : templateDecisionBlock id t s = .ok pp) :
    ∃ m, mergedIn { trueified id t with effect := .permit } (envsLive t s) = .ok m ∧
      compileProg s.ets 1 (DecisionPath.codeOf (envsLive t s)
        [Normalize.normMerged { trueified id t with effect := .permit } m]) = .ok pp := by
  unfold templateDecisionBlock at h
  obtain ⟨m, hm, h⟩ := except_bind_ok_iff.1 h
  exact ⟨m, hm, h⟩

/-! ### The wire measure of a compiled set -/

/-- Returns the bound on the wire measure of the row of the link `l` and of its entry in the
    header, in a set with `T` templates: `2 * wStr l.id + 7 + T + 2 * linkAtom l`. -/
def linkWire (T : Nat) (l : TemplateLinkedPolicy) : Nat := 2 * wStr l.id + 7 + T + 2 * linkAtom l

/-- Returns the part of the bound on the wire measure of a compiled set that depends on the
    input `inp` only: the fixed fields, the ids of the static policies and, with templates, the
    ids of the templates and `linkWire` of each link. -/
def wireInput (inp : TInput) : Nat :=
  9 + (inp.statics.map fun p => wStr p.id + 2).sum +
    (if inp.templates = [] then 0 else
      49 + inp.templates.length + (inp.templates.map fun x => wStr x.1 + 7).sum +
        (inp.links.map (linkWire inp.templates.length)).sum)

/-- Returns the sum of the wire measures of the programs of the set `cps`: its program, the
    block of each template and the forbids program. -/
def progSum (cps : PCompiledPolicySet) : Nat :=
  wProg cps.prog + (cps.templates.map fun t => wProg t.prog).sum + (cps.forbids.map wProg).getD 0

theorem wTpl_sum (ts : List PTemplate) :
    (ts.map wTpl).sum = (ts.map fun t => wStr t.id + 7).sum + (ts.map fun t => wProg t.prog).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih, wTpl]; omega

theorem link_sum (rs : List PLink) :
    (rs.map fun r : PLink => wStr r.id + 2 + 1 + wLink r).sum =
      (rs.map fun r : PLink => wStr r.id + 2).sum + rs.length + (rs.map wLink).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- **Size of the wire encoding of a compiled set.** For every input `inp`, schema `s`, kind
    `kind`, mode `mode` and set `cps` that `compileSetT inp s kind mode` returns, and for every
    metadata `md` and list of sections `lt`, the wire measure `wireMeasL md cps lt` is at most
    `wMeta md + lt.length + (lt.map wSec).sum + wireInput inp + progSum cps`. -/
theorem wireMeasL_le_input {inp : TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok cps) (md : Wire.Metadata)
    (lt : List (UInt32 × ByteArray)) :
    wireMeasL md cps lt ≤ wMeta md + lt.length + (lt.map wSec).sum + wireInput inp + progSum cps := by
  have hmeta : wMeta { md with sections := md.sections ++ lt } =
      wMeta md + lt.length + (lt.map wSec).sum := by
    simp only [wMeta, List.length_append, List.map_append, List.sum_append]; omega
  have hd : digest0.size = 32 := by
    show (Array.replicate 32 (0 : UInt8)).size = 32; simp
  unfold compileSetT at h
  obtain ⟨ms, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨hp0, ht0, -, hf0, -, -⟩ := compileTyped_parts hc0
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  have hst : inp.statics.length + ((inp.statics.map fun p : Policy => (p.id, p.effect)).map wPol).sum
      = (inp.statics.map fun p => wStr p.id + 2).sum := pol_sum (fun p : Policy => (p.id, p.effect)) _
  split at h
  · have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    unfold wireMeasL wSet wBody progSum wireInput
    simp only [ht0, ↓reduceIte, hmeta, hp0, hf0, List.length_map]
    omega
  · rename_i hne
    obtain ⟨templates, htm, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, hlk, h⟩ := except_bind_ok_iff.1 h
    have htl := mapM_length_ok htm
    have hT : inp.templates ≠ [] := by
      intro e; rw [e] at hne; exact hne rfl
    have hT' : templates ≠ [] := by
      intro e; rw [e] at htl; exact hT (List.eq_nil_of_length_eq_zero htl.symm)
    have hids := sum_forall₂_le (fun x : TemplateID × Template => wStr x.1 + 7)
      (fun t : PTemplate => wStr t.id + 7)
      (fun x y hxy => by rw [(compileTemplate_parts hxy).1]) (mapM_forall₂ htm)
    have hlinks := sum_forall₂_le (linkWire inp.templates.length)
      (fun r : PLink => wStr r.id + 2 + 1 + wLink r)
      (fun l r hlr => by
        have := wLink_le hlr
        have := (linkRow_parts hlr).1
        unfold linkWire; rw [this] at *; omega) (mapM_forall₂ hlk)
    have hls : links.length + ((links.map fun l : PLink =>
        (l.id, ((templates[l.tpl]?).map (·.effect)).getD Effect.permit)).map wPol).sum
        = (links.map fun r : PLink => wStr r.id + 2).sum := pol_sum _ _
    have hlsum := link_sum links
    split at h
    all_goals
      obtain ⟨f, -, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      unfold wireMeasL wSet wBody wLinks progSum wireInput
      simp only [hT, hT', ↓reduceIte, hmeta, hp0, hd, wTpl_sum, List.length_append,
        List.map_append, List.sum_append, List.length_map]
      omega

/-- For every input `inp` and schema `s`, with `A = inputAtomMax inp s`, `n`, `T` and `nl` the
    numbers of static policies, templates and links of `inp`, `wireInput inp` is at most
    `58 + n * (6 + A) + T * (12 + A) + nl * (15 + T + 4 * A)`. -/
theorem wireInput_le (inp : TInput) (s : Schema) :
    wireInput inp ≤ 58 + inp.statics.length * (6 + inputAtomMax inp s) +
      inp.templates.length * (12 + inputAtomMax inp s) +
      inp.links.length * (15 + inp.templates.length + 4 * inputAtomMax inp s) := by
  have hid : idsAtomMax inp ≤ inputAtomMax inp s := by simp only [inputAtomMax]; omega
  have hlk : linkAtomMax inp ≤ inputAtomMax inp s := by simp only [inputAtomMax]; omega
  generalize inputAtomMax inp s = A at hid hlk
  have h1 := sum_le_mul (fun p : Policy => wStr p.id + 2) (6 + A) inp.statics (fun p hp => by
    have := le_foldr_max_of_mem (fun p : Policy => strAtom p.id) hp
    have e : wStr p.id = 4 + strAtom p.id := rfl
    simp only [idsAtomMax] at hid
    omega)
  have h2 := sum_le_mul (fun x : TemplateID × Template => wStr x.1 + 7) (11 + A) inp.templates
    (fun x hx => by
      have := le_foldr_max_of_mem (fun x : TemplateID × Template => strAtom x.1) hx
      have e : wStr x.1 = 4 + strAtom x.1 := rfl
      simp only [idsAtomMax] at hid
      omega)
  have h3 := sum_le_mul (linkWire inp.templates.length) (15 + inp.templates.length + 4 * A)
    inp.links (fun l hl => by
      have := le_foldr_max_of_mem linkAtom hl
      have e : strAtom l.id ≤ linkAtom l := by simp only [linkAtom]; omega
      simp only [linkAtomMax] at hlk
      simp only [linkWire, wStr]; simp only [strAtom] at e; omega)
  have h4 : inp.templates.length * (11 + A) + inp.templates.length ≤
      inp.templates.length * (12 + A) := by
    rw [show 12 + A = (11 + A) + 1 by omega, Nat.mul_succ]
  unfold wireInput
  split <;> omega

/-- **Size of the output of `compilePolicySetEncodedH`.** For every input `inp`, schema `s`, kind
    `kind`, metadata `md`, hash function `H` and bytes `b` that `compilePolicySetEncodedH inp s kind
    md H` returns, `compileSetT inp s kind` returns a set `cps`, `linkTypesSection inp s` returns
    sections `lt`, and `b` has at most
    `wMeta md + lt.length + (lt.map wSec).sum + wireInput inp + progSum cps` bytes. -/
theorem compilePolicySetEncodedH_size_le_input {inp : TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (hb : compilePolicySetEncodedH inp s kind md H = .ok b) :
    ∃ cps lt, compileSetT inp s kind = .ok cps ∧ linkTypesSection inp s = .ok lt ∧
      b.size ≤ wMeta md + lt.length + (lt.map wSec).sum + wireInput inp + progSum cps := by
  unfold compilePolicySetEncodedH at hb
  cases hcq : compileSetT inp s kind with
  | error _ => simp [hcq, Bind.bind, Except.bind] at hb
  | ok cps =>
  cases hlq : linkTypesSection inp s with
  | error _ => simp [hcq, hlq, Bind.bind, Except.bind] at hb
  | ok lt =>
  simp only [hcq, hlq, Bind.bind, Except.bind] at hb
  have hw : b.size ≤ wireMeasL md cps lt := by
    split at hb
    · exact encodePolicySet_size_le_wireMeasL (ld := cps.linksDigest) hb
    · cases hdq : Wire.linksDigestInput cps with
      | error _ => simp [hdq] at hb
      | ok y =>
        simp only [hdq] at hb
        exact encodePolicySet_size_le_wireMeasL hb
  exact ⟨cps, lt, rfl, rfl, Nat.le_trans hw (wireMeasL_le_input hcq md lt)⟩

end SzW
end CedarcProofs
