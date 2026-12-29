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
import CedarcProofs.Complete.Templates.Total
import CedarcProofs.Complete.Stage

/-!
# Completeness of the Rust `compile_set_t_i`

`compile_set_t_i_complete`: on a Rust input, schema, kind and mode related to Lean ones on which
`compileSetT` returns a set, `compile_set_t_i` returns `Ok`, when the measure `setTMeas` of the
Lean input is at most `Usize.max` and the stages that it calls are complete (`StageComplete'`).

The rejections of `compile_set_t_i` that `compileSetT` shares (a template without a slot or
without a valid link, a link that does not link or is not valid, a template block that does not
type) are excluded with the refinement lemmas of `Templates.lean`, `Template.lean`,
`TInput.lean` and `Typing.lean`: each relates the Rust result to the Lean one, and the Lean one
is a success. The other failures of the Rust code are the Rust-only limits: a `Vec` push at
`Usize.max`, and the bounds of the typing pass (`typingMeasL`) and of the stages (`StageMeas`).
`setTMeas` bounds them all.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs

/-! ### The measure -/

/-- The stage measures at the calls of one template block: `norm_merged`, the code of the full
    or decision path, and `compile_prog`, at the Lean arguments that `templateBlock` or
    `templateDecisionBlock` passes; `0` if the template does not type. -/
def blockMeas (M : StageMeas) (s : Schema) (kind : Kind) (mode : FullPath.Mode) (id : TemplateID)
    (t : Template) : Nat :=
  let envs := envsLive t s
  match kind with
  | .full =>
    let p := trueified id t
    match mergedIn p envs with
    | .ok m =>
      let pm := Normalize.normMerged p m
      max (M.normMerged p m) (max (M.fullCodeOf envs mode [pm])
        (M.prog s.ets 1 (FullPath.codeOf envs mode [pm])))
    | .error _ => 0
  | .decision =>
    let p := { trueified id t with effect := .permit }
    match mergedIn p envs with
    | .ok m =>
      let pm := Normalize.normMerged p m
      max (M.normMerged p m) (max (M.decisionCodeOf envs [pm])
        (M.prog s.ets 1 (DecisionPath.codeOf envs [pm])))
    | .error _ => 0

/-- The stage measures at the calls of the forbids program of a decision set: the code of the
    decision path and `compile_prog`, at the Lean arguments that `forbidsProg` passes. -/
def forbidsMeas (M : StageMeas) (ps : Policies) (ms : List Merged.MTypedExpr) (s : Schema) : Nat :=
  max (M.decisionCodeOf s.environments (forbidsAsPermits ps ms))
    (M.prog s.ets 1 (DecisionPath.codeOf s.environments (forbidsAsPermits ps ms)))

/-- The bound of `compile_set_t_i` on the Lean input `inp`, schema `s`, kind and mode, given the
    measures `M` of the stages. It is the maximum of: the typing measure of the static policies
    (`typingMeasL`: the number of environments and the size of each policy); the size of the
    expression of each trueified template; with templates, the length of `freshEid s` and the
    number of `slotCandidates s`; the stage measure of
    `compileTyped` on the static policies; the number of static policy heads plus the number of
    links (the header of the set); the stage measures of each template block; on `.decision`
    with templates, the stage measures of the forbids program. -/
def setTMeas (M : StageMeas) (inp : Cedarc.TInput) (s : Schema) (kind : Kind)
    (mode : FullPath.Mode) : Nat :=
  max (typingMeasL inp.statics s)
  (max (inp.templates.foldr (fun p n => max (exprMeas (trueified default p.2).toExpr) n) 0)
  (max (if inp.templates = [] then 0 else max (freshEid s).length (slotCandidates s).length)
  (match typePolicies inp.statics s with
   | .ok ms =>
     max (M.typed inp.statics ms s kind mode)
     (max (match compileTyped inp.statics ms s kind mode with
           | .ok c => c.policies.length + inp.links.length
           | .error _ => 0)
     (max (inp.templates.foldr (fun p n => max (blockMeas M s kind mode p.1 p.2) n) 0)
          (match kind with
           | .decision => if inp.templates = [] then 0 else forbidsMeas M inp.statics ms s
           | .full => 0)))
   | .error _ => 0)))

/-! ### `compileSetT` succeeds -/

/-- What the success of `compileSetT` gives. -/
theorem compileSetT_inv {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {q : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok q) :
    ∃ ms cps, typePolicies inp.statics s = .ok ms ∧ compileTyped inp.statics ms s kind mode = .ok cps ∧
      (∀ p ∈ inp.templates, hasSlot p.2 = true ∧ slotCandidatesFit p.2 s = true ∧
        hasValidLinkWith (templateInfo p.2 s) p.2 s = true) ∧
      (∃ lps, inp.linked = .ok lps) ∧
      (∀ l ∈ inp.links, ∃ x, (inp.templates.map fun (p : TemplateID × Template) =>
          (p.1, p.2, templateInfo p.2 s)).find? (·.1 == l.templateId) = some x ∧
          linkValidWith x.2.2 x.2.1 l.slotEnv s = true) ∧
      (inp.templates ≠ [] →
        (∃ ts, inp.templates.mapM (fun p => compileTemplate p.1 p.2 s kind mode) = .ok ts) ∧
        (∃ ls, inp.links.mapM (linkRow inp.templates) = .ok ls) ∧
        (kind = .decision → ∃ f, forbidsProg inp.statics ms s = .ok f)) := by
  unfold compileSetT at h
  obtain ⟨ms, hms, h1⟩ := bind_ok_ex h
  obtain ⟨cps, hcps, h2⟩ := bind_ok_ex h1
  obtain ⟨u1, hu1, h3⟩ := bind_ok_ex h2
  obtain ⟨lps, hlps, h4⟩ := bind_ok_ex h3
  obtain ⟨u2, hu2, h5⟩ := bind_ok_ex h4
  cases u1; cases u2
  refine ⟨ms, cps, hms, hcps, ?_, ⟨lps, hlps⟩, ?_, ?_⟩
  · intro p hp
    have := forM_ok_all _ _ hu1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    dsimp only at this
    split at this
    · simp at this
    · rename_i hs
      split at this
      · simp at this
      · rename_i hf
        split at this
        · rename_i hv
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hs hf; exact ⟨hs, hf, hv⟩
        · simp at this
  · intro l hl
    have := forM_ok_all _ _ hu2 l hl
    dsimp only at this
    split at this
    · rename_i x0 x1 x2 hf
      split at this
      · rename_i hv; exact ⟨_, hf, hv⟩
      · simp at this
    · simp at this
  · intro hne
    have he : inp.templates.isEmpty = false := by
      cases ht : inp.templates with
      | nil => exact absurd ht hne
      | cons _ _ => rfl
    simp only [he, Bool.false_eq_true, ↓reduceIte] at h5
    obtain ⟨ts, hts, h6⟩ := bind_ok_ex h5
    obtain ⟨ls, hls, h7⟩ := bind_ok_ex h6
    refine ⟨⟨ts, hts⟩, ⟨ls, hls⟩, ?_⟩
    intro hk
    subst hk
    obtain ⟨f, hf, -⟩ := bind_ok_ex h7
    simp only [Functor.map, Except.map] at hf
    split at hf
    · simp at hf
    · rename_i f0 hf0; exact ⟨f0, hf0⟩

/-! ### The size of a trueified template -/

open TplC in
/-- On related templates, the size `tpolMeas` of the Rust trueified template is the
    `exprMeas` of the expression of the Lean one. -/
theorem tpolMeas_eq {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t') :
    tpolMeas t = exprMeas (trueified default t').toExpr := by
  have ep := trueified_rel RStr_empty ht (trueified_eq _ t)
  obtain ⟨x, hx, ex⟩ := spec_ok_exists (policy_to_expr_size (truePol (alloc.vec.Vec.new Std.U8) t))
  rw [tpolMeas, ← ex]
  exact xsz_rel (policy_to_expr_rel ep hx)

open TplC in
/-- Under a bound on the size of the expression of each trueified Lean template, each Rust
    template fits. -/
theorem tpolMeas_le_foldr {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    (h : ts'.foldr (fun p n => max (exprMeas (trueified default p.2).toExpr) n) 0 ≤ Usize.max) :
    ∀ j (hj : j < ts.val.length), tpolMeas ts.val[j].2 ≤ Usize.max := by
  intro j hj
  have hl := hts.length_eq
  have e := forall₂_get hts j hj (by omega)
  rw [tpolMeas_eq e.2]
  exact (foldr_max_le (fun p : TemplateID × Template => exprMeas (trueified default p.2).toExpr)
    Usize.max ts').1 h _ (List.getElem_mem _)

/-! ### Template infos -/

open TplC in
theorem template_infos_live_loop_s
    (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template))
    (s : cedarc_kernel.types.Schema) (he : envCount s.acts.val ≤ Usize.max)
    (htp : ∀ j (hj : j < ts.val.length), tpolMeas ts.val[j].2 ≤ Usize.max) :
    ∀ infos lives (i : Usize), infos.val.length ≤ i.val → lives.val.length ≤ i.val →
      cedarc_kernel.authorizer.template_infos_live_loop ts s infos lives i ⦃ _ => True ⦄ := by
  have hl := vec_len_le ts
  intro infos lives i h1 h2
  induction hm : ts.val.length - i.val generalizing infos lives i with
  | zero =>
    rw [cedarc_kernel.authorizer.template_infos_live_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [cedarc_kernel.authorizer.template_infos_live_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    have hlt' : i.val < ts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ts i hlt', Std.bind_ok]
    simp only [Std.uncurry]
    obtain ⟨⟨info, live⟩, hti, -⟩ := spec_ok_exists (template_info_live_s ts.val[i.val].2 s he (htp _ hlt'))
    obtain ⟨o1, ho1, eo1⟩ := push_ok infos info (by omega)
    obtain ⟨o2, ho2, eo2⟩ := push_ok lives live (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [hti, Std.bind_ok, Std.uncurry_apply_pair, ho1, ho2, hi1]
    exact ih o1 o2 i1 (by rw [eo1]; simp; omega) (by rw [eo2]; simp; omega) (by omega)

/-! ### `check_templates` and `check_links` -/

namespace SzT

theorem eraseDupsBy_length_le {α : Type} (r : α → α → Bool) :
    ∀ (l : List α), (l.eraseDupsBy r).length ≤ l.length
  | [] => by simp
  | a :: l => by
    rw [List.eraseDupsBy_cons]
    have := eraseDupsBy_length_le r (l.filter fun b => r b a = false)
    have := List.length_filter_le (fun b => decide (r b a = false)) l
    simp only [List.length_cons]; omega
termination_by l => l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end SzT

open SzT in
/-- For every schema `s`, the number of `typeCandidates s` is at most the number of
    `slotCandidates s`: `typeCandidates` filters `slotCandidates` and removes duplicates. -/
theorem typeCandidates_length_le (s : Schema) :
    (typeCandidates s).length ≤ (slotCandidates s).length := by
  unfold typeCandidates
  exact Nat.le_trans (eraseDupsBy_length_le _ _) (List.length_filter_le _ _)

/-- For every template `t`, schema `s` and list of uids `cs` with at most as many uids as
    `slotCandidates s`: if `slotCandidatesFit t s` holds and `slotCandidates s` has at most
    `Usize.max` uids, then `candidateEnvs t cs` has at most `Usize.max` slot environments. With
    two slots there are at most `65535 * 65535 < 2^32 - 1` of them, otherwise at most
    `max 1 cs.length`. -/
theorem candidateEnvs_length_usize {t : Template} {s : Schema} {cs : List EntityUID}
    (hcs : cs.length ≤ (slotCandidates s).length) (hfit : slotCandidatesFit t s = true)
    (hc : (slotCandidates s).length ≤ Usize.max) : (candidateEnvs t cs).length ≤ Usize.max := by
  have hu : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  obtain ⟨e, ⟨ps⟩, a, ⟨rs⟩, c⟩ := t
  simp only [slotCandidatesFit, slotCandidatesMax, slotIds, candidateEnvs] at hfit ⊢
  rcases hp : scopeSlot ps with _ | x <;> rcases hr : scopeSlot rs with _ | y <;>
    simp [hp, hr, List.length_flatMap, List.map_const', List.sum_replicate] at hfit ⊢ <;> try omega
  have hf : (slotCandidates s).length ≤ 65535 := of_decide_eq_true hfit
  have := Nat.mul_le_mul (hcs.trans hf) (hcs.trans hf)
  omega

open TplC in
/-- `check_templates` returns `Ok` when every Lean template has a slot, fits the limit on the
    slot candidates and has a valid link. -/
theorem check_templates_complete
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s'))
    (hf : ts' ≠ [] → (freshEid s').length ≤ Usize.max)
    (hc : ts' ≠ [] → (slotCandidates s').length ≤ Usize.max)
    (htp : ∀ j (hj : j < ts.val.length), tpolMeas ts.val[j].2 ≤ Usize.max)
    (hL : ∀ p ∈ ts', hasSlot p.2 = true ∧ slotCandidatesFit p.2 s' = true ∧
      hasValidLinkWith (templateInfo p.2 s') p.2 s' = true) :
    cedarc_kernel.authorizer.check_templates ts infos s = ok (.Ok ()) := by
  have hlen := hts.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  have hl := vec_len_le ts
  suffices ∀ i : Usize, cedarc_kernel.authorizer.check_templates_loop ts infos s i = ok (.Ok ()) from this _
  intro i
  induction hm : ts.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.authorizer.check_templates_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [cedarc_kernel.authorizer.check_templates_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    have hlt' : i.val < ts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    have hj : i < alloc.vec.Vec.len infos := by rw [usize_lt_len]; omega
    have hj' : i.val < infos.val.length := by omega
    have hil : i.val < ts'.length := by omega
    have hne : ts' ≠ [] := by intro e; rw [e] at hil; simp at hil
    simp only [hlt, hj, ↓reduceIte]
    rw [index_ok ts i hlt', Std.bind_ok]
    simp only [Std.uncurry]
    have ec := forall₂_get hts i.val hlt' hil
    obtain ⟨b, hb, -⟩ := spec_ok_exists (has_slot_s ts.val[i.val].2)
    have eb := has_slot_rel ec.2 hb
    have hLi := hL _ (List.getElem_mem hil)
    rw [hb, Std.bind_ok, eb, hLi.1]
    simp only [↓reduceIte]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (too_many_candidates_s ts.val[i.val].2 hs (hf hne) (hc hne))
    have eo := too_many_candidates_rel ec.2 hs ho
    rw [hLi.2.1] at eo
    rcases o with _ | n
    swap
    · simp at eo
    rw [ho, Std.bind_ok]
    dsimp only
    rw [index_ok infos i hj', Std.bind_ok]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists
      (has_valid_link_with_s infos.val[i.val] ec.2 hs (hf hne) (hc hne)
        (candidateEnvs_length_usize (Nat.le_refl _) hLi.2.1 (hc hne)) (htp _ hlt'))
    have ei := forall₂_get hinf i.val hj' (by simpa using hil)
    rw [List.getElem_map] at ei
    have eb1 := has_valid_link_with_rel ei ec.2 hs hb1
    rw [hb1, Std.bind_ok, eb1, hLi.2.2]
    simp only [↓reduceIte]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hi1, Std.bind_ok]
    exact ih i1 (by omega)

open TplC in
/-- `check_links` returns `Ok` when the template of every Lean link is found and the link is
    valid. -/
theorem check_links_complete
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s'))
    (htp : ∀ j (hj : j < ts.val.length), tpolMeas ts.val[j].2 ≤ Usize.max)
    (hL : ∀ l ∈ ls', ∃ k, ts'.findIdx? (·.1 == l.templateId) = some k ∧ ∃ hk : k < ts'.length,
      linkValidWith (templateInfo ts'[k].2 s') ts'[k].2 l.slotEnv s' = true) :
    cedarc_kernel.authorizer.check_links ts infos ls s = ok (.Ok ()) := by
  have hlen := hts.length_eq
  have hll := hls.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  have hl := vec_len_le ls
  suffices ∀ j : Usize, cedarc_kernel.authorizer.check_links_loop ts infos ls s j = ok (.Ok ()) from
    this _
  intro j
  induction hm : ls.val.length - j.val generalizing j with
  | zero =>
    rw [cedarc_kernel.authorizer.check_links_loop.eq_1]
    have : ¬ j < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    rw [cedarc_kernel.authorizer.check_links_loop.eq_1]
    have hlt : j < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    have hlt' : j.val < ls.val.length := by rw [usize_lt_len] at hlt; exact hlt
    have hjl : j.val < ls'.length := by omega
    simp only [hlt, ↓reduceIte]
    rw [index_ok ls j hlt', Std.bind_ok]
    have el := forall₂_get hls j.val hlt' hjl
    obtain ⟨o, ho, -⟩ := spec_ok_exists (find_template_idx_loop_s ts ls.val[j.val].template_id 0#usize)
    have ef := find_template_idx_rel hts el.2.1 ho
    obtain ⟨k, hk, hkl, hv⟩ := hL _ (List.getElem_mem hjl)
    rw [hk] at ef
    rcases o with _ | k0
    · simp at ef
    simp only [Option.map_some, Option.some.injEq] at ef
    subst ef
    simp only [cedarc_kernel.authorizer.find_template_idx, ho, Std.bind_ok]
    have hk1 : k0 < alloc.vec.Vec.len infos := by rw [usize_lt_len]; omega
    have hk1' : k0.val < infos.val.length := by omega
    have hk2 : k0.val < ts.val.length := by omega
    simp only [hk1, ↓reduceIte]
    rw [index_ok infos k0 hk1', Std.bind_ok, index_ok ts k0 hk2, Std.bind_ok]
    simp only [Std.uncurry]
    have ec := forall₂_get hts k0.val hk2 hkl
    have ei := forall₂_get hinf k0.val hk1' (by simpa using hkl)
    rw [List.getElem_map] at ei
    obtain ⟨b, hb, -⟩ := spec_ok_exists
      (link_valid_with_s infos.val[k0.val] ts.val[k0.val].2 ls.val[j.val].slot_env s (htp _ hk2))
    have eb := link_valid_with_rel ei ec.2 el.2.2 hs hb
    rw [hb, Std.bind_ok, eb, hv]
    simp only [↓reduceIte]
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
    rw [hj1, Std.bind_ok]
    exact ih j1 (by omega)

/-! ### Template blocks -/

theorem merged_in_s (i : Usize) (p : cedarc_kernel.types.Policy)
    (envs : alloc.vec.Vec cedarc_kernel.types.Env) (h : polMeas p ≤ Usize.max) :
    cedarc_kernel.typing.merged_in i p envs ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.typing.merged_in
  obtain ⟨⟨m, rs⟩, hw, -⟩ := spec_ok_exists (type_all_in_spec p envs h)
  simp only [hw, Std.bind_ok, Std.uncurry_apply_pair]
  exact merged_in_loop_spec i m rs _ 0#usize rfl (by simp)

theorem le_of_max_le_left' {a b c : Nat} (h : max a b ≤ c) : a ≤ c := le_trans (le_max_left _ _) h
theorem le_of_max_le_right' {a b c : Nat} (h : max a b ≤ c) : b ≤ c := le_trans (le_max_right _ _) h

/-- The block of a template on the full path, after `merged_in`: `norm_merged`, the full path and
    `compile_prog` succeed when their Lean counterparts do and the stage measures fit. -/
theorem block_after_merged_complete (M : StageMeas) (hM : StageComplete' M)
    {p : cedarc_kernel.types.Policy} {p' : Policy} (ep : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (em : RMExpr m m')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (code : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr) →
      Std.Result (core.result.Result cedarc_kernel.ir.Code cedarc_kernel.err.CompileErr))
    (code' : List (Policy × Merged.MTypedExpr) → Code) (codeM : List (Policy × Merged.MTypedExpr) → Nat)
    (hcode : ∀ {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)},
      List.Forall₂ RPM ps.val [Normalize.normMerged p' m'] →
      codeM [Normalize.normMerged p' m'] ≤ Usize.max →
      ∃ c, code ps = ok (core.result.Result.Ok c) ∧ RCode c (code' [Normalize.normMerged p' m']))
    (hL : ∃ q, compileProg s'.ets 1 (code' [Normalize.normMerged p' m']) = .ok q)
    (hfit : max (M.normMerged p' m') (max (codeM [Normalize.normMerged p' m'])
        (M.prog s'.ets 1 (code' [Normalize.normMerged p' m']))) ≤ Usize.max) :
    ∃ r, (do
      let r1 ← cedarc_kernel.normalize.norm_merged p m
      match r1 with
      | core.result.Result.Ok p1 =>
        let (q, m1) := p1
        let v ← cedarc_kernel.authorizer.one_pm q m1
        let r2 ← code v
        let r3 ← cedarc_kernel.authorizer.block_prog s.ets r2
        match r3 with
        | core.result.Result.Ok prog => ok (core.result.Result.Ok prog)
        | core.result.Result.Err r4 =>
          ok (core.result.Result.Err (cedarc_kernel.err.SetTErr.Compile r4))
      | core.result.Result.Err r2 =>
        ok (core.result.Result.Err (cedarc_kernel.err.SetTErr.Compile r2))) = ok (.Ok r) := by
  obtain ⟨⟨q, m1⟩, hn⟩ := hM.2.2.2.1 ep em (le_of_max_le_left' hfit)
  have en := norm_merged_rel ep em hn
  rw [hn, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  obtain ⟨v, hv, -⟩ := push_ok (alloc.vec.Vec.new (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr))
    (q, m1) (by simp; scalar_tac)
  have ev := one_pm_rel en.1 en.2 hv
  simp only [Prod.mk.eta] at ev
  obtain ⟨c, hc, ec⟩ := hcode ev (le_of_max_le_left' (le_of_max_le_right' hfit))
  obtain ⟨prog, hprog⟩ := hM.2.2.2.2 hs.1 ec 1#usize hL (le_of_max_le_right' (le_of_max_le_right' hfit))
  refine ⟨prog, ?_⟩
  simp only [cedarc_kernel.authorizer.one_pm, hv, Std.bind_ok, hc, cedarc_kernel.authorizer.block_prog,
    hprog]

open TplC in
/-- `template_block_with` returns `Ok` when `templateBlock` succeeds and the stage measures of
    the block fit. -/
theorem template_block_with_complete (M : StageMeas) (hM : StageComplete' M) {i : Usize}
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (mode : cedarc_kernel.full_path.Mode) (htp : tpolMeas t ≤ Usize.max)
    (hL : ∃ q, templateBlock id' t' s' (absMode mode) = .ok q)
    (hfit : blockMeas M s' .full (absMode mode) id' t' ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.template_block_with i id t envs s mode = ok (.Ok r) := by
  obtain ⟨q, hq⟩ := hL
  unfold templateBlock at hq
  obtain ⟨m', hm', hq⟩ := bind_ok_ex hq
  unfold cedarc_kernel.authorizer.template_block_with
  rw [trueified_eq, Std.bind_ok]
  have ep := trueified_rel hid ht (trueified_eq id t)
  obtain ⟨r, hr, -⟩ := spec_ok_exists (merged_in_s i (truePol id t) envs (by rw [polMeas_truePol]; exact htp))
  have em := merged_in_rel ep ee hr
  rw [hm'] at em
  rcases r with m | e
  · simp only [RExc] at em
    rw [hr, Std.bind_ok]
    simp only [blockMeas, hm'] at hfit
    exact block_after_merged_complete M hM ep em hs (cedarc_kernel.full_path.code_of envs mode)
      (FullPath.codeOf (envsLive t' s') (absMode mode)) (M.fullCodeOf (envsLive t' s') (absMode mode))
      (fun hp hb => by
        obtain ⟨c, hc⟩ := hM.2.1 ee mode hp hb
        exact ⟨c, hc, full_path_code_of_rel ee mode hp hc⟩) ⟨q, hq⟩ hfit
  · simp [RExc] at em

open TplC in
/-- `template_decision_block_with` returns `Ok` when `templateDecisionBlock` succeeds and the
    stage measures of the block fit. -/
theorem template_decision_block_with_complete (M : StageMeas) (hM : StageComplete' M) {i : Usize}
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (htp : tpolMeas t ≤ Usize.max)
    (hL : ∃ q, templateDecisionBlock id' t' s' = .ok q) (mode' : FullPath.Mode)
    (hfit : blockMeas M s' .decision mode' id' t' ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.template_decision_block_with i id t envs s = ok (.Ok r) := by
  obtain ⟨q, hq⟩ := hL
  unfold templateDecisionBlock at hq
  obtain ⟨m', hm', hq⟩ := bind_ok_ex hq
  unfold cedarc_kernel.authorizer.template_decision_block_with
  rw [trueified_eq, Std.bind_ok]
  have ep0 := trueified_rel hid ht (trueified_eq id t)
  have ep : RPolicy { truePol id t with effect := .Permit } { trueified id' t' with effect := .permit } :=
    ⟨ep0.1, rfl, ep0.2.2⟩
  obtain ⟨r, hr, -⟩ := spec_ok_exists (merged_in_s i { truePol id t with effect := .Permit } envs
    (by rw [polMeas_permit, polMeas_truePol]; exact htp))
  have em := merged_in_rel ep ee hr
  rw [hm'] at em
  rcases r with m | e
  · simp only [RExc] at em
    rw [hr, Std.bind_ok]
    simp only [blockMeas, hm'] at hfit
    exact block_after_merged_complete M hM ep em hs (cedarc_kernel.decision_path.code_of envs)
      (DecisionPath.codeOf (envsLive t' s')) (M.decisionCodeOf (envsLive t' s'))
      (fun hp hb => by
        obtain ⟨c, hc⟩ := hM.2.2.1 ee hp (templateDecisionBlock_compilable hm') hb
        exact ⟨c, hc, decision_path_code_of_rel ee hp hc⟩) ⟨q, hq⟩ hfit
  · simp [RExc] at em

theorem mapM_ok_mem {α β : Type} (f : α → Except String β) :
    ∀ (l : List α) (ys : List β), l.mapM f = .ok ys → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, x, hx => by cases hx
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h1⟩ := bind_ok_ex h
    obtain ⟨zs, hzs, -⟩ := bind_ok_ex h1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact mapM_ok_mem f l zs hzs x hx

theorem foldr_max_mem {α : Type} (g : α → Nat) {B : Nat} {l : List α}
    (h : l.foldr (fun p n => max (g p) n) 0 ≤ B) : ∀ x ∈ l, g x ≤ B :=
  (foldr_max_le g B l).1 h

@[local step] theorem slot_test_of_s (st : cedarc_kernel.tinput.ScopeTemplate) :
    cedarc_kernel.authorizer.slot_test_of st ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.authorizer.slot_test_of
  rcases st with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;> simp

open TplC in
/-- `compile_template_with` returns `Ok` when `compileTemplate` succeeds and the stage measures of
    the block fit. -/
theorem compile_template_with_complete (M : StageMeas) (hM : StageComplete' M) {i : Usize}
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode)
    (htp : tpolMeas t ≤ Usize.max)
    (hL : ∃ q, compileTemplate id' t' s' (absProgKind kind) (absMode mode) = .ok q)
    (hfit : blockMeas M s' (absProgKind kind) (absMode mode) id' t' ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.compile_template_with i id t envs s kind mode = ok (.Ok r) := by
  obtain ⟨q, hq⟩ := hL
  unfold compileTemplate at hq
  unfold cedarc_kernel.authorizer.compile_template_with
  obtain ⟨st, hst, -⟩ := spec_ok_exists (slot_test_of_s t.principal_scope)
  obtain ⟨st1, hst1, -⟩ := spec_ok_exists (slot_test_of_s t.resource_scope)
  cases kind with
  | Full =>
    simp only [absProgKind] at hq
    obtain ⟨prog', hp', -⟩ := bind_ok_ex hq
    obtain ⟨r, hr⟩ := template_block_with_complete M hM (i := i) hid ht hs ee mode htp ⟨_, hp'⟩ hfit
    exact ⟨_, by simp [hr, clone_bytes_total, clone_effect_total, hst, hst1]; rfl⟩
  | Decision =>
    simp only [absProgKind] at hq
    obtain ⟨prog', hp', -⟩ := bind_ok_ex hq
    obtain ⟨r, hr⟩ := template_decision_block_with_complete M hM (i := i) hid ht hs ee htp ⟨_, hp'⟩
      _ hfit
    exact ⟨_, by simp [hr, clone_bytes_total, clone_effect_total, hst, hst1]; rfl⟩

open TplC in
/-- `compile_templates_with` returns `Ok` when every `compileTemplate` succeeds and the stage
    measures of every block fit. -/
theorem compile_templates_with_complete (M : StageMeas) (hM : StageComplete' M)
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {lives : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Env)} (hl : RLives lives ts' s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode)
    (htp : ∀ j (hj : j < ts.val.length), tpolMeas ts.val[j].2 ≤ Usize.max)
    (hL : ∃ ys, ts'.mapM (fun p => compileTemplate p.1 p.2 s' (absProgKind kind) (absMode mode)) = .ok ys)
    (hfit : ts'.foldr (fun p n => max (blockMeas M s' (absProgKind kind) (absMode mode) p.1 p.2) n) 0
      ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.compile_templates_with ts lives s kind mode = ok (.Ok r) := by
  have hlen := hts.length_eq
  have hll : lives.val.length = ts'.length := by simpa using hl.length_eq
  have hlv := vec_len_le ts
  obtain ⟨ys, hys⟩ := hL
  have hok := mapM_ok_mem _ _ _ hys
  have hfm := foldr_max_mem _ hfit
  suffices ∀ out (i : Usize), out.val.length ≤ i.val →
      ∃ r, cedarc_kernel.authorizer.compile_templates_with_loop ts lives s kind mode out i =
        ok (.Ok r) from this _ 0#usize (by simp)
  intro out i ho
  induction hm : ts.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.authorizer.compile_templates_with_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [cedarc_kernel.authorizer.compile_templates_with_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
    have hlt' : i.val < ts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    have hj : i < alloc.vec.Vec.len lives := by rw [usize_lt_len]; omega
    have hj' : i.val < lives.val.length := by omega
    have hil : i.val < ts'.length := by omega
    simp only [hlt, hj, ↓reduceIte]
    rw [index_ok ts i hlt', Std.bind_ok]
    simp only [Std.uncurry]
    rw [index_ok lives i hj', Std.bind_ok]
    have ec := forall₂_get hts i.val hlt' hil
    have el := forall₂_get hl i.val hj' (by simpa using hil)
    simp only [List.getElem_map] at el
    obtain ⟨r0, hr0⟩ := compile_template_with_complete M hM (i := i) ec.1 ec.2 hs el kind mode
      (htp _ hlt') (hok _ (List.getElem_mem hil)) (hfm _ (List.getElem_mem hil))
    obtain ⟨o1, ho1, eo1⟩ := push_ok out r0 (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hr0, Std.bind_ok]
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)

/-! ### Link rows, the forbids program and the header -/

theorem mapM_ok_length {α β : Type} (f : α → Except String β) :
    ∀ (l : List α) (ys : List β), l.mapM f = .ok ys → ys.length = l.length
  | [], ys, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h1⟩ := bind_ok_ex h
    obtain ⟨zs, hzs, h2⟩ := bind_ok_ex h1
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    simp [mapM_ok_length f l zs hzs]

open TplC in
/-- `link_rows` returns `Ok` when every `linkRow` of the Lean links succeeds. -/
theorem link_rows_complete
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls') {lr : List PLink} (hL : ls'.mapM (linkRow ts') = .ok lr) :
    ∃ r, cedarc_kernel.authorizer.link_rows ts ls = ok (.Ok r) ∧ List.Forall₂ RPLink r.val lr := by
  obtain ⟨r, hr, -⟩ := spec_ok_exists (link_rows_loop_s ts ls (alloc.vec.Vec.new _) 0#usize (by simp))
  have e := link_rows_rel hts hls hr
  rw [hL] at e
  rcases r with v | x
  · exact ⟨v, hr, e⟩
  · simp [RExc] at e

open TplC in
/-- `forbids_prog` returns `Ok` when `forbidsProg` succeeds and the stage measures of the forbids
    program fit. -/
theorem forbids_prog_complete (M : StageMeas) (hM : StageComplete' M)
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hT : List.Forall₂ (fun p m => mergedIn p s'.environments = .ok m) ps' ms')
    (he : envCount s.acts.val ≤ Usize.max) (hL : ∃ f, forbidsProg ps' ms' s' = .ok f)
    (hfit : forbidsMeas M ps' ms' s' ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.forbids_prog ps ms s = ok (.Ok r) := by
  unfold cedarc_kernel.authorizer.forbids_prog
  obtain ⟨v, hv, -⟩ := spec_ok_exists (environments_total s he)
  have ee := environments_rel hs hv
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (forbids_as_permits_loop_s ps ms (alloc.vec.Vec.new _) 0#usize
    (by simp))
  have ev := forbids_as_permits_rel hp hm hv1
  obtain ⟨c, hc⟩ := hM.2.2.1 ee ev (forbidsProg_compilable hT) (le_of_max_le_left' hfit)
  have ec := decision_path_code_of_rel ee ev hc
  obtain ⟨f, hf⟩ := hL
  obtain ⟨prog, hprog⟩ := hM.2.2.2.2 hs.1 ec 1#usize ⟨f, hf⟩ (le_of_max_le_right' hfit)
  exact ⟨prog, by simp [hv, cedarc_kernel.authorizer.forbids_as_permits, hv1, hc,
    cedarc_kernel.authorizer.block_prog, hprog]⟩

theorem findIdx_of_find_map {ts' : List (TemplateID × Template)} {s' : Schema}
    {l : TemplateLinkedPolicy}
    (h : ∃ x, (ts'.map fun (p : TemplateID × Template) => (p.1, p.2, templateInfo p.2 s')).find?
        (·.1 == l.templateId) = some x ∧ linkValidWith x.2.2 x.2.1 l.slotEnv s' = true) :
    ∃ k, ts'.findIdx? (·.1 == l.templateId) = some k ∧ ∃ hk : k < ts'.length,
      linkValidWith (templateInfo ts'[k].2 s') ts'[k].2 l.slotEnv s' = true := by
  obtain ⟨x, hx, hv⟩ := h
  rw [List.find?_map] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hpy, i, hi, hiy, hmin⟩ := List.find?_eq_some_iff_getElem.mp hy
  refine ⟨i, List.findIdx?_eq_some_iff_getElem.mpr ⟨hi, ?_, ?_⟩, hi, ?_⟩
  · rw [hiy]; exact hpy
  · intro j hj; have := hmin j hj; simpa using this
  · rw [hiy]; exact hv

/-! ### `compile_set_t_i` -/

open TplC in
/-- **Completeness of the Rust `compile_set_t_i`.** Let the Rust input `inp` and schema `s` be
    related to the Lean `inp'` and `s'`, and let the stages measured by `M` be complete. If
    `compileSetT inp' s' kind mode` returns a set and `setTMeas M inp' s' kind mode` is at most
    `Usize.max`, then `compile_set_t_i inp s kind mode` returns `Ok`. -/
theorem compile_set_t_i_complete (M : StageMeas) (hM : StageComplete' M)
    {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput} (hi : RTInput inp inp')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode)
    (hL : ∃ q, compileSetT inp' s' (absProgKind kind) (absMode mode) = .ok q)
    (hfit : setTMeas M inp' s' (absProgKind kind) (absMode mode) ≤ Usize.max) :
    ∃ r, cedarc_kernel.authorizer.compile_set_t_i inp s kind mode = ok (.Ok r) := by
  obtain ⟨hst, hts, hls⟩ := hi
  have hlen := hts.length_eq
  obtain ⟨q, hq⟩ := hL
  obtain ⟨ms', cps', hms, hcps, hslots, ⟨lps, hlps⟩, hlinks, hne⟩ := compileSetT_inv hq
  unfold setTMeas at hfit
  rw [hms] at hfit
  simp only [hcps] at hfit
  have h1 := le_of_max_le_left' hfit
  have h2 := le_of_max_le_left' (le_of_max_le_right' hfit)
  have h3 := le_of_max_le_left' (le_of_max_le_right' (le_of_max_le_right' hfit))
  have h4 := le_of_max_le_right' (le_of_max_le_right' (le_of_max_le_right' hfit))
  have he : envCount s.acts.val ≤ Usize.max := by
    rw [envCount_eq hs]; exact le_of_max_le_left' h1
  have htp := tpolMeas_le_foldr hts h2
  have hf : inp'.templates ≠ [] → (freshEid s').length ≤ Usize.max := by
    intro h; simp only [h, ↓reduceIte] at h3; exact le_of_max_le_left' h3
  have hc : inp'.templates ≠ [] → (slotCandidates s').length ≤ Usize.max := by
    intro h; simp only [h, ↓reduceIte] at h3; exact le_of_max_le_right' h3
  -- The typing of the static policies.
  obtain ⟨ms, hms_r, et⟩ := type_policies_complete hst hs h1 hms
  unfold cedarc_kernel.authorizer.compile_set_t_i
  rw [hms_r, Std.bind_ok]
  simp only
  -- The static policies.
  have hT := (Cedarc.Proof.typePolicies_inv hms).2.2
  obtain ⟨cps, hcps_r⟩ := hM.1 hst et hs hT kind mode ⟨cps', hcps⟩ (le_of_max_le_left' h4)
  obtain ⟨q1, hq1, ecps⟩ := compile_typed_rel hst et hs kind mode hcps_r
  rw [hcps] at hq1
  simp only [Except.ok.injEq] at hq1
  subst hq1
  have hk : cedarc_kernel.authorizer.clone_kind kind = ok kind := by
    cases kind <;> rfl
  -- The templates.
  obtain ⟨⟨infos, lives⟩, hinfos, -⟩ := spec_ok_exists
    (template_infos_live_loop_s inp.templates s he htp (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      0#usize (by simp) (by simp))
  obtain ⟨einf, elive⟩ := template_infos_live_rel hts hs hinfos
  have hct := check_templates_complete hts hs einf hf hc htp hslots
  obtain ⟨r3, hr3, -⟩ := spec_ok_exists (tinput_linked_s inp)
  have elk := tinput_linked_rel ⟨hst, hts, hls⟩ hr3
  rw [hlps] at elk
  rcases r3 with pols | e3
  swap
  · simp [RExc] at elk
  have hcl := check_links_complete hts hls hs einf htp (fun l hl => findIdx_of_find_map (hlinks l hl))
  -- The case without templates.
  by_cases h0 : inp.templates.val.length = 0
  · have h0' : alloc.vec.Vec.len inp.templates = 0#usize := by
      apply (UScalar.eq_equiv _ _).mpr; simp [alloc.vec.Vec.len, h0]
    refine ⟨(cps, infos), ?_⟩
    simp only [h0', ↓reduceIte, hk, Std.bind_ok, Std.uncurry_apply_pair, hcps_r]
    rw [show cedarc_kernel.authorizer.template_infos_live inp.templates s = ok (infos, lives) from hinfos,
      Std.bind_ok, Std.uncurry_apply_pair, hct, Std.bind_ok]
    simp only [hr3, Std.bind_ok, hcl]
  · have h0' : ¬ alloc.vec.Vec.len inp.templates = 0#usize := by
      intro e; apply h0; have := congrArg UScalar.val e; simpa [alloc.vec.Vec.len] using this
    have hne' : inp'.templates ≠ [] := by
      intro e; apply h0; rw [hlen, e]; rfl
    obtain ⟨⟨ys, hys⟩, ⟨lr, hlr⟩, hforb⟩ := hne hne'
    have h5 := le_of_max_le_right' h4
    have h6 := le_of_max_le_left' h5
    have h7 := le_of_max_le_left' (le_of_max_le_right' h5)
    have h8 := le_of_max_le_right' (le_of_max_le_right' h5)
    obtain ⟨tps, htps⟩ := compile_templates_with_complete M hM hts hs elive kind mode htp ⟨ys, hys⟩ h7
    obtain ⟨lrs, hlrs, elrs⟩ := link_rows_complete hts hls hlr
    obtain ⟨f, hf⟩ : ∃ f, cedarc_kernel.authorizer.forbids_of kind inp.statics ms s = ok (.Ok f) := by
      cases kind with
      | Full => exact ⟨none, rfl⟩
      | Decision =>
        have h8' : forbidsMeas M inp'.statics ms' s' ≤ Usize.max := by
          simpa only [absProgKind, hne', ↓reduceIte] using h8
        obtain ⟨fp, hfp⟩ := forbids_prog_complete M hM hst et hs hT he (hforb rfl) h8'
        exact ⟨some fp, by simp [cedarc_kernel.authorizer.forbids_of, hfp]⟩
    have hpl : cps.policies.val.length = cps'.policies.length := ecps.2.2.1.length_eq
    have hll : lrs.val.length = inp'.links.length := by
      rw [elrs.length_eq]; exact mapM_ok_length _ _ _ hlr
    obtain ⟨pols1, hpols1, -⟩ := spec_ok_exists
      (link_heads_loop_s lrs tps cps.policies 0#usize (by simp) (by simp; omega))
    refine ⟨({ cps with policies := pols1, templates := tps, links := lrs, forbids := f }, infos), ?_⟩
    simp only [h0', ↓reduceIte, hk, Std.bind_ok, Std.uncurry_apply_pair, clone_mexprs_eq, hcps_r]
    rw [show cedarc_kernel.authorizer.template_infos_live inp.templates s = ok (infos, lives) from hinfos,
      Std.bind_ok, Std.uncurry_apply_pair, hct, Std.bind_ok]
    simp only [hr3, Std.bind_ok, hcl, htps, hlrs, hf]
    rw [show cedarc_kernel.authorizer.link_heads cps.policies lrs tps = ok pols1 from hpols1, Std.bind_ok]

end CedarcProofs
