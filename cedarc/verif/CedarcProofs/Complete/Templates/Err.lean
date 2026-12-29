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
import CedarcProofs.Complete.Templates.Set

/-!
# The rejections of `compile_set_t_i` that `compileSetT` shares

`compile_set_t_i_err_rel`: on related inputs, if `compile_set_t_i` returns an error that is not
a `Compile` error, then `compileSetT` returns an error. No size hypothesis: the Rust code has
returned, so every function it called has returned, and the refinement lemmas apply to each
result. The `Compile` errors are the Rust-only limits of the stages (for example
`CompileErr::Overflow`); `compile_set_t_i_complete` excludes them under its size hypotheses.

`check_templates_err_rel` and `check_links_err_rel` are the error cases of `check_templates_rel`
and `check_links_rel` (`Templates.lean`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc

namespace CedarcProofs

/-- If `check_templates` returns `Err`, some Lean template has no slot, does not fit the limit on
    the slot candidates, or has no valid link. -/
theorem check_templates_err_rel
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s')) {e}
    (h : cedarc_kernel.authorizer.check_templates ts infos s = ok (.Err e)) :
    ∃ p ∈ ts', ¬ (hasSlot p.2 = true ∧ slotCandidatesFit p.2 s' = true ∧
      hasValidLinkWith (templateInfo p.2 s') p.2 s' = true) := by
  have hlen := hts.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  by_contra hc0
  have hc : ∀ p ∈ ts', hasSlot p.2 = true ∧ slotCandidatesFit p.2 s' = true ∧
      hasValidLinkWith (templateInfo p.2 s') p.2 s' = true :=
    fun p hp => by by_contra hn; exact hc0 ⟨p, hp, hn⟩
  suffices ∀ (i : Usize) r, cedarc_kernel.authorizer.check_templates_loop ts infos s i = ok r →
      r = .Ok () by
    have := this _ _ h; simp at this
  intro i r h
  induction hm : ts.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.authorizer.check_templates_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; exact h.symm
  | succ k ih =>
    rw [cedarc_kernel.authorizer.check_templates_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      dsimp only at h
      split at h
      · rename_i hj; rw [usize_lt_len] at hj
        obtain ⟨⟨v, t⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hx⟩ := index_eq_ok hx
        have hil : i.val < ts'.length := by omega
        have ec := forall₂_get hts i.val hi hil
        rw [← hx] at ec
        have eb := has_slot_rel ec.2 hb
        have hp := hc _ (List.getElem_mem hil)
        rw [hp.1] at eb
        subst eb
        simp only [↓reduceIte] at h2
        obtain ⟨o, ho, h2⟩ := bind_eq_ok h2
        have eo := too_many_candidates_rel ec.2 hs ho
        rw [hp.2.1] at eo
        rcases o with _ | n
        swap
        · simp at eo
        dsimp only at h2
        obtain ⟨ti, hti, h3⟩ := bind_eq_ok h2
        obtain ⟨b1, hb1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, hti⟩ := index_eq_ok hti
        have ei := forall₂_get hinf i.val hj (by simpa using hil)
        rw [← hti, List.getElem_map] at ei
        have eb1 := has_valid_link_with_rel ei ec.2 hs hb1
        rw [hp.2.2] at eb1
        subst eb1
        simp only [↓reduceIte] at h4
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        exact ih i1 h5 (by have := add1_eq_ok hi1; omega)
      · simp only [Result.ok.injEq] at h; exact h.symm
    · simp only [Result.ok.injEq] at h; exact h.symm

/-- If `check_links` returns `Err`, the template of some Lean link is not found or the link is
    not valid. -/
theorem check_links_err_rel
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s')) {e}
    (h : cedarc_kernel.authorizer.check_links ts infos ls s = ok (.Err e)) :
    ∃ l ∈ ls', ¬ ∃ k, ts'.findIdx? (·.1 == l.templateId) = some k ∧ ∃ hk : k < ts'.length,
      linkValidWith (templateInfo ts'[k].2 s') ts'[k].2 l.slotEnv s' = true := by
  have hlen := hts.length_eq
  have hll := hls.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  by_contra hc0
  have hc : ∀ l ∈ ls', ∃ k, ts'.findIdx? (·.1 == l.templateId) = some k ∧ ∃ hk : k < ts'.length,
      linkValidWith (templateInfo ts'[k].2 s') ts'[k].2 l.slotEnv s' = true :=
    fun l hl => by by_contra hn; exact hc0 ⟨l, hl, hn⟩
  suffices ∀ (j : Usize) r, cedarc_kernel.authorizer.check_links_loop ts infos ls s j = ok r →
      r = .Ok () by
    have := this _ _ h; simp at this
  intro j r h
  induction hm : ls.val.length - j.val generalizing j with
  | zero =>
    rw [cedarc_kernel.authorizer.check_links_loop.eq_1] at h
    split at h
    · rename_i hj; rw [usize_lt_len] at hj; omega
    · simp only [Result.ok.injEq] at h; exact h.symm
  | succ n ih =>
    rw [cedarc_kernel.authorizer.check_links_loop.eq_1] at h
    split at h
    · rename_i hj; rw [usize_lt_len] at hj
      obtain ⟨tlp, htlp, h1⟩ := bind_eq_ok h
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok htlp
      have hjl : j.val < ls'.length := by omega
      have el := forall₂_get hls j.val hj hjl
      have ef := find_template_idx_rel hts el.2.1 ho
      obtain ⟨k, hk, hkl, hv⟩ := hc _ (List.getElem_mem hjl)
      rw [hk] at ef
      rcases o with _ | k0
      · simp at ef
      simp only [Option.map_some, Option.some.injEq] at ef
      subst ef
      dsimp only at h2
      split at h2
      · rename_i hk1; rw [usize_lt_len] at hk1
        obtain ⟨ti, hti, h3⟩ := bind_eq_ok h2
        obtain ⟨⟨v, t⟩, hx, h4⟩ := bind_eq_ok h3
        obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
        obtain ⟨_, hti⟩ := index_eq_ok hti
        obtain ⟨_, hx⟩ := index_eq_ok hx
        have ec := forall₂_get hts k0.val (by omega) hkl
        rw [← hx] at ec
        have ei := forall₂_get hinf k0.val hk1 (by simpa using hkl)
        rw [← hti, List.getElem_map] at ei
        have eb := link_valid_with_rel ei ec.2 el.2.2 hs hb
        rw [hv] at eb
        subst eb
        simp only [↓reduceIte] at h5
        obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
        exact ih j1 h6 (by have := add1_eq_ok hj1; omega)
      · rename_i hk1; rw [usize_lt_len] at hk1; omega
    · simp only [Result.ok.injEq] at h; exact h.symm

/-! ### Template blocks -/

theorem mapM_error_of_mem {α β : Type} (f : α → Except String β) :
    ∀ (l : List α) (x : α), x ∈ l → (∃ msg, f x = .error msg) → ∃ msg, l.mapM f = .error msg
  | [], _, hx, _ => by cases hx
  | a :: l, x, hx, ⟨msg, hm⟩ => by
    rw [List.mapM_cons]
    cases ha : f a with
    | error e => exact ⟨e, by simp [Bind.bind, Except.bind]⟩
    | ok b =>
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ha] at hm; simp at hm
      · obtain ⟨m2, hm2⟩ := mapM_error_of_mem f l x hx ⟨msg, hm⟩
        exact ⟨m2, by simp [Bind.bind, Except.bind, hm2]⟩

/-- After `merged_in` returns `Ok`, the rest of a template block returns only `Compile` errors. -/
theorem block_after_merged_err {s : cedarc_kernel.types.Schema}
    {p : cedarc_kernel.types.Policy} {m : cedarc_kernel.types.MTypedExpr}
    (code : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr) →
      Std.Result (core.result.Result cedarc_kernel.ir.Code cedarc_kernel.err.CompileErr)) {e}
    (h : (do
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
        ok (core.result.Result.Err (cedarc_kernel.err.SetTErr.Compile r2))) = ok (.Err e)) :
    ∃ c, e = .Compile c := by
  obtain ⟨n, hn, h1⟩ := bind_eq_ok h
  rcases n with ⟨q, m1⟩ | c
  · simp only [Std.uncurry_apply_pair] at h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨c2, hc2, h3⟩ := bind_eq_ok h2
    obtain ⟨r3, hr3, h4⟩ := bind_eq_ok h3
    rcases r3 with prog | c4
    · simp at h4
    · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h4; exact ⟨c4, h4.symm⟩
  · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h1; exact ⟨c, h1.symm⟩

open TplC in
/-- If `template_block_with` returns an error, it is a `Compile` error or `templateBlock` fails. -/
theorem template_block_with_err {i : Usize}
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema}
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (mode : cedarc_kernel.full_path.Mode) {e}
    (h : cedarc_kernel.authorizer.template_block_with i id t envs s mode = ok (.Err e)) :
    (∃ c, e = .Compile c) ∨ ∃ msg, templateBlock id' t' s' (absMode mode) = .error msg := by
  unfold cedarc_kernel.authorizer.template_block_with at h
  rw [trueified_eq, Std.bind_ok] at h
  have ep := trueified_rel hid ht (trueified_eq id t)
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  have em := merged_in_rel ep ee hr
  rcases r with m | e1
  · exact Or.inl (block_after_merged_err _ h1)
  · right
    unfold templateBlock
    dsimp only
    revert em
    generalize mergedIn (trueified id' t') (envsLive t' s') = M
    cases M with
    | ok _ => simp [RExc]
    | error msg => intro _; exact ⟨msg, rfl⟩

open TplC in
/-- If `template_decision_block_with` returns an error, it is a `Compile` error or
    `templateDecisionBlock` fails. -/
theorem template_decision_block_with_err {i : Usize}
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema}
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    {e} (h : cedarc_kernel.authorizer.template_decision_block_with i id t envs s = ok (.Err e)) :
    (∃ c, e = .Compile c) ∨ ∃ msg, templateDecisionBlock id' t' s' = .error msg := by
  unfold cedarc_kernel.authorizer.template_decision_block_with at h
  rw [trueified_eq, Std.bind_ok] at h
  have ep0 := trueified_rel hid ht (trueified_eq id t)
  have ep : RPolicy { truePol id t with effect := .Permit } { trueified id' t' with effect := .permit } :=
    ⟨ep0.1, rfl, ep0.2.2⟩
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  have em := merged_in_rel ep ee hr
  rcases r with m | e1
  · exact Or.inl (block_after_merged_err _ h1)
  · right
    unfold templateDecisionBlock
    dsimp only
    revert em
    generalize mergedIn { trueified id' t' with effect := .permit } (envsLive t' s') = M
    cases M with
    | ok _ => simp [RExc]
    | error msg => intro _; exact ⟨msg, rfl⟩

/-- If `compile_template_with` returns an error, it is a `Compile` error or `compileTemplate`
    fails. -/
theorem compile_template_with_err {i : Usize}
    {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema}
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {e}
    (h : cedarc_kernel.authorizer.compile_template_with i id t envs s kind mode = ok (.Err e)) :
    (∃ c, e = .Compile c) ∨
      ∃ msg, compileTemplate id' t' s' (absProgKind kind) (absMode mode) = .error msg := by
  unfold cedarc_kernel.authorizer.compile_template_with at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  rcases r with prog | e1
  · obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    obtain ⟨_, _, h3⟩ := bind_eq_ok h2
    obtain ⟨_, _, h4⟩ := bind_eq_ok h3
    obtain ⟨_, _, h5⟩ := bind_eq_ok h4
    simp at h5
  · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h1
    subst h1
    unfold compileTemplate
    cases kind with
    | Full =>
      rcases template_block_with_err hid ht ee mode hr with hc | ⟨msg, hm⟩
      · exact Or.inl hc
      · exact Or.inr ⟨msg, by simp [absProgKind, hm, Bind.bind, Except.bind]⟩
    | Decision =>
      rcases template_decision_block_with_err hid ht ee hr with hc | ⟨msg, hm⟩
      · exact Or.inl hc
      · exact Or.inr ⟨msg, by simp [absProgKind, hm, Bind.bind, Except.bind]⟩

/-- If `compile_templates_with` returns an error, it is a `Compile` error or the `mapM` of
    `compileTemplate` fails. -/
theorem compile_templates_with_err
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema}
    {lives : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Env)} (hl : RLives lives ts' s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {e}
    (h : cedarc_kernel.authorizer.compile_templates_with ts lives s kind mode = ok (.Err e)) :
    (∃ c, e = .Compile c) ∨
      ∃ msg, ts'.mapM (fun p => compileTemplate p.1 p.2 s' (absProgKind kind) (absMode mode)) =
        .error msg := by
  have hlen := hts.length_eq
  have hll : lives.val.length = ts'.length := by simpa using hl.length_eq
  suffices ∀ out (i : Usize), cedarc_kernel.authorizer.compile_templates_with_loop ts lives s kind mode
      out i = ok (.Err e) → (∃ c, e = .Compile c) ∨ ∃ j, ∃ hj : j < ts'.length,
        ∃ msg, compileTemplate ts'[j].1 ts'[j].2 s' (absProgKind kind) (absMode mode) = .error msg by
    rcases this _ _ h with hc | ⟨j, hj, hm⟩
    · exact Or.inl hc
    · exact Or.inr (mapM_error_of_mem _ ts' ts'[j] (List.getElem_mem hj) hm)
  intro out i h
  induction hm : ts.val.length - i.val generalizing out i with
  | zero =>
    rw [cedarc_kernel.authorizer.compile_templates_with_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp at h
  | succ k ih =>
    rw [cedarc_kernel.authorizer.compile_templates_with_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      dsimp only at h
      split at h
      · rename_i hj; rw [usize_lt_len] at hj
        obtain ⟨⟨v, t⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨ev, hev, h1⟩ := bind_eq_ok h1
        obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hx⟩ := index_eq_ok hx
        obtain ⟨_, hev⟩ := index_eq_ok hev
        have hil : i.val < ts'.length := by omega
        have ec := forall₂_get hts i.val hi hil
        rw [← hx] at ec
        have el := forall₂_get hl i.val hj (by simp; omega)
        rw [← hev] at el
        simp only [List.getElem_map] at el
        rcases r0 with p | x
        · obtain ⟨out1, _, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact ih out1 i1 h4 (by have := add1_eq_ok hi1; omega)
        · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h2
          subst h2
          rcases compile_template_with_err ec.1 ec.2 el kind mode hr0 with hc | hm
          · exact Or.inl hc
          · exact Or.inr ⟨i.val, hil, hm⟩
      · simp at h
    · simp at h

/-! ### `compile_set_t_i` -/

/-- **The rejections of `compile_set_t_i` that are not `Compile` errors are rejections of
    `compileSetT`.** On related inputs and schema, if `compile_set_t_i inp s kind mode` returns an
    error `e` that is not `SetTErr.Compile _`, then `compileSetT inp' s' kind mode` returns an
    error. -/
theorem compile_set_t_i_err_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {e}
    (h : cedarc_kernel.authorizer.compile_set_t_i inp s kind mode = ok (.Err e))
    (he : ∀ c, e ≠ .Compile c) :
    ∃ msg, compileSetT inp' s' (absProgKind kind) (absMode mode) = .error msg := by
  cases hq : compileSetT inp' s' (absProgKind kind) (absMode mode) with
  | error msg => exact ⟨msg, rfl⟩
  | ok q =>
  exfalso
  obtain ⟨ms', cps', hms, hcps, hslots, ⟨lps, hlps⟩, hlinks, hne⟩ := compileSetT_inv hq
  obtain ⟨hst, hts, hls⟩ := hi
  have hlen := hts.length_eq
  unfold cedarc_kernel.authorizer.compile_set_t_i at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  have et := type_policies_rel hst hs hr0
  rw [hms] at et
  rcases r0 with ms | e0
  swap
  · simp [RExc] at et
  simp only [RExc, RMExprVec] at et
  dsimp only at h1
  obtain ⟨⟨ms1, mk⟩, hmk, h2⟩ := bind_eq_ok h1
  have hm1 : ms1 = ms := by
    split at hmk
    · simp only [Result.ok.injEq, Prod.mk.injEq] at hmk
      exact hmk.1.symm
    · rw [TplC.clone_mexprs_eq, Std.bind_ok] at hmk
      simp only [Result.ok.injEq, Prod.mk.injEq] at hmk
      exact hmk.1.symm
  subst hm1
  obtain ⟨k, hk, h3⟩ := bind_eq_ok h2
  have : k = kind := by
    cases kind <;> simp only [cedarc_kernel.authorizer.clone_kind, Result.ok.injEq] at hk <;>
      exact hk.symm
  subst this
  obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
  rcases r1 with cps | c1
  swap
  · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h4; exact he _ h4.symm
  dsimp only at h4
  obtain ⟨⟨infos, lives⟩, hinfos, h5⟩ := bind_eq_ok h4
  obtain ⟨einf, elive⟩ := template_infos_live_rel hts hs hinfos
  simp only [Std.uncurry_apply_pair] at h5
  obtain ⟨r2, hr2, h6⟩ := bind_eq_ok h5
  rcases r2 with u2 | e2
  swap
  · obtain ⟨p, hp, hn⟩ := check_templates_err_rel hts hs einf hr2
    exact hn (hslots p hp)
  dsimp only at h6
  obtain ⟨r3, hr3, h7⟩ := bind_eq_ok h6
  have elk := tinput_linked_rel ⟨hst, hts, hls⟩ hr3
  rw [hlps] at elk
  rcases r3 with pols | e3
  swap
  · simp [RExc] at elk
  dsimp only at h7
  obtain ⟨r4, hr4, h8⟩ := bind_eq_ok h7
  rcases r4 with u4 | e4
  swap
  · obtain ⟨l, hl, hn⟩ := check_links_err_rel hts hls hs einf hr4
    exact hn (findIdx_of_find_map (hlinks l hl))
  dsimp only at h8
  split at h8
  · simp at h8
  rename_i h0
  have h0' : inp.templates.val.length ≠ 0 := by
    intro e0; apply h0; apply (UScalar.eq_equiv _ _).mpr; simp [alloc.vec.Vec.len, e0]
  have hne' : inp'.templates ≠ [] := by
    intro e0; apply h0'; rw [hlen, e0]; rfl
  obtain ⟨⟨ys, hys⟩, ⟨lr, hlr⟩, -⟩ := hne hne'
  obtain ⟨r5, hr5, h9⟩ := bind_eq_ok h8
  rcases r5 with tps | e5
  swap
  · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h9
    subst h9
    rcases compile_templates_with_err hts elive k mode hr5 with ⟨c, hc⟩ | ⟨msg, hm⟩
    · exact he c hc
    · rw [hys] at hm; simp at hm
  dsimp only at h9
  obtain ⟨r6, hr6, h10⟩ := bind_eq_ok h9
  have elr := link_rows_rel hts hls hr6
  rw [hlr] at elr
  rcases r6 with lrs | e6
  swap
  · simp [RExc] at elr
  dsimp only at h10
  obtain ⟨r7, hr7, h11⟩ := bind_eq_ok h10
  rcases r7 with f | e7
  · obtain ⟨_, _, h12⟩ := bind_eq_ok h11
    simp at h12
  · simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h11; exact he _ h11.symm

end CedarcProofs
