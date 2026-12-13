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

import KernelProofs.Template

/-!
# The compiled set with templates

Refinement of the template part of `kernel/src/authorizer.rs` against
`CedarcSpec/Exec/Authorizer.lean:151-263`: `slot_test_of`, `has_slot`, `live_envs_of`,
`envs_live`, `template_info_live`, `template_block`, `template_decision_block`,
`forbids_as_permits`, `forbids_prog`, `compile_template`, `find_template_idx`, `link_row`,
`link_rows`, `compile_templates`, `template_infos`, `template_infos_live`, `check_templates`,
`check_links`, `link_heads`, `compile_set_t_i` and `compile_set_t` against `slotTestOf`, `hasSlot`, `liveEnvsOf`, `envsLive`, `templateBlock`,
`templateDecisionBlock`, the forbids of `forbidsProg`, `forbidsProg`, `compileTemplate`,
`findIdx?`, `linkRow`, the two `mapM`, the `map` to `infos`, the two `forM`, the header of
the links and `compileSetT`.

`compile_set_t_rel`: on related inputs and schema, if the Rust `compile_set_t` returns a set,
`compileSetT` returns `.ok` of a related set (`RPCompiledPolicySet`).

The `_with` variants of the block and template functions take the live environments of the
template as an argument related to `envsLive`; `template_infos_live` computes them with the
`templateInfo` of each template from one `rootTypes`, and `compile_set_t_i` passes them on and
returns the infos for `link_types_section_with`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc

namespace KernelProofs

/-! ### Loops that stop at the first `Err` -/

/-- A loop that pushes the kernel result of each element and stops at the first `Err`, against
    `mapM`, for a loop that returns `Ok`. -/
theorem mapM_loop_ok {γ α β ε δ : Type} (R : α → β → Prop) (l : List γ) (f : γ → Except δ β)
    (L : alloc.vec.Vec α → Usize → Aeneas.Std.Result (core.result.Result (alloc.vec.Vec α) ε))
    (step : ∀ out i r, L out i = ok (.Ok r) →
      (∃ h : i.val < l.length, ∃ a b, f l[i.val] = .ok b ∧ R a b ∧
        ∃ out1 i1, out1.val = out.val ++ [a] ∧ i1.val = i.val + 1 ∧ L out1 i1 = ok (.Ok r)) ∨
      (l.length ≤ i.val ∧ r = out)) :
    ∀ out i r, L out i = ok (.Ok r) →
      ∃ ys0 ys, r.val = out.val ++ ys0 ∧ (l.drop i.val).mapM f = .ok ys ∧ List.Forall₂ R ys0 ys := by
  intro out i r h
  induction hm : l.length - i.val generalizing out i with
  | zero =>
    rcases step out i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]
      exact ⟨[], [], by simp, rfl, List.Forall₂.nil⟩
  | succ m ih =>
    rcases step out i r h with ⟨hi, a, b, hb, hab, out1, i1, ho1, hi1, h1⟩ | ⟨hi, _⟩
    · obtain ⟨ys0, ys, hr, hys, hf⟩ := ih out1 i1 h1 (by omega)
      rw [hi1] at hys
      refine ⟨a :: ys0, b :: ys, by rw [hr, ho1]; simp, ?_, List.Forall₂.cons hab hf⟩
      rw [List.drop_eq_getElem_cons hi, List.mapM_cons, hb]
      simp [hys]
    · omega

/-- A loop that checks each element and stops at the first `Err`: if it returns `Ok`, `P` holds
    of every element from `i`. -/
theorem check_loop_ok {γ ε : Type} (l : List γ) (P : γ → Prop)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit ε))
    (step : ∀ i u, L i = ok (.Ok u) →
      (∃ h : i.val < l.length, P l[i.val] ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok (.Ok u)) ∨
      l.length ≤ i.val) :
    ∀ i u, L i = ok (.Ok u) → ∀ j (hj : j < l.length), i.val ≤ j → P l[j] := by
  intro i u h
  induction hm : l.length - i.val generalizing i with
  | zero =>
    rcases step i u h with ⟨hi, _⟩ | hi
    · omega
    · intro j hj _; omega
  | succ m ih =>
    rcases step i u h with ⟨hi, hp, i1, hi1, h1⟩ | hi
    · intro j hj hij
      rcases Nat.eq_or_lt_of_le hij with e | e
      · subst e; exact hp
      · exact ih i1 h1 (by omega) j hj (by omega)
    · omega

theorem forM_ok_of_all {γ δ : Type} (l : List γ) (g : γ → Except δ Unit)
    (h : ∀ x ∈ l, g x = .ok ()) : l.forM g = .ok () := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forM, h a List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem find?_of_findIdx? {α : Type} {l : List α} {p : α → Bool} {i : Nat}
    (h : l.findIdx? p = some i) : ∃ hi : i < l.length, l.find? p = some l[i] := by
  obtain ⟨hi, he⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp h
  refine ⟨hi, ?_⟩
  rw [List.find?_eq_getElem?_findIdx, he, List.getElem?_eq_getElem hi]

theorem find?_of_findIdx?_none {α : Type} {l : List α} {p : α → Bool}
    (h : l.findIdx? p = none) : l.find? p = none := by
  rw [List.findIdx?_eq_none_iff] at h
  rw [List.find?_eq_none]
  intro x hx; simp [h x hx]

/-! ### Slot tests and live environments -/

/-- `slot_test_of` is `slotTestOf` (`Authorizer.lean:151`). -/
theorem slot_test_of_rel {st : cedarc_kernel.tinput.ScopeTemplate} {st' : ScopeTemplate}
    (hs : RScopeTemplate st st') {r} (h : cedarc_kernel.authorizer.slot_test_of st = ok r) :
    absSlotTest r = slotTestOf st' := by
  unfold cedarc_kernel.authorizer.slot_test_of at h
  rcases st with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    rcases st' with _ | (u' | x') | (u' | x') | n' | ⟨n', u' | x'⟩ <;>
    simp only [RScopeTemplate, RUidOrSlot, and_false] at hs <;>
    simp only [Result.ok.injEq] at h <;> subst h <;> rfl

/-- `has_slot` is `hasSlot` (`Authorizer.lean:160`). -/
theorem has_slot_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t') {r}
    (h : cedarc_kernel.authorizer.has_slot t = ok r) : r = hasSlot t' := by
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  obtain ⟨_, hps, _, hrs, _⟩ := ht
  simp only [ptScope, rtScope] at hps hrs
  unfold cedarc_kernel.authorizer.has_slot at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have e0 := slot_test_of_rel hps ho
  simp only [hasSlot, ← e0]
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  unfold cedarc_kernel.authorizer.is_none_test at hb
  cases o
  · simp only [Result.ok.injEq] at hb; subst hb
    simp only [ite_true] at h2
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨b1, hb1, h4⟩ := bind_eq_ok h3
    rw [← slot_test_of_rel hrs ho1]
    unfold cedarc_kernel.authorizer.is_none_test at hb1
    simp only [Result.ok.injEq] at h4; subst h4
    cases o1 <;> simp only [Result.ok.injEq] at hb1 <;> subst hb1 <;> simp [absSlotTest]
  all_goals (simp only [Result.ok.injEq] at hb; subst hb; simp only [Bool.false_eq_true, ite_false,
    Result.ok.injEq] at h2; subst h2; simp [absSlotTest])

/-- `live_envs_of` refines `liveEnvsOf p` for every `p` (`Authorizer.lean:167`). -/
theorem live_envs_of_rel (p : Policy) {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs')
    {rs : alloc.vec.Vec cedarc_kernel.types.Out} {rs' : List ResultType}
    (hr : List.Forall₂ RRes rs.val rs') {r}
    (h : cedarc_kernel.authorizer.live_envs_of envs rs = ok r) :
    List.Forall₂ REnv r.val (liveEnvsOf p envs' rs') := by
  have hle := he.length_eq
  have hlr := hr.length_eq
  let l := envs'.zip rs'
  let q : TypeEnv × ResultType → Bool := fun er => (checkRoot p er.1 er.2).isOk
  have := filter_loop l.length (idxKeep l q) (fun j y => ∃ x, l[j]? = some x ∧ REnv y x.1)
    (cedarc_kernel.authorizer.live_envs_of_loop envs rs) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.live_envs_of_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        dsimp only at h
        split at h
        · rename_i hj; rw [usize_lt_len] at hj
          have hil : i.val < l.length := by simp [l]; omega
          obtain ⟨o, ho, h1⟩ := bind_eq_ok h
          obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
          obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          obtain ⟨_, rfl⟩ := index_eq_ok ho
          have hl : l[i.val]? = some (envs'[i.val], rs'[i.val]) := by
            simp [l, List.getElem?_zip_eq_some, List.getElem?_eq_getElem (show i.val < envs'.length by omega),
              List.getElem?_eq_getElem (show i.val < rs'.length by omega)]
          have ec := check_root_rel p envs'[i.val] (forall₂_get hr i.val hj (by omega)) hc
          refine Or.inl ⟨hil, ?_⟩
          rcases c with u | x
          · obtain ⟨e, hex, ho2⟩ := bind_eq_ok ho1
            obtain ⟨e1, he1, ho3⟩ := bind_eq_ok ho2
            obtain ⟨_, rfl⟩ := index_eq_ok hex
            rw [clone_env_ok _ _ he1] at ho3
            have hk : idxKeep l q i.val = true := by
              simp only [idxKeep, hl, q]
              revert ec; cases checkRoot p _ _ <;> simp [RExc, Except.isOk, Except.toBool]
            exact Or.inl ⟨hk, _, out1, i1, ⟨_, hl, forall₂_get he i.val hi (by omega)⟩,
              push_eq_ok ho3, add1_eq_ok hi1, h4⟩
          · simp only [Result.ok.injEq] at ho1; subst ho1
            have hk : idxKeep l q i.val = false := by
              simp only [idxKeep, hl, q]
              revert ec; cases checkRoot p _ _ <;> simp [RExc, Except.isOk, Except.toBool]
            exact Or.inr ⟨hk, i1, add1_eq_ok hi1, h4⟩
        · rename_i hj; rw [usize_lt_len] at hj
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by simp [l]; omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by simp [l]; omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr', hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr'
  rw [hr']
  have := forall₂_filter_idx (R := fun y (x : TypeEnv × ResultType) => REnv y x.1) l q hf
  unfold liveEnvsOf
  exact List.forall₂_map_right_iff.mpr this

/-- `envs_live` is `envsLive` (`Authorizer.lean:172`). -/
theorem envs_live_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.envs_live t s = ok r) : List.Forall₂ REnv r.val (envsLive t' s') := by
  unfold cedarc_kernel.authorizer.envs_live at h
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h2⟩ := bind_eq_ok h1
  obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
  have ep := trueified_rel RStr_empty ht hp
  have ee := environments_rel hs henvs
  exact live_envs_of_rel _ ee (root_types_rel ep ee hrs) h3

/-- `template_info_live` is `(templateInfo t schema, envsLive t schema)`. -/
theorem template_info_live_rel {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.template_info_live t s = ok r) :
    RTemplateInfo r.1 (templateInfo t' s') ∧ List.Forall₂ REnv r.2.val (envsLive t' s') := by
  unfold cedarc_kernel.authorizer.template_info_live at h
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h2⟩ := bind_eq_ok h1
  obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
  obtain ⟨e, he, h4⟩ := bind_eq_ok h3
  obtain ⟨c, hc, h5⟩ := bind_eq_ok h4
  obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
  obtain ⟨v, hv, h7⟩ := bind_eq_ok h6
  obtain ⟨v1, hv1, h8⟩ := bind_eq_ok h7
  simp only [Result.ok.injEq] at h8; subst h8
  have ep := trueified_rel RStr_empty ht hp
  have ee := environments_rel hs henvs
  have er := root_types_rel ep ee hrs
  have ec := check_entities_rel hs (policy_to_expr_rel ep he) hc
  refine ⟨⟨?_, fail_envs_of_rel _ ee er hv⟩, live_envs_of_rel _ ee er hv1⟩
  unfold cedarc_kernel.template.is_ok_entities at hb
  simp only [templateInfo]
  generalize checkEntities s' _ = c' at ec
  rcases c with _ | n <;> rcases c' with _ | _ <;> simp only [RChk] at ec <;>
    simp only [Result.ok.injEq] at hb <;> subst hb <;> rfl

/-! ### Blocks and the forbids program -/

theorem one_pm_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.authorizer.one_pm p m = ok r) : List.Forall₂ RPM r.val [(p', m')] := by
  unfold cedarc_kernel.authorizer.one_pm at h
  rw [push_eq_ok h]
  exact List.Forall₂.cons ⟨hp, hm⟩ List.Forall₂.nil

/-- `template_block_with` on `envs` related to `envsLive t schema` is `templateBlock`. -/
theorem template_block_with_rel {i : Usize} {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.template_block_with i id t envs s mode = ok (.Ok r)) :
    ∃ q, templateBlock id' t' s' (absMode mode) = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.template_block_with at h
  obtain ⟨p, hp, h2⟩ := bind_eq_ok h
  obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
  have ep := trueified_rel hid ht hp
  have em := merged_in_rel ep ee hm
  cases m with
  | Err _ => simp at h3
  | Ok m =>
    dsimp only at h3
    unfold templateBlock
    dsimp only
    generalize mergedIn (trueified id' t') (envsLive t' s') = M at em
    cases M with
    | error _ => simp [RExc] at em
    | ok m' =>
      simp only [RExc] at em
      -- `norm_merged` is `normMerged` (`norm_merged_rel`).
      obtain ⟨n, hn, h4⟩ := bind_eq_ok h3
      cases n with
      | Err _ => simp at h4
      | Ok qm =>
        have en := norm_merged_rel ep em hn
        obtain ⟨q, m1⟩ := qm
        dsimp only at h4 en
        obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
        obtain ⟨c, hc, h6⟩ := bind_eq_ok h5
        obtain ⟨r2, hr2, h7⟩ := bind_eq_ok h6
        cases r2 with
        | Err _ => simp at h7
        | Ok prog =>
          have := okOk_inj h7; subst this
          unfold cedarc_kernel.authorizer.block_prog at hr2
          cases c with
          | Err _ => simp at hr2
          | Ok c =>
            dsimp only at hr2
            have ec := full_path_code_of_rel ee mode (one_pm_rel en.1 en.2 hv) hc
            simp only [Bind.bind, Except.bind]
            exact compile_prog_rel hs.1 ec 1#usize hr2

/-- `template_block` is `templateBlock` (`Authorizer.lean:178`). -/
theorem template_block_rel {i : Usize} {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.template_block i id t s mode = ok (.Ok r)) :
    ∃ q, templateBlock id' t' s' (absMode mode) = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.template_block at h
  obtain ⟨envs, henvs, h1⟩ := bind_eq_ok h
  exact template_block_with_rel hid ht hs (envs_live_rel ht hs henvs) mode h1

/-- `template_decision_block_with` on `envs` related to `envsLive t schema` is
    `templateDecisionBlock`. -/
theorem template_decision_block_with_rel {i : Usize} {id : alloc.vec.Vec Std.U8} {id' : PolicyID}
    (hid : RStr id id') {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s')) {r}
    (h : cedarc_kernel.authorizer.template_decision_block_with i id t envs s = ok (.Ok r)) :
    ∃ q, templateDecisionBlock id' t' s' = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.template_decision_block_with at h
  obtain ⟨p, hp, h2⟩ := bind_eq_ok h
  obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
  have ep0 := trueified_rel hid ht hp
  have ep : RPolicy { p with effect := .Permit } { trueified id' t' with effect := .permit } :=
    ⟨ep0.1, rfl, ep0.2.2⟩
  have em := merged_in_rel ep ee hm
  cases m with
  | Err _ => simp at h3
  | Ok m =>
    dsimp only at h3
    unfold templateDecisionBlock
    dsimp only
    generalize mergedIn { trueified id' t' with effect := .permit } (envsLive t' s') = M at em
    cases M with
    | error _ => simp [RExc] at em
    | ok m' =>
      simp only [RExc] at em
      -- `norm_merged` is `normMerged` (`norm_merged_rel`).
      obtain ⟨n, hn, h4⟩ := bind_eq_ok h3
      cases n with
      | Err _ => simp at h4
      | Ok qm =>
        have en := norm_merged_rel ep em hn
        obtain ⟨q, m1⟩ := qm
        dsimp only at h4 en
        obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
        obtain ⟨c, hc, h6⟩ := bind_eq_ok h5
        obtain ⟨r2, hr2, h7⟩ := bind_eq_ok h6
        cases r2 with
        | Err _ => simp at h7
        | Ok prog =>
          have := okOk_inj h7; subst this
          unfold cedarc_kernel.authorizer.block_prog at hr2
          cases c with
          | Err _ => simp at hr2
          | Ok c =>
            dsimp only at hr2
            have ec := decision_path_code_of_rel ee (one_pm_rel en.1 en.2 hv) hc
            simp only [Bind.bind, Except.bind]
            exact compile_prog_rel hs.1 ec 1#usize hr2

/-- `template_decision_block` is `templateDecisionBlock` (`Authorizer.lean:188`). -/
theorem template_decision_block_rel {i : Usize} {id : alloc.vec.Vec Std.U8} {id' : PolicyID}
    (hid : RStr id id') {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.template_decision_block i id t s = ok (.Ok r)) :
    ∃ q, templateDecisionBlock id' t' s' = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.template_decision_block at h
  obtain ⟨envs, henvs, h1⟩ := bind_eq_ok h
  exact template_decision_block_with_rel hid ht hs (envs_live_rel ht hs henvs) h1

/-- The static forbids as permits, with their typings (`Authorizer.lean:201`). -/
def forbidsAsPermits (ps : Policies) (ms : List Merged.MTypedExpr) : List (Policy × Merged.MTypedExpr) :=
  ((ps.zip ms).filter (·.1.effect == .forbid)).map fun (p, m) => ({ p with effect := .permit }, m)

/-- `forbids_as_permits` is `forbidsAsPermits`. -/
theorem forbids_as_permits_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms') {r}
    (h : cedarc_kernel.authorizer.forbids_as_permits ps ms = ok r) :
    List.Forall₂ RPM r.val (forbidsAsPermits ps' ms') := by
  have hlp := hp.length_eq
  have hlm := hm.length_eq
  let l := ps'.zip ms'
  let q : Policy × Merged.MTypedExpr → Bool := (·.1.effect == .forbid)
  let g : Policy × Merged.MTypedExpr → Policy × Merged.MTypedExpr := fun (p, m) => ({ p with effect := .permit }, m)
  have := filter_loop l.length (idxKeep l q) (fun j y => ∃ x, l[j]? = some x ∧ RPM y (g x))
    (cedarc_kernel.authorizer.forbids_as_permits_loop ps ms) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.forbids_as_permits_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        dsimp only at h
        split at h
        · rename_i hj; rw [usize_lt_len] at hj
          have hil : i.val < l.length := by simp [l]; omega
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
          obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          have hl : l[i.val]? = some (ps'[i.val], ms'[i.val]) := by
            simp [l, List.getElem?_zip_eq_some, List.getElem?_eq_getElem (show i.val < ps'.length by omega),
              List.getElem?_eq_getElem (show i.val < ms'.length by omega)]
          have epi := forall₂_get hp i.val hi (by omega)
          have emi := forall₂_get hm i.val hj (by omega)
          refine Or.inl ⟨hil, ?_⟩
          have hk : idxKeep l q i.val = (absEffect ps.val[i.val].effect == .forbid) := by
            simp only [idxKeep, hl, q, epi.2.1]
          generalize hE : ps.val[i.val].effect = E at ho1 hk
          cases E with
          | Permit =>
            simp only [Result.ok.injEq] at ho1; subst ho1
            exact Or.inr ⟨by simp [hk, absEffect], i1, add1_eq_ok hi1, h3⟩
          | Forbid =>
            obtain ⟨p1, hp1, ho2⟩ := bind_eq_ok ho1
            obtain ⟨_, hmx, ho3⟩ := bind_eq_ok ho2
            obtain ⟨m1, hm1, ho4⟩ := bind_eq_ok ho3
            obtain ⟨_, rfl⟩ := index_eq_ok hmx
            rw [clone_policy_ok _ hp1, clone_mexpr_ok _ _ hm1] at ho4
            refine Or.inl ⟨by simp [hk, absEffect], _, out1, i1, ⟨_, hl, ?_⟩, push_eq_ok ho4,
              add1_eq_ok hi1, h3⟩
            exact ⟨⟨epi.1, rfl, epi.2.2⟩, emi⟩
        · rename_i hj; rw [usize_lt_len] at hj
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by simp [l]; omega, h.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by simp [l]; omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr', hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr'
  rw [hr']
  have := forall₂_filter_idx (R := fun y x => RPM y (g x)) l q hf
  unfold forbidsAsPermits
  exact List.forall₂_map_right_iff.mpr this

/-- `forbids_prog` is `forbidsProg` (`Authorizer.lean:198`). -/
theorem forbids_prog_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.forbids_prog ps ms s = ok (.Ok r)) :
    ∃ q, forbidsProg ps' ms' s' = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.forbids_prog at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
  unfold cedarc_kernel.authorizer.block_prog at h3
  cases c with
  | Err _ => simp at h3
  | Ok c =>
    dsimp only at h3
    have ec := decision_path_code_of_rel (environments_rel hs hv) (forbids_as_permits_rel hp hm hv1) hc
    exact compile_prog_rel hs.1 ec 1#usize h3

/-- `compile_template_with` on `envs` related to `envsLive t schema` is `compileTemplate`. -/
theorem compile_template_with_rel {i : Usize} {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} (ee : List.Forall₂ REnv envs.val (envsLive t' s'))
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_template_with i id t envs s kind mode = ok (.Ok r)) :
    ∃ q, compileTemplate id' t' s' (absProgKind kind) (absMode mode) = .ok q ∧ RPTemplate r q := by
  unfold cedarc_kernel.authorizer.compile_template_with at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => simp at h1
  | Ok prog =>
    dsimp only at h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨e, he, h3⟩ := bind_eq_ok h2
    obtain ⟨st, hst, h4⟩ := bind_eq_ok h3
    obtain ⟨st1, hst1, h5⟩ := bind_eq_ok h4
    have := okOk_inj h5; subst this
    rw [clone_bytes_ok _ _ hv] at *
    rw [clone_effect_ok _ _ he] at *
    have hs1 := slot_test_of_rel ht.2.1 hst
    have hs2 := slot_test_of_rel ht.2.2.2.1 hst1
    have hef := ht.1
    obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
    simp only [ptScope, rtScope] at hs1 hs2 hef
    cases kind with
    | Full =>
      obtain ⟨q, hq, hrel⟩ := template_block_with_rel hid ht hs ee mode hr0
      unfold compileTemplate
      simp only [absProgKind, hq, Bind.bind, Except.bind]
      exact ⟨_, rfl, hid, hef, hs1, hs2, hrel⟩
    | Decision =>
      obtain ⟨q, hq, hrel⟩ := template_decision_block_with_rel hid ht hs ee hr0
      unfold compileTemplate
      simp only [absProgKind, hq, Bind.bind, Except.bind]
      exact ⟨_, rfl, hid, hef, hs1, hs2, hrel⟩

/-- `compile_template` is `compileTemplate` (`Authorizer.lean:204`). -/
theorem compile_template_rel {i : Usize} {id : alloc.vec.Vec Std.U8} {id' : PolicyID} (hid : RStr id id')
    {t : cedarc_kernel.tinput.Template} {t' : Template} (ht : RTemplate t t')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_template i id t s kind mode = ok (.Ok r)) :
    ∃ q, compileTemplate id' t' s' (absProgKind kind) (absMode mode) = .ok q ∧ RPTemplate r q := by
  unfold cedarc_kernel.authorizer.compile_template at h
  obtain ⟨envs, henvs, h1⟩ := bind_eq_ok h
  exact compile_template_with_rel hid ht hs (envs_live_rel ht hs henvs) kind mode h1

/-! ### Links -/

/-- `find_template_idx` is `ts.findIdx? (·.1 == id)`. -/
theorem find_template_idx_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts') {id : alloc.vec.Vec Std.U8}
    {id' : TemplateID} (hid : RStr id id') {r}
    (h : cedarc_kernel.authorizer.find_template_idx ts id = ok r) :
    r.map (·.val) = ts'.findIdx? (·.1 == id') := by
  have hlen := hts.length_eq
  have := find_loop ts'.length (fun j => ∃ hj : j < ts'.length, ts'[j].1 = id')
    (cedarc_kernel.authorizer.find_template_idx_loop ts id) (by
      intro i r h
      rw [cedarc_kernel.authorizer.find_template_idx_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, t⟩, hvt, h1⟩ := bind_eq_ok h
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨_, hx⟩ := index_eq_ok hvt
        have hil : i.val < ts'.length := by omega
        have ec := forall₂_get hts i.val hi hil
        rw [← hx] at ec
        have e := bytes_eq_rel ec.1 hid hb
        refine Or.inl ⟨hil, ?_⟩
        split at h2
        · simp only [Result.ok.injEq] at h2; subst h2
          exact Or.inl ⟨⟨hil, by simpa [e] using ‹b = true›⟩, rfl⟩
        · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨fun ⟨_, hk⟩ => (by simpa [e] using ‹¬ b = true› : ts'[i.val].1 ≠ id') hk,
            i1, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h; subst h
        exact Or.inr ⟨by omega, rfl⟩) 0#usize r h
  obtain ⟨h1, h2⟩ := this
  cases r with
  | none =>
    symm
    simp only [Option.map_none, List.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact fun e => h1 rfl j (Nat.zero_le _) hj ⟨hj, e⟩
  | some k =>
    obtain ⟨_, hk, ⟨_, hp⟩, hmin⟩ := h2 k rfl
    symm
    simp only [Option.map_some]
    rw [List.findIdx?_eq_some_iff_getElem]
    exact ⟨hk, by simp [hp], fun j hj e => hmin j (Nat.zero_le _) hj ⟨_, by simpa using e⟩⟩

/-- `link_row` is `linkRow` (`Authorizer.lean:215`). -/
theorem link_row_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts') (li : Usize)
    {l : cedarc_kernel.tinput.TemplateLinkedPolicy} {l' : TemplateLinkedPolicy} (hl : RLink l l') {r}
    (h : cedarc_kernel.authorizer.link_row ts li l = ok r) : RExc RPLink r (linkRow ts' l') := by
  have hlen := hts.length_eq
  unfold cedarc_kernel.authorizer.link_row at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have ef := find_template_idx_rel hts hl.2.1 ho
  unfold linkRow
  cases o with
  | none =>
    simp only [Option.map_none] at ef
    rw [← ef]
    obtain ⟨v, _, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2; trivial
  | some k =>
    simp only [Option.map_some] at ef
    rw [← ef]
    dsimp only
    obtain ⟨hk, _⟩ := List.findIdx?_eq_some_iff_getElem.mp ef.symm
    dsimp only at h1
    split at h1
    · rename_i hge
      exfalso
      have : ts.val.length ≤ k.val := by scalar_tac
      omega
    · rw [List.getElem?_eq_getElem hk]
      obtain ⟨⟨v, t⟩, hvt, h2⟩ := bind_eq_ok h1
      obtain ⟨_, hx⟩ := index_eq_ok hvt
      have ec := forall₂_get hts k.val (by omega) hk
      rw [← hx] at ec
      obtain ⟨_, ht⟩ := ec
      generalize ts'[k.val] = x at ht
      obtain ⟨tid, e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := x
      obtain ⟨_, hps, _, hrs, _⟩ := ht
      simp only [ptScope, rtScope] at hps hrs
      dsimp only
      obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
      have e1 := scope_slot_rel hps ho1
      generalize scopeSlot pst = S1 at e1 ⊢
      generalize hS2 : scopeSlot rst = S2
      have hu : ∀ (s : alloc.vec.Vec Std.U8) (s' : SlotID), RStr s s' → ∀ o,
          cedarc_kernel.tinput.slot_env_find l.slot_env s = ok o →
          ROpt RUid o (l'.slotEnv.find? s') :=
        fun s s' hs o ho => slot_env_find_rel hl.2.2 hs ho
      cases o1 with
      | none =>
        cases S1 with
        | some _ => simp [ROpt] at e1
        | none =>
          dsimp only at h3
          obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3
          have e2 := scope_slot_rel hrs ho2
          rw [hS2] at e2
          cases o2 with
          | none =>
            cases S2 with
            | some _ => simp [ROpt] at e2
            | none =>
              obtain ⟨v1, hv1, h5⟩ := bind_eq_ok h4
              simp only [Result.ok.injEq] at h5; subst h5
              rw [clone_bytes_ok _ _ hv1]
              exact ⟨hl.1, rfl, List.Forall₂.nil⟩
          | some s2 =>
            cases S2 with
            | none => simp [ROpt] at e2
            | some s2' =>
              simp only [ROpt] at e2
              dsimp only at h4
              obtain ⟨o3, ho3, h5⟩ := bind_eq_ok h4
              have e3 := hu _ _ e2 _ ho3
              simp only [List.filterMap_cons, id, List.filterMap_nil, List.mapM_cons, List.mapM_nil]
              generalize l'.slotEnv.find? s2' = F at e3 ⊢
              cases o3 with
              | none =>
                cases F with
                | some _ => simp [ROpt] at e3
                | none => simp only [Result.ok.injEq] at h5; subst h5; trivial
              | some u =>
                cases F with
                | none => simp [ROpt] at e3
                | some u' =>
                  simp only [ROpt] at e3
                  obtain ⟨uids, hu1, h6⟩ := bind_eq_ok h5
                  obtain ⟨v1, hv1, h7⟩ := bind_eq_ok h6
                  simp only [Result.ok.injEq] at h7; subst h7
                  rw [clone_bytes_ok _ _ hv1]
                  refine ⟨hl.1, rfl, ?_⟩
                  rw [push_eq_ok hu1]
                  exact List.Forall₂.cons e3 List.Forall₂.nil
      | some s1 =>
        cases S1 with
        | none => simp [ROpt] at e1
        | some s1' =>
          simp only [ROpt] at e1
          dsimp only at h3
          obtain ⟨o3, ho3, h4⟩ := bind_eq_ok h3
          have e3 := hu _ _ e1 _ ho3
          simp only [List.filterMap_cons, id, List.mapM_cons]
          generalize l'.slotEnv.find? s1' = F at e3 ⊢
          cases o3 with
          | none =>
            cases F with
            | some _ => simp [ROpt] at e3
            | none =>
              simp only [Result.ok.injEq] at h4; subst h4
              cases S2 <;> simp [List.mapM_cons] <;> trivial
          | some u =>
            cases F with
            | none => simp [ROpt] at e3
            | some u' =>
              simp only [ROpt] at e3
              obtain ⟨uids, hu1, h5⟩ := bind_eq_ok h4
              obtain ⟨o2, ho2, h6⟩ := bind_eq_ok h5
              have e2 := scope_slot_rel hrs ho2
              rw [hS2] at e2
              cases o2 with
              | none =>
                cases S2 with
                | some _ => simp [ROpt] at e2
                | none =>
                  obtain ⟨v1, hv1, h7⟩ := bind_eq_ok h6
                  simp only [Result.ok.injEq] at h7; subst h7
                  rw [clone_bytes_ok _ _ hv1]
                  simp only [List.filterMap_nil, List.mapM_nil]
                  refine ⟨hl.1, rfl, ?_⟩
                  rw [push_eq_ok hu1]
                  exact List.Forall₂.cons e3 List.Forall₂.nil
              | some s2 =>
                cases S2 with
                | none => simp [ROpt] at e2
                | some s2' =>
                  simp only [ROpt] at e2
                  dsimp only at h6
                  obtain ⟨o4, ho4, h7⟩ := bind_eq_ok h6
                  have e4 := hu _ _ e2 _ ho4
                  simp only [List.filterMap_nil, List.mapM_cons, List.mapM_nil]
                  generalize l'.slotEnv.find? s2' = G at e4 ⊢
                  cases o4 with
                  | none =>
                    cases G with
                    | some _ => simp [ROpt] at e4
                    | none => simp only [Result.ok.injEq] at h7; subst h7; simp; trivial
                  | some u2 =>
                    cases G with
                    | none => simp [ROpt] at e4
                    | some u2' =>
                      simp only [ROpt] at e4
                      obtain ⟨uids1, hu2, h8⟩ := bind_eq_ok h7
                      obtain ⟨v1, hv1, h9⟩ := bind_eq_ok h8
                      simp only [Result.ok.injEq] at h9; subst h9
                      rw [clone_bytes_ok _ _ hv1]
                      refine ⟨hl.1, rfl, ?_⟩
                      rw [push_eq_ok hu2, push_eq_ok hu1]
                      exact List.Forall₂.cons e3 (List.Forall₂.cons e4 List.Forall₂.nil)

/-- `link_rows` is `ls.mapM (linkRow ts)` (`Authorizer.lean:254`). -/
theorem link_rows_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls') {r} (h : cedarc_kernel.authorizer.link_rows ts ls = ok r) :
    RExc (fun v ys => List.Forall₂ RPLink v.val ys) r (ls'.mapM (linkRow ts')) := by
  have hlen := hls.length_eq
  have := mapM_loop RPLink ls' (linkRow ts') (cedarc_kernel.authorizer.link_rows_loop ts ls) (by
    intro out i r h
    rw [cedarc_kernel.authorizer.link_rows_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      have hil : i.val < ls'.length := by omega
      refine Or.inl ⟨hil, r0, link_row_rel hts i (forall₂_get hls i.val hi hil) hr0, ?_⟩
      rcases r0 with p | x
      · obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        exact Or.inr ⟨p, rfl, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  revert this
  cases r <;> cases ls'.mapM (linkRow ts') <;> simp [RExc, alloc.vec.Vec.new]

/-! ### Templates -/

/-- `compile_templates` is `ts.mapM fun (id, t) => compileTemplate id t schema kind mode`
    (`Authorizer.lean:253`). -/
theorem compile_templates_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_templates ts s kind mode = ok (.Ok r)) :
    ∃ ys, ts'.mapM (fun p => compileTemplate p.1 p.2 s' (absProgKind kind) (absMode mode)) = .ok ys ∧
      List.Forall₂ RPTemplate r.val ys := by
  have hlen := hts.length_eq
  have := mapM_loop_ok RPTemplate ts' (fun p => compileTemplate p.1 p.2 s' (absProgKind kind) (absMode mode))
    (cedarc_kernel.authorizer.compile_templates_loop ts s kind mode) (by
    intro out i r h
    rw [cedarc_kernel.authorizer.compile_templates_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨⟨v, t⟩, hx, h1⟩ := bind_eq_ok h
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
      obtain ⟨_, hx⟩ := index_eq_ok hx
      have hil : i.val < ts'.length := by omega
      have ec := forall₂_get hts i.val hi hil
      rw [← hx] at ec
      rcases r0 with p | x
      · obtain ⟨q, hq, hrel⟩ := compile_template_rel ec.1 ec.2 hs kind mode hr0
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        exact Or.inl ⟨hil, p, q, hq, hrel, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · simp at h2
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys0, ys, hr, hys, hf⟩ := this
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hys
  simp only [alloc.vec.Vec.new] at hr
  exact ⟨ys, hys, by rw [hr]; exact hf⟩

/-- The live environments of each template, as `template_infos_live` returns them. -/
def RLives (lives : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Env)) (ts' : List (TemplateID × Template))
    (s' : Schema) : Prop :=
  List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Env) l => List.Forall₂ REnv v.val l) lives.val
    (ts'.map fun p => envsLive p.2 s')

/-- `compile_templates_with` on `lives` related to the `envsLive` of each template is
    `ts.mapM fun (id, t) => compileTemplate id t schema kind mode`. -/
theorem compile_templates_with_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {lives : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Env)} (hl : RLives lives ts' s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_templates_with ts lives s kind mode = ok (.Ok r)) :
    ∃ ys, ts'.mapM (fun p => compileTemplate p.1 p.2 s' (absProgKind kind) (absMode mode)) = .ok ys ∧
      List.Forall₂ RPTemplate r.val ys := by
  have hlen := hts.length_eq
  have hll : lives.val.length = ts'.length := by simpa using hl.length_eq
  have := mapM_loop_ok RPTemplate ts' (fun p => compileTemplate p.1 p.2 s' (absProgKind kind) (absMode mode))
    (cedarc_kernel.authorizer.compile_templates_with_loop ts lives s kind mode) (by
    intro out i r h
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
        · obtain ⟨q, hq, hrel⟩ := compile_template_with_rel ec.1 ec.2 hs el kind mode hr0
          obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inl ⟨hil, p, q, hq, hrel, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        · simp at h2
      · rename_i hj; rw [usize_lt_len] at hj
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys0, ys, hr, hys, hf⟩ := this
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hys
  simp only [alloc.vec.Vec.new] at hr
  exact ⟨ys, hys, by rw [hr]; exact hf⟩

theorem template_infos_live_loop_rel
    {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') :
    ∀ (n : Nat) infos lives (i : Usize) r, ts'.length - i.val = n →
      cedarc_kernel.authorizer.template_infos_live_loop ts s infos lives i = ok r →
      ∃ ys zs, r.1.val = infos.val ++ ys ∧ r.2.val = lives.val ++ zs ∧
        List.Forall₂ RTemplateInfo ys ((ts'.drop i.val).map fun p => templateInfo p.2 s') ∧
        List.Forall₂ (fun (v : alloc.vec.Vec cedarc_kernel.types.Env) l => List.Forall₂ REnv v.val l) zs
          ((ts'.drop i.val).map fun p => envsLive p.2 s') := by
  have hlen := hts.length_eq
  intro n
  induction n with
  | zero =>
    intro infos lives i r hn h
    rw [cedarc_kernel.authorizer.template_infos_live_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], [], by simp, by simp, .nil, .nil⟩
  | succ n ih =>
    intro infos lives i r hn h
    rw [cedarc_kernel.authorizer.template_infos_live_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨⟨v, t⟩, hx, h1⟩ := bind_eq_ok h
      obtain ⟨⟨info, live⟩, hti, h2⟩ := bind_eq_ok h1
      obtain ⟨infos1, hin, h3⟩ := bind_eq_ok h2
      obtain ⟨lives1, hli, h4⟩ := bind_eq_ok h3
      obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
      obtain ⟨_, hx⟩ := index_eq_ok hx
      have hil : i.val < ts'.length := by omega
      have ec := forall₂_get hts i.val hi hil
      rw [← hx] at ec
      have eti := template_info_live_rel ec.2 hs hti
      have hi1' := add1_eq_ok hi1
      obtain ⟨ys, zs, hr1, hr2, hy, hz⟩ := ih infos1 lives1 i1 r (by omega) h5
      rw [hi1'] at hy hz
      refine ⟨info :: ys, live :: zs, by rw [hr1, push_eq_ok hin]; simp,
        by rw [hr2, push_eq_ok hli]; simp, ?_, ?_⟩
      · rw [List.drop_eq_getElem_cons hil, List.map_cons]; exact .cons eti.1 hy
      · rw [List.drop_eq_getElem_cons hil, List.map_cons]; exact .cons eti.2 hz
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `template_infos_live` is the `templateInfo` and the `envsLive` of each template. -/
theorem template_infos_live_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.template_infos_live ts s = ok r) :
    List.Forall₂ RTemplateInfo r.1.val (ts'.map fun p => templateInfo p.2 s') ∧ RLives r.2 ts' s' := by
  obtain ⟨ys, zs, hr1, hr2, hy, hz⟩ := template_infos_live_loop_rel hts hs _ _ _ 0#usize r rfl h
  simp only [alloc.vec.Vec.new] at hr1 hr2
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hy hz
  exact ⟨by rw [hr1]; exact hy, by unfold RLives; rw [hr2]; exact hz⟩

/-- `template_infos` is `ts.map fun (_, t) => templateInfo t schema` (`Authorizer.lean:241`,
    without the ids and templates, which stay in `ts`). -/
theorem template_infos_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.template_infos ts s = ok r) :
    List.Forall₂ RTemplateInfo r.val (ts'.map fun p => templateInfo p.2 s') := by
  have hlen := hts.length_eq
  have := map_loop ts'.length (fun j y => ∃ hj : j < ts'.length, RTemplateInfo y (templateInfo ts'[j].2 s'))
    (cedarc_kernel.authorizer.template_infos_loop ts s) (by
    intro out i r h
    rw [cedarc_kernel.authorizer.template_infos_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨⟨v, t⟩, hx, h1⟩ := bind_eq_ok h
      obtain ⟨ti, hti, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      obtain ⟨_, hx⟩ := index_eq_ok hx
      have hil : i.val < ts'.length := by omega
      have ec := forall₂_get hts i.val hi hil
      rw [← hx] at ec
      exact Or.inl ⟨hil, ti, out1, i1, ⟨hil, template_info_rel ec.2 hs hti⟩, push_eq_ok ho,
        add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]
  exact map_loop_forall₂ (l := ts'.map fun p => templateInfo p.2 s') (by simpa using hf)
    (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; simpa using hy)

/-- If `check_templates` returns `Ok`, every template has a slot and a valid link
    (`Authorizer.lean:242-244`). -/
theorem check_templates_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s')) {u}
    (h : cedarc_kernel.authorizer.check_templates ts infos s = ok (.Ok u)) :
    ∀ p ∈ ts', hasSlot p.2 = true ∧ hasValidLinkWith (templateInfo p.2 s') p.2 s' = true := by
  have hlen := hts.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  have := check_loop_ok ts' (fun p => hasSlot p.2 = true ∧ hasValidLinkWith (templateInfo p.2 s') p.2 s' = true)
    (cedarc_kernel.authorizer.check_templates_loop ts infos s) (by
    intro i u h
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
        split at h2
        · obtain ⟨ti, hti, h3⟩ := bind_eq_ok h2
          obtain ⟨b1, hb1, h4⟩ := bind_eq_ok h3
          obtain ⟨_, hti⟩ := index_eq_ok hti
          have ei := forall₂_get hinf i.val hj (by simpa using hil)
          rw [← hti, List.getElem_map] at ei
          have eb1 := has_valid_link_with_rel ei ec.2 hs hb1
          split at h4
          · obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
            exact Or.inl ⟨hil, ⟨by rwa [← eb], by rwa [← eb1]⟩, i1,
              add1_eq_ok hi1, h5⟩
          · simp at h4
        · simp at h2
      · rename_i hj; rw [usize_lt_len] at hj
        exact Or.inr (by omega)
    · rename_i hi; rw [usize_lt_len] at hi
      exact Or.inr (by omega)) 0#usize u h
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  exact this j hj (Nat.zero_le _)

/-- If `check_links` returns `Ok`, the template of every link is found and the link is valid
    (`Authorizer.lean:246-249`). -/
theorem check_links_rel {ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)}
    {ts' : List (TemplateID × Template)} (hts : RTemplates ts ts')
    {infos : alloc.vec.Vec cedarc_kernel.template.TemplateInfo}
    {ls : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {ls' : TemplateLinkedPolicies}
    (hls : List.Forall₂ RLink ls.val ls')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (hinf : List.Forall₂ RTemplateInfo infos.val (ts'.map fun p => templateInfo p.2 s')) {u}
    (h : cedarc_kernel.authorizer.check_links ts infos ls s = ok (.Ok u)) :
    ∀ l ∈ ls', ∃ k, ts'.findIdx? (·.1 == l.templateId) = some k ∧ ∃ hk : k < ts'.length,
      linkValidWith (templateInfo ts'[k].2 s') ts'[k].2 l.slotEnv s' = true := by
  have hlen := hts.length_eq
  have hll := hls.length_eq
  have hli : infos.val.length = ts'.length := by simpa using hinf.length_eq
  have := check_loop_ok ls' (fun l => ∃ k, ts'.findIdx? (·.1 == l.templateId) = some k ∧
      ∃ hk : k < ts'.length, linkValidWith (templateInfo ts'[k].2 s') ts'[k].2 l.slotEnv s' = true)
    (cedarc_kernel.authorizer.check_links_loop ts infos ls s) (by
    intro j u h
    rw [cedarc_kernel.authorizer.check_links_loop.eq_1] at h
    split at h
    · rename_i hj; rw [usize_lt_len] at hj
      obtain ⟨tlp, htlp, h1⟩ := bind_eq_ok h
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok htlp
      have hjl : j.val < ls'.length := by omega
      have el := forall₂_get hls j.val hj hjl
      have ef := find_template_idx_rel hts el.2.1 ho
      cases o with
      | none =>
        obtain ⟨_, _, h3⟩ := bind_eq_ok h2
        simp at h3
      | some k =>
        dsimp only at h2
        split at h2
        · rename_i hk; rw [usize_lt_len] at hk
          obtain ⟨ti, hti, h3⟩ := bind_eq_ok h2
          obtain ⟨⟨v, t⟩, hx, h4⟩ := bind_eq_ok h3
          obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
          obtain ⟨_, hti⟩ := index_eq_ok hti
          obtain ⟨_, hx⟩ := index_eq_ok hx
          have hkl : k.val < ts'.length := by omega
          have ec := forall₂_get hts k.val (by omega) hkl
          rw [← hx] at ec
          have ei := forall₂_get hinf k.val hk (by simpa using hkl)
          rw [← hti, List.getElem_map] at ei
          have eb := link_valid_with_rel ei ec.2 el.2.2 hs hb
          split at h5
          · obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
            exact Or.inl ⟨hjl, ⟨k.val, by simpa using ef.symm, hkl, by rwa [← eb]⟩, j1,
              add1_eq_ok hj1, h6⟩
          · simp at h5
        · obtain ⟨_, _, h3⟩ := bind_eq_ok h2
          simp at h3
    · rename_i hj; rw [usize_lt_len] at hj
      exact Or.inr (by omega)) 0#usize u h
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  exact this j hj (Nat.zero_le _)

/-- `link_heads` is `policies ++ links.map fun l => (l.id, (templates[l.tpl]?.map
    (·.effect)).getD .permit)` (`Authorizer.lean:259-260`). -/
theorem link_heads_rel {pol : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {pol' : List (PolicyID × Effect)} (hp : List.Forall₂ RHeader pol.val pol')
    {links : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {links' : List PLink}
    (hl : List.Forall₂ RPLink links.val links')
    {tpls : alloc.vec.Vec cedarc_kernel.bytecode.PTemplate} {tpls' : List PTemplate}
    (ht : List.Forall₂ RPTemplate tpls.val tpls') {r}
    (h : cedarc_kernel.authorizer.link_heads pol links tpls = ok r) :
    List.Forall₂ RHeader r.val
      (pol' ++ links'.map fun l => (l.id, (tpls'[l.tpl]?.map (·.effect)).getD .permit)) := by
  have hll := hl.length_eq
  have htl := ht.length_eq
  let g : PLink → PolicyID × Effect := fun l => (l.id, (tpls'[l.tpl]?.map (·.effect)).getD .permit)
  have := map_loop links'.length (fun j y => ∃ hj : j < links'.length, RHeader y (g links'[j]))
    (cedarc_kernel.authorizer.link_heads_loop links tpls) (by
    intro out i r h
    rw [cedarc_kernel.authorizer.link_heads_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hpx, h1⟩ := bind_eq_ok h
      obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
      obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok hpx
      have hil : i.val < links'.length := by omega
      have epl := forall₂_get hl i.val hi hil
      refine Or.inl ⟨hil, ?_⟩
      split at ho
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨v, hv, ho1⟩ := bind_eq_ok ho
        obtain ⟨p1, hp1, ho2⟩ := bind_eq_ok ho1
        obtain ⟨e, he, ho3⟩ := bind_eq_ok ho2
        obtain ⟨_, rfl⟩ := index_eq_ok hp1
        rw [clone_bytes_ok _ _ hv, clone_effect_ok _ _ he] at ho3
        have hkt : links.val[i.val].tpl.val < tpls'.length := by omega
        have ept := forall₂_get ht _ hk hkt
        refine ⟨_, out1, i1, ⟨hil, epl.1, ?_⟩, push_eq_ok ho3, add1_eq_ok hi1, h3⟩
        simp only [g, ← epl.2.1, List.getElem?_eq_getElem hkt, Option.map_some, Option.getD_some]
        exact ept.2.1
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨v, hv, ho1⟩ := bind_eq_ok ho
        rw [clone_bytes_ok _ _ hv] at ho1
        have hkt : tpls'.length ≤ links.val[i.val].tpl.val := by omega
        refine ⟨_, out1, i1, ⟨hil, epl.1, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h3⟩
        simp [g, ← epl.2.1, List.getElem?_eq_none hkt, absEffect]
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  obtain ⟨ys, hr, hf⟩ := this
  rw [hr]
  exact List.rel_append hp (map_loop_forall₂ (l := links'.map g) (by simpa using hf)
    (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; simpa using hy))

/-! ### `compileSetT` -/

/-- `compile_set_t_i` is `compileSetT` (`Authorizer.lean:237`), and the `templateInfo` of each
    template. -/
theorem compile_set_t_i_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput} (hi : RTInput inp inp')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_set_t_i inp s kind mode = ok (.Ok r)) :
    ∃ q, compileSetT inp' s' (absProgKind kind) (absMode mode) = .ok q ∧ RPCompiledPolicySet r.1 q ∧
      List.Forall₂ RTemplateInfo r.2.val (inp'.templates.map fun p => templateInfo p.2 s') := by
  obtain ⟨hst, hts, hls⟩ := hi
  have hlen := hts.length_eq
  unfold cedarc_kernel.authorizer.compile_set_t_i at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => simp at h1
  | Ok ms =>
  dsimp only at h1
  have et := type_policies_rel hst hs hr0
  generalize hT : typePolicies inp'.statics s' = T at et
  cases T with
  | error _ => simp [RExc] at et
  | ok ms' =>
  simp only [RExc] at et
  obtain ⟨⟨ms1, mk⟩, hms, h1'⟩ := bind_eq_ok h1
  have hmk : ms1 = ms ∧ (inp.templates.val.length ≠ 0 → mk = ms) := by
    split at hms
    · rename_i h0
      have h0' : inp.templates.val.length = 0 := by
        have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
      simp only [Result.ok.injEq, Prod.mk.injEq] at hms
      obtain ⟨e1, e2⟩ := hms
      exact ⟨e1.symm, fun hne => absurd h0' hne⟩
    · obtain ⟨v, hv, h'⟩ := bind_eq_ok hms
      simp only [Result.ok.injEq, Prod.mk.injEq] at h'
      obtain ⟨e1, e2⟩ := h'
      exact ⟨by rw [← e1]; exact clone_mexprs_ok _ _ hv, fun _ => e2.symm⟩
  obtain ⟨hm1, hmk2⟩ := hmk
  obtain ⟨k, hk, h2⟩ := bind_eq_ok h1'
  have : k = kind := by
    cases kind <;> simp only [cedarc_kernel.authorizer.clone_kind, Result.ok.injEq] at hk <;> exact hk.symm
  subst this
  obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
  cases r1 with
  | Err _ => simp at h3
  | Ok cps =>
  dsimp only at h3
  rw [hm1] at hr1
  obtain ⟨q1, hq1, hcps⟩ := compile_typed_rel hst et hs k mode hr1
  obtain ⟨⟨infos, lives⟩, hinfos, h4⟩ := bind_eq_ok h3
  obtain ⟨einf, elive⟩ := template_infos_live_rel hts hs hinfos
  obtain ⟨r2, hr2, h5⟩ := bind_eq_ok h4
  cases r2 with
  | Err _ => simp at h5
  | Ok u2 =>
  dsimp only at h5
  have ect := check_templates_rel hts hs einf hr2
  obtain ⟨r3, hr3, h6⟩ := bind_eq_ok h5
  cases r3 with
  | Err _ => simp at h6
  | Ok pols =>
  dsimp only at h6
  have elk := tinput_linked_rel ⟨hst, hts, hls⟩ hr3
  generalize hL : inp'.linked = LK at elk
  cases LK with
  | error _ => simp [RExc] at elk
  | ok _ =>
  obtain ⟨r4, hr4, h7⟩ := bind_eq_ok h6
  cases r4 with
  | Err _ => simp at h7
  | Ok u4 =>
  dsimp only at h7
  have ecl := check_links_rel hts hls hs einf hr4
  unfold compileSetT
  simp only [hT, hq1, hL, Bind.bind, Except.bind]
  rw [forM_ok_of_all _ _ ?ht]
  · dsimp only
    rw [forM_ok_of_all _ _ ?hl]
    · dsimp only
      obtain ⟨hk0, hprog, hpol, htpl, hlnk, hforb, hdig⟩ := hcps
      split at h7
      · rename_i h0
        have h0' : inp.templates.val.length = 0 := by
          have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
        have : inp'.templates = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen]; exact h0')
        have := okOk_inj h7; subst this
        simp only [this, List.isEmpty_nil, ite_true]
        exact ⟨q1, rfl, ⟨hk0, hprog, hpol, htpl, hlnk, hforb, hdig⟩, by simpa only [this] using einf⟩
      · rename_i h0
        have h0' : inp.templates.val.length ≠ 0 := by
          intro e; apply h0; simp [alloc.vec.Vec.len, e]; rfl
        have : inp'.templates.isEmpty = false := by
          cases ht' : inp'.templates with
          | nil => exact absurd (by rw [hlen, ht']; rfl) h0'
          | cons _ _ => rfl
        simp only [this, Bool.false_eq_true, ite_false]
        obtain ⟨r5, hr5, h8⟩ := bind_eq_ok h7
        cases r5 with
        | Err _ => simp at h8
        | Ok ts =>
        dsimp only at h8
        obtain ⟨ys, hys, hty⟩ := compile_templates_with_rel hts hs elive k mode hr5
        rw [hys]
        dsimp only
        obtain ⟨r6, hr6, h9⟩ := bind_eq_ok h8
        have elr := link_rows_rel hts hls hr6
        generalize List.mapM (linkRow inp'.templates) inp'.links = LR at elr ⊢
        cases r6 with
        | Err _ => simp at h9
        | Ok ls =>
        cases LR with
        | error _ => simp [RExc] at elr
        | ok lr =>
        simp only [RExc] at elr
        dsimp only at h9 ⊢
        obtain ⟨r7, hr7, h10⟩ := bind_eq_ok h9
        cases r7 with
        | Err _ => simp at h10
        | Ok f =>
        dsimp only at h10
        obtain ⟨pols1, hpols1, h11⟩ := bind_eq_ok h10
        have := okOk_inj h11; subst this
        have eh := link_heads_rel hpol elr hty hpols1
        cases k with
        | Full =>
          simp only [cedarc_kernel.authorizer.forbids_of, Result.ok.injEq,
            core.result.Result.Ok.injEq] at hr7
          subst hr7
          exact ⟨_, rfl, ⟨hk0, hprog, eh, hty, elr, trivial, hdig⟩, einf⟩
        | Decision =>
          rw [hmk2 h0'] at hr7
          unfold cedarc_kernel.authorizer.forbids_of at hr7
          obtain ⟨r8, hr8, h12⟩ := bind_eq_ok hr7
          cases r8 with
          | Err _ => simp at h12
          | Ok fp =>
          have := okOk_inj h12; subst this
          obtain ⟨qf, hqf, hrf⟩ := forbids_prog_rel hst et hs hr8
          simp only [absProgKind, hqf, Functor.map, Except.map]
          exact ⟨_, rfl, ⟨hk0, hprog, eh, hty, elr, hrf, hdig⟩, einf⟩
    case hl =>
      intro l hl
      obtain ⟨k, hfi, hk, hv⟩ := ecl l hl
      rw [List.find?_map]
      have e : ((fun x : TemplateID × Template × TemplateInfo => x.1 == l.templateId) ∘
          fun x : TemplateID × Template => (x.1, x.2, templateInfo x.2 s')) =
          (fun x => x.1 == l.templateId) := rfl
      rw [e]
      obtain ⟨_, hf⟩ := find?_of_findIdx? hfi
      rw [hf]
      simp [hv]
  case ht =>
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, b⟩ := ect p hp
    simp [a, b]

/-- `compile_set_t` is `compileSetT` (`Authorizer.lean:237`). -/
theorem compile_set_t_rel {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput} (hi : RTInput inp inp')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_set_t inp s kind mode = ok (.Ok r)) :
    ∃ q, compileSetT inp' s' (absProgKind kind) (absMode mode) = .ok q ∧ RPCompiledPolicySet r q := by
  unfold cedarc_kernel.authorizer.compile_set_t at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => simp at h1
  | Ok p =>
    obtain ⟨cps, infos⟩ := p
    have := okOk_inj h1; subst this
    obtain ⟨q, hq, hc, _⟩ := compile_set_t_i_rel hi hs kind mode hr0
    exact ⟨q, hq, hc⟩

end KernelProofs
