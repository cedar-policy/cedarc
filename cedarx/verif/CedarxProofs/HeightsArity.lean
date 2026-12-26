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
import CedarxProofs.HeightsCompile
import CedarcSpec.Thm.Compilation.CompileTotal
import CedarcSpec.Thm.Pass.Peel
import CedarcSpec.Thm.Compilation.Validated
import CedarcSpec.Exec.Normalize
import CedarcSpec.Exec.Rewrite

/-!
# `ArityOk` of the typing pass

`ArityOk m` (`HeightsCompile.lean`) holds of every merged typing that the typing pass returns:
a call node that some environment types has as many arguments as the opcode pops, because
`typeOfCall` returns an error otherwise.

* `typeOfCall_arity`: `typeOfCall xfn tys xs = .ok r` implies `extArityOk xfn tys.length`.
* `arityOk_merge`: `ArityOk (merge x ts)` if every tree of `ts` is `Good`
  (`Compilable`: dead, or a successful typing).
* `arityOk_mergedIn`: `mergedIn p envs = .ok m` implies `ArityOk m`.
-/

open Cedarx Cedarc Cedarc.Merged Cedarc.Compiler Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open CedarxProofs.HCompile

namespace CedarxProofs.HArity

theorem typeOfIsInRange_arity {tys : List TypedExpr} {xs : List Expr}
    {r : TypedExpr × Capabilities} (h : typeOfIsInRange tys xs = .ok r) : 1 ≤ tys.length := by
  have hl : (tys.map TypedExpr.typeOf).length = tys.length := List.length_map _
  unfold typeOfIsInRange at h
  generalize tys.map TypedExpr.typeOf = l at h hl
  split at h
  · simp at hl; omega
  · cases h

theorem typeOfCall_arity {xfn : ExtFun} {tys : List TypedExpr} {xs : List Expr}
    {r : TypedExpr × Capabilities} (h : typeOfCall xfn tys xs = .ok r) :
    extArityOk xfn tys.length := by
  have hl : (tys.map TypedExpr.typeOf).length = tys.length := List.length_map _
  unfold typeOfCall at h
  generalize tys.map TypedExpr.typeOf = l at h hl
  cases xfn <;> simp only [extArityOk] <;> first
    | trivial
    | (split at h <;> first | contradiction | (simp at hl; omega) | (exact typeOfIsInRange_arity h))

theorem forall₂_len {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [forall₂_len h]

theorem arityOkR_of_snd : ∀ (axs : List (Attr × MTypedExpr)), ArityOkL (axs.map Prod.snd) → ArityOkR axs
  | [], _ => trivial
  | (_, x) :: axs, h => ⟨h.1, arityOkR_of_snd axs h.2⟩

theorem arityOkL_of {xs : List Expr}
    (ih : ∀ x ∈ xs, ∀ {ts : List ATree}, (∀ t ∈ ts, Good x t) → ArityOk (merge x ts)) :
    ∀ {ts : List ATree} {i : Nat},
      (∀ t ∈ ts, ∀ j (hj : j < xs.length), Good xs[j] (t.kid (i + j))) →
      ArityOkL (mergeList xs ts i) := by
  induction xs with
  | nil => intro ts i _; simp [mergeList, ArityOkL]
  | cons x xs ihl =>
    intro ts i hg
    simp only [mergeList, ArityOkL]
    refine ⟨ih x (by simp) (fun t ht => ?_),
      ihl (fun y hy => ih y (List.mem_cons_of_mem _ hy)) (i := i + 1) (fun t ht j hj => ?_)⟩
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      have := hg t₀ ht₀ 0 (by simp)
      simpa using this
    · have := hg t ht (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The merged typing over trees that are dead or successful typings has well-formed calls. -/
theorem arityOk_merge : ∀ (x : Expr) {ts : List ATree}, (∀ t ∈ ts, Good x t) →
    ArityOk (merge x ts)
  | x, ts, hg => by
    match x, hg with
    | .lit _, _ => simp [merge, ArityOk]
    | .var _, _ => simp [merge, ArityOk]
    | .ite x₁ x₂ x₃, hg =>
      have hgs := fun t ht => good_ite (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2.1
      have g₃ : ∀ t ∈ ts.map (·.kid 2), Good x₃ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2.2
      rw [merge]
      exact ⟨arityOk_merge x₁ g₁, arityOk_merge x₂ g₂, arityOk_merge x₃ g₃⟩
    | .and x₁ x₂, hg =>
      have hgs := fun t ht => good_and (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2
      rw [merge]
      exact ⟨arityOk_merge x₁ g₁, arityOk_merge x₂ g₂⟩
    | .or x₁ x₂, hg =>
      have hgs := fun t ht => good_or (hg t ht)
      have g₁ : ∀ t ∈ ts.map (·.kid 0), Good x₁ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).1
      have g₂ : ∀ t ∈ ts.map (·.kid 1), Good x₂ t := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht; exact (hgs t₀ ht₀).2
      rw [merge]
      exact ⟨arityOk_merge x₁ g₁, arityOk_merge x₂ g₂⟩
    | .unaryApp op x₁, hg =>
      rw [merge]
      exact arityOk_merge x₁ (ts := ts.map (·.kid 0)) (fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        exact good_kid (fun _ _ => atype_kid0.1 op x₁)
          (fun env c r h => by rw [subst_unaryApp, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
    | .binaryApp op x₁ x₂, hg =>
      rw [merge]
      exact ⟨arityOk_merge x₁ (ts := ts.map (·.kid 0)) (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.1 op x₁ x₂)
            (fun env c r h => by rw [subst_binaryApp, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀)),
        arityOk_merge x₂ (ts := ts.map (·.kid 1)) (fun t ht => by
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          exact good_kid (fun _ _ => atype_kid0.2.2.1 op x₁ x₂)
            (fun env c r h => by rw [subst_binaryApp, typeOf] at h; exact bind2_ok_right h)
            (hg t₀ ht₀))⟩
    | .getAttr x₁ a, hg =>
      rw [merge]
      exact arityOk_merge x₁ (ts := ts.map (·.kid 0)) (fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        exact good_kid (fun _ _ => atype_kid0.2.2.2.1 x₁ a)
          (fun env c r h => by rw [subst_getAttr, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
    | .hasAttr x₁ a, hg =>
      rw [merge]
      exact arityOk_merge x₁ (ts := ts.map (·.kid 0)) (fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        exact good_kid (fun _ _ => atype_kid0.2.2.2.2.1 x₁ a)
          (fun env c r h => by rw [subst_hasAttr, typeOf] at h; exact bind_ok_left h) (hg t₀ ht₀))
    | .extHasAttr x₁ a atts, hg =>
      rw [merge]
      exact arityOk_merge x₁ (ts := ts.map (·.kid 0)) (fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        exact good_kid (fun _ _ => atype_kid0.2.2.2.2.2 x₁ a atts)
          (fun env c r h => by rw [subst_extHasAttr, typeOf] at h; exact bind_ok_left h)
          (hg t₀ ht₀))
    | .set xs, hg =>
      rw [merge]
      exact arityOkL_of (fun x hx {ts'} hg' => arityOk_merge x hg') (ts := ts) (i := 0)
        (fun t ht => good_elems (fun _ _ => by rw [atype]; rfl)
          (fun env c r h x hx => by
            rw [subst_set, typeOf] at h
            obtain ⟨tys, htys, -⟩ := except_bind_ok_iff.1 h
            obtain ⟨_, -, c'', h⟩ := List.forall₂_implies_all_left (elems_typed htys) x hx
            exact ⟨_, h⟩) (hg t ht))
    | .record axs, hg =>
      rw [merge]
      exact arityOkR_of_snd _ (by
        rw [mergeRec_snd]
        exact arityOkL_of (xs := axs.map Prod.snd)
          (fun x hx {ts'} hg' => by
            have : sizeOf x < 1 + sizeOf axs := by
              obtain ⟨⟨a, y⟩, hm, rfl⟩ := List.mem_map.1 hx
              have := List.sizeOf_lt_of_mem hm
              simp only [Prod.mk.sizeOf_spec] at this ⊢
              omega
            exact arityOk_merge x hg') (ts := ts) (i := 0)
          (fun t ht => good_elems (fun _ _ => by rw [atype, ← atypeRec_snd]; rfl)
            (fun env c r h => by
              rw [subst_record, typeOf] at h
              obtain ⟨atys, hatys, -⟩ := except_bind_ok_iff.1 h
              rw [List.mapM₂_eq_mapM (fun (p : Attr × Expr) =>
                Except.map (fun r => (p.1, r.1)) (typeOf p.2 c env)), mapM_map] at hatys
              simp only [Function.comp_def] at hatys
              exact fields_typed hatys) (hg t ht)))
    | .call xfn xs, hg =>
      rw [merge]
      refine ⟨fun hd => ?_, ?_⟩
      · have hd' := hd
        rw [← merge] at hd'
        obtain ⟨t, ht, hlive⟩ := live_tree hd'
        rcases hg t ht with rfl | ⟨env, c, r, rfl, hr⟩
        · simp [ATree.dead, ATree.ann] at hlive
        rw [subst_call, typeOf] at hr
        obtain ⟨tys, htys, hcall⟩ := except_bind_ok_iff.1 hr
        have hlen := forall₂_len (elems_typed htys)
        have := typeOfCall_arity hcall
        simp only [mergeList_length]
        rw [hlen]
        exact this
      · exact arityOkL_of (fun x hx {ts'} hg' => arityOk_merge x hg') (ts := ts) (i := 0)
          (fun t ht => good_elems (fun _ _ => by rw [atype]; rfl)
            (fun env c r h x hx => by
              rw [subst_call, typeOf] at h
              obtain ⟨tys, htys, -⟩ := except_bind_ok_iff.1 h
              obtain ⟨_, -, c'', h⟩ := List.forall₂_implies_all_left (elems_typed htys) x hx
              exact ⟨_, h⟩) (hg t ht))
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹(_ : Expr) ∈ _›; omega)

/-- The merged typing of a policy over `envs` has well-formed calls. -/
theorem arityOk_mergedIn {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) : ArityOk m := by
  obtain ⟨m', h', ts, hg, rfl⟩ := Cedarc.Proof.mergedIn_ok_of_typechecks
    (Cedarc.Proof.Merged.mergedIn_typechecks h)
  rw [h] at h'
  cases h'
  exact arityOk_merge _ hg

/-! ### The rewrites of the typing -/

/-- `f` keeps the calls well formed. -/
def AF (f : MTypedExpr → MTypedExpr) : Prop := ∀ m, ArityOk m → ArityOk (f m)

theorem AF.id : AF (fun m => m) := fun _ h => h

theorem andM_ar {a b : MTypedExpr} (ha : ArityOk a) (hb : ArityOk b) : ArityOk (Normalize.andM a b) :=
  ⟨ha, hb⟩

theorem notM_ar {a : MTypedExpr} (ha : ArityOk a) : ArityOk (Normalize.notM a) := ha

theorem andR_ar {f g : MTypedExpr → MTypedExpr} (hf : AF f) (hg : AF g) :
    AF (Normalize.andR f g) := by
  intro m hm
  cases m with
  | and a b anns => exact andM_ar (hf a hm.1) (hg b hm.2)
  | _ => simpa [Normalize.andR] using hm

theorem notR_ar {f : MTypedExpr → MTypedExpr} (hf : AF f) : AF (Normalize.notR f) := by
  intro m hm
  cases m with
  | unaryApp op a anns =>
    cases op <;> first
      | (simpa [Normalize.notR] using hm)
      | exact notM_ar (hf a hm)
  | _ => simpa [Normalize.notR] using hm

theorem rotR_ar : AF Normalize.rotR := by
  intro m hm
  cases m with
  | and l c anns =>
    cases l with
    | and a b anns' => exact andM_ar hm.1.1 (andM_ar hm.1.2 hm.2)
    | _ => simpa [Normalize.rotR] using hm
  | _ => simpa [Normalize.rotR] using hm

theorem rotN_ar : ∀ n, AF (Normalize.rotN n)
  | 0 => AF.id
  | n + 1 => fun m hm => rotR_ar _ (rotN_ar n m hm)

theorem rassocAtM_ar (i : Nat) (b : Expr) : AF (Normalize.rassocAtM i b) := rotN_ar _

theorem rassocBodyM_ar (b : Expr) : AF (Normalize.rassocBodyM b) := by
  unfold Normalize.rassocBodyM
  split
  · exact AF.id
  · exact rassocAtM_ar _ _

theorem condM_ar (k : ConditionKind) {f : MTypedExpr → MTypedExpr} (hf : AF f) :
    AF (Normalize.condM k f) := by
  cases k
  · exact hf
  · exact notR_ar hf

theorem condsM_ar : ∀ (fs : List (MTypedExpr → MTypedExpr)), (∀ f ∈ fs, AF f) →
    AF (Normalize.condsM fs)
  | [], _ => AF.id
  | [f], h => h f (by simp)
  | f :: g :: gs, h =>
    andR_ar (h f (by simp)) (condsM_ar (g :: gs) (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem policyM_ar {f : MTypedExpr → MTypedExpr} (hf : AF f) : AF (Normalize.policyM f) :=
  andR_ar AF.id (andR_ar AF.id (andR_ar AF.id hf))

theorem rassocPolicyM_ar (p : Policy) : AF (Normalize.rassocPolicyM p) := by
  unfold Normalize.rassocPolicyM
  refine policyM_ar (condsM_ar _ (fun f hf => ?_))
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
  exact condM_ar _ (rassocBodyM_ar _)

theorem splitPolicyM_ar (k : Nat) (p : Policy) : AF (Normalize.splitPolicyM k p) := by
  unfold Normalize.splitPolicyM
  split
  · exact policyM_ar (condM_ar _ (rassocAtM_ar _ _))
  · exact policyM_ar (andR_ar (condM_ar _ (rassocAtM_ar _ _)) AF.id)
  · exact AF.id

theorem normMerged_ar (p : Policy) {m : MTypedExpr} (hm : ArityOk m) :
    ArityOk (Normalize.normMerged p m).2 := by
  unfold Normalize.normMerged Normalize.normMergedShare
  dsimp only
  have h1 := rassocPolicyM_ar p m hm
  split
  · exact h1
  · exact splitPolicyM_ar _ _ _ h1

theorem retypeWith_ar (envs : List TypeEnv) {a : Policy × MTypedExpr} (ha : ArityOk a.2) :
    ArityOk (Rewrite.retypeWith envs a).2 := by
  unfold Rewrite.retypeWith
  split
  · exact ha
  · split
    · rename_i n hn
      exact arityOk_mergedIn hn
    · exact ha

/-- The level 0 sequence on one policy keeps the calls well formed. -/
theorem fullPolicy_ar (envs : List TypeEnv) {a : Policy × MTypedExpr} (ha : ArityOk a.2) :
    ArityOk (Steps.fullPolicy envs a).2 :=
  normMerged_ar _ (retypeWith_ar envs ha)

theorem decisionPolicy_ar (envs : List TypeEnv) {a : Policy × MTypedExpr} (ha : ArityOk a.2) :
    ArityOk (Steps.decisionPolicy envs a).2 :=
  normMerged_ar _ (retypeWith_ar envs ha)

end CedarxProofs.HArity
