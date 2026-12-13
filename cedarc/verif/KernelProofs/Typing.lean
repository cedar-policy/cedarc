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

import KernelProofs.AtypeAll
import KernelProofs.WellFormed
import CedarcSpec.Exec.Policy

/-!
# The typing pass

`type_policies_rel`: the kernel's `type_policies` (`cedarc/kernel/src/typing.rs`) refines
`typePolicies` (`spec/CedarcSpec/Exec/Policy.lean:111`). On related policies and schema, when
`type_policies` returns `ok (Ok ms)`, `typePolicies` returns `.ok ms'` with `ms` related to `ms'`
by `RMExpr`, and when it returns `ok (Err _)`, `typePolicies` returns an error. `RExc` relates
`Ok` to `.ok` through a relation on the values and `Err` to `.error`; the error code is not
related to the message (the glue formats it). It is composed of `checkRoot`, `typeAllIn`,
`mergedIn` and `checkNames` (`check_root_rel`, `type_all_in_rel`, `merged_in_rel`,
`check_names_rel`) and of `schema_wf_rel`, `environments_rel` and `atype_all_rel`.

`type_in_rel` is `Merged.typeIn` (`spec/CedarcSpec/Exec/MergedTyping.lean:614`); `is_tt_rel`,
`is_ff_rel` and `is_bool_rel` are `isTT`, `isFF` and `isBool`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

/-! ### Results -/

/-- A kernel result against a Lean `Except`: `Ok a` to `.ok b` with `R a b`, `Err _` to
    `.error _`. -/
def RExc {α β ε δ : Type} (R : α → β → Prop) : core.result.Result α ε → Except δ β → Prop
  | .Ok a, .ok b => R a b
  | .Err _, .error _ => True
  | _, _ => False

/-- The results of `typePolicies`. -/
def RMExprVec (v : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (ms : List Cedarc.Merged.MTypedExpr) : Prop :=
  List.Forall₂ RMExpr v.val ms

theorem exc_ok {δ ε : Type} {R : Unit → Unit → Prop} {u : Unit} {e1 : Except δ Unit} (h : RExc (ε := ε) R (.Ok u) e1)
    {β : Type} (g : Unit → Except δ β) : (e1 >>= g) = g () := by
  cases e1 with
  | error e => simp [RExc] at h
  | ok _ => rfl

theorem exc_err {α β δ ε : Type} {R : Unit → Unit → Prop} {x : ε} {e1 : Except δ Unit}
    (h : RExc R (.Err x) e1) {S : α → β → Prop} (g : Unit → Except δ β) :
    RExc S (.Err (T := α) x) (e1 >>= g) := by
  cases e1 with
  | ok _ => simp [RExc] at h
  | error e => exact h

/-- A loop over `l` that stops at the first `Err` and returns a result related to `K` at the
    end, as `(l.drop i).forM f >>= fun _ => K`. -/
theorem exc_loop_k {γ α β ε : Type} (R : α → β → Prop) (l : List γ) (f : γ → Except String Unit)
    (K : Except String β) (L : Usize → Aeneas.Std.Result (core.result.Result α ε))
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, ∃ r0 : core.result.Result Unit ε, RExc (fun _ _ => True) r0 (f l[i.val]) ∧
        ((∃ x, r0 = .Err x ∧ r = .Err x) ∨
         (∃ u, r0 = .Ok u ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ RExc R r K)) :
    ∀ i r, L i = ok r → RExc R r ((l.drop i.val).forM f >>= fun _ => K) := by
  intro i r h
  induction hm : l.length - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, hk⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]; exact hk
  | succ m ih =>
    rcases step i r h with ⟨hi, r0, hr0, ⟨x, rfl, rfl⟩ | ⟨u, rfl, i1, hi1, h1⟩⟩ | ⟨hi, _⟩
    · rw [List.drop_eq_getElem_cons hi]; simp only [List.forM, bind_assoc]
      exact exc_err hr0 _
    · rw [List.drop_eq_getElem_cons hi]; simp only [List.forM, bind_assoc]; rw [exc_ok hr0, ← hi1]
      exact ih i1 h1 (by omega)
    · omega

/-! ### `checkRoot` -/

theorem check_root_rel (p : Policy) (env : TypeEnv) {i e : Usize} {o : cedarc_kernel.types.Out}
    {rt : ResultType} (h0 : RRes o rt) {r} (h : cedarc_kernel.typing.check_root i e o = ok r) :
    RExc (fun _ _ => True) r (checkRoot p env rt) := by
  unfold cedarc_kernel.typing.check_root at h
  cases o <;> rcases rt with _ | ⟨tx, c⟩ <;> simp only [RRes] at h0
  · simp only [Result.ok.injEq] at h; subst h; simp [checkRoot, RExc]
  · simp only [Result.ok.injEq] at h; subst h; simp [checkRoot, RExc]
  · rename_i s _ _
    simp only [deref_bind] at h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    have e1 := subty_rel (RSlim_ty h0.1) (show RTy (.Bool .AnyBool) (.bool .anyBool) from rfl) hb
    subst e1
    unfold checkRoot
    split at h1 <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> simp_all [RExc]

/-! ### `typeAllIn` -/

theorem root_ins_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {x : cedarc_kernel.types.Expr} {x' : Expr}
    (hx : RExpr x x') {r} (h : cedarc_kernel.typing.root_ins envs x = ok r) :
    RSts envs r (envs'.map fun env => (env, some (Merged.subst env x', ∅))) := by
  refine ⟨by simpa [List.map_map, Function.comp_def] using he, ?_⟩
  have hl := he.length_eq
  refine imap_loop envs.val.length _ (by simp [hl]) RIn (cedarc_kernel.typing.root_ins_loop envs x) ?_ r h
  intro out i r h
  rw [cedarc_kernel.typing.root_ins_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨en, hen, h1⟩ := bind_eq_ok h
    obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok hen
    have hil : i.val < envs'.length := by omega
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h4⟩
    simp only [List.map_map, List.getElem_map, Function.comp_def]
    exact ⟨subst_rel (forall₂_get he i.val hi hil) hx he1, by simp [RCaps, alloc.vec.Vec.new]⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem res_ofs_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {l : List (Option ResultType)}
    (hr : List.Forall₂ ROut rs.val l) {r} (h : cedarc_kernel.typing.res_ofs rs = ok r) :
    List.Forall₂ RRes r.val (l.map resOf) := by
  have hl := hr.length_eq
  refine imap_loop_st rs.val.length _ (by simp [hl]) RRes (fun j s => RFrom j s rs)
    (fun s => cedarc_kernel.typing.res_ofs_loop s) ?_ rs r (RFrom.refl _) h
  intro a out i r f h
  rw [cedarc_kernel.typing.res_ofs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o, a'⟩, hoi, h1⟩ := bind_eq_ok h
    obtain ⟨o1, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨hi', rfl, g⟩ := take_out_from' f hoi
    have hil : i.val < l.length := by omega
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi', _, a', out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, hi1v, hi1v ▸ g, h4⟩
    simp only [List.getElem_map]
    exact res_of_rel (forall₂_get hr i.val hi' hil) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by have := f.1; omega, h.symm⟩

/-- `type_all_in` refines `typeAllIn` (`Policy.lean:76`). -/
theorem type_all_in_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {r} (h : cedarc_kernel.typing.type_all_in p envs = ok r) :
    RMExpr r.1 (typeAllIn p' envs').1 ∧ List.Forall₂ RRes r.2.val (typeAllIn p' envs').2 := by
  unfold cedarc_kernel.typing.type_all_in at h
  obtain ⟨x, hx, h1⟩ := bind_eq_ok h
  obtain ⟨sts, hsts, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨m, rs⟩, hw, h3⟩ := bind_eq_ok h2
  obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  have ex := policy_to_expr_rel hp hx
  have hw' := atype_all_rel ex (root_ins_rel he ex hsts) hw
  exact ⟨hw'.1, res_ofs_rel hw'.2 hv⟩

theorem typeAllIn_len (p : Policy) (envs : List TypeEnv) : (typeAllIn p envs).2.length = envs.length := by
  simp [typeAllIn, atypeAll_len]

/-! ### `mergedIn` -/

/-- `merged_in` refines `mergedIn` (`Policy.lean:91`). -/
theorem merged_in_rel {i : Usize} {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (he : List.Forall₂ REnv envs.val envs') {r} (h : cedarc_kernel.typing.merged_in i p envs = ok r) :
    RExc RMExpr r (mergedIn p' envs') := by
  unfold cedarc_kernel.typing.merged_in at h
  obtain ⟨⟨m, rs⟩, ht, h1⟩ := bind_eq_ok h
  obtain ⟨hm, hrs⟩ := type_all_in_rel hp he ht
  dsimp only at hm hrs
  have hl1 := hrs.length_eq
  have hl2 := typeAllIn_len p' envs'
  have := exc_loop_k RMExpr (envs'.zip (typeAllIn p' envs').2) (fun x => checkRoot p' x.1 x.2)
    (.ok (typeAllIn p' envs').1) (cedarc_kernel.typing.merged_in_loop i m rs) (fun e r h => by
      rw [cedarc_kernel.typing.merged_in_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨o, hoi, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hoi
        obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
        have hil : e.val < (envs'.zip (typeAllIn p' envs').2).length := by simp; omega
        refine Or.inl ⟨hil, r0, ?_, ?_⟩
        · rw [List.getElem_zip]
          exact check_root_rel p' _ (forall₂_get hrs e.val hi (by omega)) hr0
        · rcases r0 with u | x
          · obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
            exact Or.inr ⟨u, rfl, e1, add1_eq_ok he1, h3⟩
          · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        subst h
        exact Or.inr ⟨by simp; omega, hm⟩) 0#usize r h1
  simpa [mergedIn] using this

/-- `ps.mapM f` against a loop that pushes the kernel result of each policy and stops at the
    first `Err`. -/
theorem mapM_loop {γ α β ε : Type} (R : α → β → Prop) (l : List γ) (f : γ → Except String β)
    (L : alloc.vec.Vec α → Usize → Aeneas.Std.Result (core.result.Result (alloc.vec.Vec α) ε))
    (step : ∀ out i r, L out i = ok r →
      (∃ h : i.val < l.length, ∃ r0 : core.result.Result α ε, RExc R r0 (f l[i.val]) ∧
        ((∃ x, r0 = .Err x ∧ r = .Err x) ∨
         (∃ a, r0 = .Ok a ∧ ∃ out1 i1, out1.val = out.val ++ [a] ∧ i1.val = i.val + 1 ∧
            L out1 i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = .Ok out)) :
    ∀ out i r, L out i = ok r →
      RExc (fun v ys => ∃ ys0, v.val = out.val ++ ys0 ∧ List.Forall₂ R ys0 ys) r
        ((l.drop i.val).mapM f) := by
  intro out i r h
  induction hm : l.length - i.val generalizing out i with
  | zero =>
    rcases step out i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]
      exact ⟨[], by simp, List.Forall₂.nil⟩
  | succ m ih =>
    rcases step out i r h with ⟨hi, r0, hr0, ⟨x, rfl, rfl⟩ | ⟨a, rfl, out1, i1, ho1, hi1, h1⟩⟩ | ⟨hi, _⟩
    · rw [List.drop_eq_getElem_cons hi, List.mapM_cons]
      generalize f l[i.val] = e1 at hr0
      cases e1 with
      | ok _ => simp [RExc] at hr0
      | error _ => trivial
    · rw [List.drop_eq_getElem_cons hi, List.mapM_cons]
      generalize f l[i.val] = e1 at hr0
      cases e1 with
      | error _ => simp [RExc] at hr0
      | ok b =>
        have ih1 := ih out1 i1 h1 (by omega)
        rw [hi1] at ih1
        generalize (l.drop (i.val + 1)).mapM f = e2 at ih1
        cases e2 with
        | error _ =>
          cases r <;> simp_all [RExc]
        | ok bs =>
          cases r with
          | Err _ => simp [RExc] at ih1
          | Ok v =>
            obtain ⟨ys0, hv, hf⟩ := ih1
            exact ⟨a :: ys0, by rw [hv, ho1]; simp, List.Forall₂.cons hr0 hf⟩
    · omega

/-! ### `checkNames` and `typePolicies` -/

/-- `check_names` refines `checkNames` (`Policy.lean:98`). -/
theorem check_names_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {i : Usize}
    {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p') {r}
    (h : cedarc_kernel.typing.check_names s i p = ok r) : RExc (fun _ _ => True) r (checkNames s' p') := by
  unfold cedarc_kernel.typing.check_names at h
  obtain ⟨x, hx, h1⟩ := bind_eq_ok h
  obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
  have e0 := check_entities_rel hs (policy_to_expr_rel hp hx) hr0
  unfold checkNames
  generalize checkEntities s' p'.toExpr = c at e0
  rcases r0 with _ | n <;> rcases c with ⟨_ | _⟩ | _ <;> simp only [RChk] at e0 <;>
    simp only [Result.ok.injEq] at h2 <;> subst h2 <;> simp [RExc, Except.mapError]

theorem check_names_all_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {r} (h : cedarc_kernel.typing.check_names_all s ps = ok r) :
    RExc (fun _ _ => True) r (ps'.forM (checkNames s')) := by
  have hl := hp.length_eq
  have := exc_loop_k (fun _ _ => True) ps' (checkNames s') (.ok ())
    (cedarc_kernel.typing.check_names_all_loop s ps) (fun i r h => by
      rw [cedarc_kernel.typing.check_names_all_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hpi, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hpi
        obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
        have hil : i.val < ps'.length := by omega
        refine Or.inl ⟨hil, r0, check_names_rel hs (forall₂_get hp i.val hi hil) hr0, ?_⟩
        rcases r0 with u | x
        · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
          exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
        · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        subst h
        exact Or.inr ⟨by omega, trivial⟩) 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  generalize ps'.forM (checkNames s') = e at this
  cases e <;> exact this

theorem merged_in_all_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {envs : alloc.vec.Vec cedarc_kernel.types.Env}
    {envs' : List TypeEnv} (he : List.Forall₂ REnv envs.val envs') {r}
    (h : cedarc_kernel.typing.merged_in_all ps envs = ok r) :
    RExc RMExprVec r (ps'.mapM (mergedIn · envs')) := by
  have hl := hp.length_eq
  have := mapM_loop RMExpr ps' (mergedIn · envs') (cedarc_kernel.typing.merged_in_all_loop ps envs)
    (fun out i r h => by
      rw [cedarc_kernel.typing.merged_in_all_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hpi, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hpi
        obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
        have hil : i.val < ps'.length := by omega
        refine Or.inl ⟨hil, r0, merged_in_rel (forall₂_get hp i.val hi hil) he hr0, ?_⟩
        rcases r0 with m | x
        · obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨m, rfl, out1, i1, push_eq_ok ho1, add1_eq_ok hi1, h4⟩
        · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  generalize ps'.mapM (mergedIn · envs') = e at this
  rcases r with v | _ <;> cases e <;> simp only [RExc] at this ⊢
  obtain ⟨ys0, hv, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hv
  rw [RMExprVec, hv]; exact hf

/-- The typing pass of the kernel refines `typePolicies` (`Policy.lean:111`): on related
    policies and schema, when `type_policies` returns `ok (Ok ms)`, `typePolicies` returns
    `.ok ms'` with `List.Forall₂ RMExpr ms.val ms'`; when it returns `ok (Err _)`,
    `typePolicies` returns an error. -/
theorem type_policies_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') {r} (h : cedarc_kernel.typing.type_policies ps s = ok r) :
    RExc RMExprVec r (typePolicies ps' s') := by
  unfold cedarc_kernel.typing.type_policies at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  have e0 := schema_wf_rel hs hr0
  unfold typePolicies
  generalize s'.validateWellFormed = w at e0
  rcases r0 with _ | x <;> rcases w with _ | _ <;> simp only [RWf] at e0
  · change RExc RMExprVec r (ps'.forM (checkNames s') >>= fun _ => ps'.mapM (mergedIn · s'.environments))
    dsimp only at h1
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    have e1 := check_names_all_rel hs hp hr1
    rcases r1 with _ | x
    · rw [exc_ok e1]
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      exact merged_in_all_rel hp (environments_rel hs hv) h3
    · simp only [Result.ok.injEq] at h2; subst h2
      exact exc_err e1 _
  · dsimp only at h1
    simp only [Result.ok.injEq] at h1; subst h1
    simp [RExc, Except.mapError, Bind.bind, Except.bind]

/-! ### `Merged.typeIn`, `isTT`, `isFF`, `isBool` -/

/-- The type of a single root result, as `Merged.typeIn` matches on it. -/
def rootTy : List (Option ResultType) → Option CedarType
  | [some (.ok (tx, _))] => some tx.typeOf
  | _ => none

theorem typeIn_eq (env : TypeEnv) (x : Expr) :
    typeIn env x = rootTy (atypeAll x [(env, some (Merged.subst env x, ∅))]).2 := by
  unfold typeIn rootTy; rfl

theorem root_type_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {l : List (Option ResultType)}
    (hr : List.Forall₂ ROut rs.val l) {r} (h : cedarc_kernel.typing.root_type rs = ok r) :
    ROptTy r (rootTy l) := by
  unfold cedarc_kernel.typing.root_type at h
  dsimp only at h
  have hlen : (alloc.vec.Vec.len rs = 1#usize) ↔ rs.val.length = 1 := by
    simp only [alloc.vec.Vec.len]
    constructor
    · intro e; have := congrArg UScalar.val e; simpa using this
    · intro e; apply UScalar.eq_of_val_eq; simpa using e
  obtain ⟨vs, hvs⟩ : ∃ vs, rs.val = vs := ⟨_, rfl⟩
  rw [hvs] at hr hlen
  cases hr with
  | nil =>
    simp only [show ¬ (alloc.vec.Vec.len rs = 1#usize) by simp [hlen], ite_false] at h
    simp only [Result.ok.injEq] at h; subst h; trivial
  | @cons o0 o0' _ _ e0 hr2 =>
    cases hr2 with
    | nil =>
      simp only [show alloc.vec.Vec.len rs = 1#usize by simp [hlen], ite_true] at h
      obtain ⟨o, ho, h2⟩ := bind_eq_ok h
      obtain ⟨_, ho'⟩ := index_eq_ok ho
      subst ho'
      simp only [hvs, show (0#usize : Usize).val = 0 from rfl, List.getElem_cons_zero] at h2
      cases o0 <;> rcases o0' with _ | _ | ⟨tx, c⟩ <;> simp only [ROut] at e0 <;> dsimp only at h2
      · simp only [Result.ok.injEq] at h2; subst h2; trivial
      · simp only [Result.ok.injEq] at h2; subst h2; trivial
      · simp only [deref_bind] at h2
        obtain ⟨ct, hct, h3⟩ := bind_eq_ok h2
        simp only [Result.ok.injEq] at h3; subst h3
        rw [clone_cty_ok' _ _ hct]
        exact RSlim_ty e0.1
    | cons _ _ =>
      simp only [show ¬ (alloc.vec.Vec.len rs = 1#usize) by simp [hlen], ite_false] at h
      simp only [Result.ok.injEq] at h; subst h
      unfold rootTy; split
      · rename_i heq; simp at heq
      · trivial

/-- `type_in` refines `Merged.typeIn` (`MergedTyping.lean:598`). -/
theorem type_in_rel {env : cedarc_kernel.types.Env} {env' : TypeEnv} (he : REnv env env')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r}
    (h : cedarc_kernel.typing.type_in env x = ok r) : ROptTy r (typeIn env' x') := by
  unfold cedarc_kernel.typing.type_in at h
  obtain ⟨e, hce, h1⟩ := bind_eq_ok h
  obtain ⟨envs, henvs, h2⟩ := bind_eq_ok h1
  obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
  obtain ⟨sts, hsts, h4⟩ := bind_eq_ok h3
  obtain ⟨e2, he2, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨m, rs⟩, hw, h6⟩ := bind_eq_ok h5
  rw [clone_env_ok _ _ hce] at henvs
  rw [clone_expr_ok _ _ he2] at hw
  have ev := push_eq_ok henvs
  have es := push_eq_ok hsts
  simp only [alloc.vec.Vec.new] at ev es
  have hs : RSts envs sts [(env', some (Merged.subst env' x', ∅))] := by
    refine ⟨by rw [ev]; exact List.Forall₂.cons he List.Forall₂.nil, ?_⟩
    rw [es]
    exact List.Forall₂.cons ⟨subst_rel he hx he1, by simp [RCaps]⟩ List.Forall₂.nil
  have hw' := atype_all_rel hx hs hw
  rw [typeIn_eq]
  exact root_type_rel hw'.2 h6

theorem is_tt_rel {t : Option cedarc_kernel.types.CedarType} {t' : Option CedarType} (ht : ROptTy t t')
    {b} (h : cedarc_kernel.typing.is_tt t = ok b) : b = isTT t' := by
  unfold cedarc_kernel.typing.is_tt at h
  rcases t with _ | a <;> rcases t' with _ | a' <;> simp only [ROptTy] at ht
  · simp only [Result.ok.injEq] at h; subst h; rfl
  · cases a <;> cases a' <;> simp only [RTy] at ht <;>
      try (simp only [Result.ok.injEq] at h; subst h; rfl)
    rename_i bk _; subst ht; cases bk <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem is_ff_rel {t : Option cedarc_kernel.types.CedarType} {t' : Option CedarType} (ht : ROptTy t t')
    {b} (h : cedarc_kernel.typing.is_ff t = ok b) : b = isFF t' := by
  unfold cedarc_kernel.typing.is_ff at h
  rcases t with _ | a <;> rcases t' with _ | a' <;> simp only [ROptTy] at ht
  · simp only [Result.ok.injEq] at h; subst h; rfl
  · cases a <;> cases a' <;> simp only [RTy] at ht <;>
      try (simp only [Result.ok.injEq] at h; subst h; rfl)
    rename_i bk _; subst ht; cases bk <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem is_bool_rel {t : Option cedarc_kernel.types.CedarType} {t' : Option CedarType} (ht : ROptTy t t')
    {b} (h : cedarc_kernel.typing.is_bool t = ok b) : b = isBool t' := by
  unfold cedarc_kernel.typing.is_bool at h
  rcases t with _ | a <;> rcases t' with _ | a' <;> simp only [ROptTy] at ht
  · simp only [Result.ok.injEq] at h; subst h; rfl
  · exact subty_rel ht (show RTy (.Bool .AnyBool) (.bool .anyBool) from rfl) h

end KernelProofs
