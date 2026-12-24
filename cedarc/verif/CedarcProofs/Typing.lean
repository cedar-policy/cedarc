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

import CedarcProofs.AtypeAllC
import CedarcProofs.WellFormed
import CedarcSpec.Exec.Policy
import CedarcSpec.Thm.MergedTyping.Classes

/-!
# The typing pass

`type_policies_rel`: the kernel's `type_policies` (`cedarc/kernel/src/typing.rs`) refines
`typePolicies` (`spec/CedarcSpec/Exec/Policy.lean:111`). On related policies and schema, when
`type_policies` returns `ok (Ok ms)`, `typePolicies` returns `.ok ms'` with `ms` related to `ms'`
by `RMExpr`, and when it returns `ok (Err _)`, `typePolicies` returns an error. `RExc` relates
`Ok` to `.ok` through a relation on the values and `Err` to `.error`; the error code is not
related to the message (the glue formats it). It is composed of `checkRoot`, `typeAllInC`,
`mergedInC` and `checkNames` (`check_root_rel`, `type_all_in_c_rel`, `merged_in_c_rel`,
`check_names_rel`) and of `schema_wf_rel`, `environments_rel`, `canon_of_envs_rel` and
`atype_all_c_rel`. The table `canonTab` of the environments is built once (`canon_of_envs`), and
only for more than one environment; with at most one environment `type_all_in_c` runs
`type_all_in`, which is `typeAllInC` there (`typeAllC_eq`). `type_all_in_rel` and `merged_in_rel`
relate the walk over an arbitrary list of environments (`typeAllIn`, `mergedIn`), which the
retyping and template paths use.

`type_in_rel` is `Merged.typeIn` (`spec/CedarcSpec/Exec/MergedTyping.lean:614`); `is_ff_rel`
and `is_bool_rel` are `isFF` and `isBool`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace CedarcProofs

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

/-! ### `typeAllInC`, `mergedInC` and `typePolicies` -/

theorem range_idx_rel {n : Usize} {r} (h : cedarc_kernel.typing.range_idx n = ok r) :
    nats r = List.range n.val := by
  unfold cedarc_kernel.typing.range_idx at h
  simp only [alloc.vec.Vec.with_capacity] at h
  obtain ⟨ys, hr, hf⟩ := map_loop n.val (fun i (y : Usize) => y.val = i)
    (cedarc_kernel.typing.range_idx_loop n) (by
      intro out i r h
      rw [cedarc_kernel.typing.range_idx_loop.eq_1] at h
      split at h
      · rename_i hi; rw [UScalar.lt_equiv] at hi
        obtain ⟨out1, ho, h1⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, i, out1, i1, rfl, push_eq_ok ho, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [UScalar.lt_equiv] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ r h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hr hf
  obtain ⟨hl, hq⟩ := forall₂_range' hf
  unfold nats; rw [hr]
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simpa using hq k (by simpa using h1)

theorem raw_ins_rel {n : Usize} {r} (h : cedarc_kernel.typing.raw_ins n = ok r) (x : Expr) :
    List.Forall₂ RInK r.val ((List.range n.val).map fun _ => some (x, (∅ : Capabilities))) := by
  unfold cedarc_kernel.typing.raw_ins at h
  simp only [alloc.vec.Vec.with_capacity] at h
  obtain ⟨ys, hr, hf⟩ := map_loop n.val (fun _ (y : cedarc_kernel.types.In) => RInK y (some (x, ∅)))
    (cedarc_kernel.typing.raw_ins_loop n) (by
      intro out i r h
      rw [cedarc_kernel.typing.raw_ins_loop.eq_1] at h
      split at h
      · rename_i hi; rw [UScalar.lt_equiv] at hi
        obtain ⟨out1, ho, h1⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, _, out1, i1, by simp [RInK, RCaps, alloc.vec.Vec.new], push_eq_ok ho,
          add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [UScalar.lt_equiv] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ r h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hr hf
  obtain ⟨hl, hq⟩ := forall₂_range' hf
  rw [hr, List.forall₂_iff_get]
  refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
  simpa using hq i h1

/-- The row of `canonTab` of the action. -/
def actVS : VarSet := ⟨false, true, false, false⟩

theorem canon_row_act (canon' : List (List Nat)) : canonRow canon' actVS = canon'.getD 2 [] := rfl

/-- Two environments with the same number in the action row have the same substituted
    expression. -/
theorem subst_canon_act (E : List TypeEnv) (x : Expr) (a b : Nat) (ha : a < E.length) (hb : b < E.length)
    (h : ((canonTab E).getD 2 []).getD a 0 = ((canonTab E).getD 2 []).getD b 0) :
    Merged.subst (E.getD a default) x = Merged.subst (E.getD b default) x := by
  rw [← canon_row_act] at h
  have := (Cedarc.Proof.Merged.canonTab_iff E actVS a b ha hb).1 h
  simp only [projAgree, actVS, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_true,
    Bool.true_and, beq_iff_eq] at this
  simp only [Merged.subst, this]

/-- The slots of `root_ins_c`: an expression in slot `a` is the substituted expression of an
    environment with number `a` in the action row. -/
def RootSlot (E : List TypeEnv) (x : Expr) (slot : alloc.vec.Vec (Option cedarc_kernel.types.Expr)) : Prop :=
  ∀ a (ha : a < slot.val.length) e, slot.val[a] = some e →
    ∃ r0, r0 < E.length ∧ ((canonTab E).getD 2 []).getD r0 0 = a ∧ RExpr e (Merged.subst (E.getD r0 default) x)

theorem root_expr_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {vt} (hvt : RVT vt x') {r a : Usize} (hr : r.val < E.length)
    (ha : a.val = ((canonTab E).getD 2 []).getD r.val 0) {slot} (hs : RootSlot E x' slot) {e slot1}
    (h : cedarc_kernel.typing.root_expr envs x vt r a slot = ok (e, slot1)) :
    RExpr e (Merged.subst (E.getD r.val default) x') ∧ RootSlot E x' slot1 ∧
      slot1.val.length = slot.val.length := by
  have hrl : r.val < envs.val.length := by rw [he.length_eq]; exact hr
  have hEr := forall₂_get he r.val hrl hr
  rw [← List.getD_eq_getElem E default hr] at hEr
  unfold cedarc_kernel.typing.root_expr at h
  dsimp only at h
  split at h
  · rename_i hal; rw [usize_lt_len] at hal
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨_, hoe⟩ := index_eq_ok ho
    obtain ⟨hit, hhit, h2⟩ := bind_eq_ok h1
    cases o with
    | some e0 =>
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok hhit
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_expr_ok _ _ he1] at h2
      change ok (e0, slot) = ok (e, slot1) at h2
      simp only [Result.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨r0, hr0, hc0, hre⟩ := hs a.val hal e0 (hoe.symm)
      refine ⟨?_, hs, rfl⟩
      rw [← subst_canon_act E x' r0 r.val hr0 hr (by rw [hc0, ha])]
      exact hre
    | none =>
      simp only [Result.ok.injEq] at hhit; subst hhit
      obtain ⟨en, hen, h3⟩ := bind_eq_ok h2
      obtain ⟨_, rfl⟩ := index_eq_ok hen
      obtain ⟨e1, he1, h4⟩ := bind_eq_ok h3
      obtain ⟨e2, he2, h5⟩ := bind_eq_ok h4
      obtain ⟨⟨_, back⟩, hm, h6⟩ := bind_eq_ok h5
      change ok (e1, back (some e2)) = ok (e, slot1) at h6
      simp only [Result.ok.injEq, Prod.mk.injEq] at h6
      obtain ⟨rfl, rfl⟩ := h6
      obtain rfl := clone_expr_ok _ _ he2
      obtain ⟨_, _, hback⟩ := index_mut_eq_ok hm
      have hsub := subst_vt_rel hEr hx hvt he1
      refine ⟨hsub, fun b hb e' he' => ?_, by rw [hback]; simp⟩
      have hb' : b < slot.val.length := by rw [hback] at hb; simpa using hb
      simp only [hback, List.getElem_set] at he'
      by_cases hab : a.val = b
      · subst hab
        simp only [↓reduceIte, Option.some.injEq] at he'
        subst he'
        exact ⟨r.val, hr, ha.symm, hsub⟩
      · rw [ite_eq_right hab] at he'
        exact hs b hb' e' he'
  · obtain ⟨en, hen, h3⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hen
    obtain ⟨e1, he1, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨subst_vt_rel hEr hx hvt he1, hs, rfl⟩

theorem root_ins_c_loop0_spec (ns : Usize) :
    ∀ (m : Nat) (s : Usize) (slot : alloc.vec.Vec (Option cedarc_kernel.types.Expr)) r, ns.val - s.val = m →
      (∀ x ∈ slot.val, x = none) →
      cedarc_kernel.typing.root_ins_c_loop0 ns slot s = ok r → ∀ x ∈ r.val, x = none := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro s slot r hm hall h
  rw [cedarc_kernel.typing.root_ins_c_loop0.eq_1] at h
  split at h
  · rename_i hs
    rw [UScalar.lt_equiv] at hs
    obtain ⟨slot1, hp, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have := add1_eq_ok hs1
    refine ihm (ns.val - s1.val) (by omega) s1 slot1 r rfl ?_ h2
    rw [push_eq_ok hp]
    intro x hx
    rcases List.mem_append.1 hx with h' | h'
    · exact hall x h'
    · simpa using h'
  · simp only [Result.ok.injEq] at h; subst h; exact hall

theorem root_ins_c_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x')
    {vt} (hvt : RVT vt x') {reps : alloc.vec.Vec Usize} (hR : ∀ r ∈ nats reps, r < E.length)
    {canon} (hc : RCanon canon (canonTab E)) {nenv out}
    (h : cedarc_kernel.typing.root_ins_c envs x vt reps canon nenv = ok out) :
    List.Forall₂ RIn out.val ((nats reps).map fun r => some (Merged.subst (E.getD r default) x', (∅ : Capabilities))) := by
  unfold cedarc_kernel.typing.root_ins_c at h
  simp only [alloc.vec.Vec.with_capacity] at h
  obtain ⟨slot1, hsl, h1⟩ := bind_eq_ok h
  have hall := root_ins_c_loop0_spec nenv _ 0#usize _ slot1 rfl (by simp [alloc.vec.Vec.new]) hsl
  have hs0 : RootSlot E x' slot1 := fun a ha e he' => by
    have := hall _ (List.getElem_mem ha); rw [this] at he'; simp at he'
  unfold nats
  rw [List.map_map, List.forall₂_map_right_iff]
  refine imap_loop_st reps.val.length reps.val rfl
    (fun (y : cedarc_kernel.types.In) (r : Usize) => RIn y (some (Merged.subst (E.getD r.val default) x', ∅)))
    (fun _ s => RootSlot E x' s) (fun s => cedarc_kernel.typing.root_ins_c_loop1 envs x vt reps canon s)
    ?_ slot1 out hs0 h1
  intro s o j r hI h
  rw [cedarc_kernel.typing.root_ins_c_loop1.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hrr
    have hrE : (reps.val[j.val]).val < E.length := hR _ (by simp [nats]; exact ⟨_, List.getElem_mem hj, rfl⟩)
    dsimp only at h2
    rw [ite_eq_left (by rw [usize_lt_len, he.length_eq]; exact hrE)] at h2
    obtain ⟨⟨slot2, out2⟩, hp, h3⟩ := bind_eq_ok h2
    obtain ⟨a, ha, h4⟩ := bind_eq_ok hp
    obtain ⟨⟨e, slot3⟩, hre, h5⟩ := bind_eq_ok h4
    obtain ⟨out3, ho3, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq, Prod.mk.injEq] at h6
    obtain ⟨rfl, rfl⟩ := h6
    obtain ⟨j1, hj1, h7⟩ := bind_eq_ok h3
    have hav := canon_at_val hc ha
    obtain ⟨er, es, _⟩ := root_expr_rel he hx hvt hrE hav hI hre
    refine Or.inl ⟨hj, .Live e (alloc.vec.Vec.new _), slot3, out3, j1, ⟨hj, ?_⟩, push_eq_ok ho3,
      add1_eq_ok hj1, es, h7⟩
    exact ⟨er, by simp [RCaps, alloc.vec.Vec.new]⟩
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem root_envs_c_rel {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv}
    (he : List.Forall₂ REnv envs.val E) {reps : alloc.vec.Vec Usize} {out}
    (h : cedarc_kernel.typing.root_envs_c envs reps = ok out) :
    List.Forall₂ REnv out.val ((nats reps).map fun r => E.getD r default) := by
  unfold cedarc_kernel.typing.root_envs_c at h
  simp only [alloc.vec.Vec.with_capacity] at h
  unfold nats
  rw [List.map_map, List.forall₂_map_right_iff]
  refine imap_loop reps.val.length reps.val rfl (fun (y : cedarc_kernel.types.Env) (r : Usize) => REnv y (E.getD r.val default))
    (cedarc_kernel.typing.root_envs_c_loop envs reps) ?_ out h
  intro o j r h
  rw [cedarc_kernel.typing.root_envs_c_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hrr
    obtain ⟨en, hen, h3⟩ := bind_eq_ok h2
    obtain ⟨hel, rfl⟩ := index_eq_ok hen
    obtain ⟨e1, he1, h4⟩ := bind_eq_ok h3
    obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
    obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
    rw [clone_env_ok _ _ he1] at ho1
    have hrE : (reps.val[j.val]).val < E.length := by rw [← he.length_eq]; exact hel
    refine Or.inl ⟨hj, _, out1, j1, ⟨hj, ?_⟩, push_eq_ok ho1, add1_eq_ok hj1, h6⟩
    rw [List.getD_eq_getElem _ _ hrE]
    exact forall₂_get he _ hel hrE
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- The root result of each environment: environment `e` reads the result of its class `mem[e]`. -/
def RRootRes (rs : alloc.vec.Vec cedarc_kernel.types.Out) (mem : alloc.vec.Vec Usize)
    (rts : List ResultType) : Prop :=
  List.Forall₂ (fun (k : Usize) rt => ∃ hk : k.val < rs.val.length, RRes rs.val[k.val] rt) mem.val rts

theorem sameEA_small (E : List TypeEnv) (h : E.length ≤ 1) : Cedarc.Proof.Merged.SameEA E := by
  intro e he e' he'
  rcases E with _ | ⟨a, _ | ⟨b, E⟩⟩
  · simp at he
  · simp at he he'; subst he he'; exact ⟨rfl, rfl⟩
  · simp at h

theorem map_const_range {α β : Type} (l : List α) (c : β) :
    l.map (fun _ => c) = (List.range l.length).map (fun _ => c) := by
  apply List.ext_getElem (by simp); intro k h1 h2; simp

/-- `type_all_in_c` refines `typeAllInC` (`Policy.lean`) with the table `canonTab` of the
    environments: the `MTypedExpr`, and the root result of each environment through the class of
    the environment. The kernel reads the table only for more than one environment. -/
theorem type_all_in_c_rel {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {E : List TypeEnv} (he : List.Forall₂ REnv envs.val E)
    {canon} (hc : 1 < E.length → RCanon canon (canonTab E)) {r}
    (h : cedarc_kernel.typing.type_all_in_c p envs canon = ok r) :
    RMExpr r.1 (typeAllInC (canonTab E) p' E).1 ∧ RRootRes r.2.1 r.2.2 (typeAllInC (canonTab E) p' E).2 := by
  have hn := he.length_eq
  unfold cedarc_kernel.typing.type_all_in_c at h
  dsimp only at h
  split at h
  · rename_i hle
    have hle' : E.length ≤ 1 := by
      have := (UScalar.le_equiv _ _).mp hle; simp [alloc.vec.Vec.len] at this; omega
    obtain ⟨⟨m, rs⟩, ht, h1⟩ := bind_eq_ok h
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    obtain ⟨em, er⟩ := type_all_in_rel hp he ht
    have eq : typeAllInC (canonTab E) p' E = typeAllIn p' E := by
      unfold typeAllInC typeAllIn
      exact Cedarc.Proof.Merged.typeAllC_eq E (sameEA_small E hle') p'.toExpr
    rw [eq]
    refine ⟨em, ?_⟩
    have ev := range_idx_rel hv
    rw [len_val, hn] at ev
    have hl := er.length_eq
    have hlL := typeAllIn_len p' E
    unfold RRootRes
    rw [List.forall₂_iff_get]
    refine ⟨by rw [← nats_len, ev, hlL]; simp, fun i h1 h2 => ?_⟩
    have hvl : v.val.length = E.length := by rw [← nats_len, ev]; simp
    have hvi : (v.val[i]).val = i := by
      have := congrArg (fun l => l[i]?) ev
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
        List.getElem?_range (show i < E.length by omega), Option.some.injEq] at this
      exact this
    simp only [List.get_eq_getElem]
    have hi2 : i < (typeAllIn p' E).2.length := h2
    have hirs : i < rs.val.length := by rw [hl]; exact hi2
    refine ⟨by rw [hvi]; exact hirs, ?_⟩
    have := forall₂_get er i hirs hi2
    simpa [hvi] using this
  · rename_i hle
    have hgt : 1 < E.length := by
      have : ¬ (alloc.vec.Vec.len envs).val ≤ 1 := fun h' => hle ((UScalar.le_equiv _ _).mpr h')
      simp [alloc.vec.Vec.len] at this; omega
    have hc' := hc hgt
    obtain ⟨x, hx0, h1⟩ := bind_eq_ok h
    have hx := policy_to_expr_rel hp hx0
    obtain ⟨vt, hvt0, h2⟩ := bind_eq_ok h1
    have hvt := vtree_of_rel hx hvt0
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨⟨reps, own⟩, hg, h5⟩ := bind_eq_ok h4
    obtain ⟨sts, hsts, h6⟩ := bind_eq_ok h5
    obtain ⟨ea, hea, h7⟩ := bind_eq_ok h6
    obtain ⟨⟨m, rs⟩, hw, h8⟩ := bind_eq_ok h7
    obtain ⟨v2, hv2, h9⟩ := bind_eq_ok h8
    simp only [Result.ok.injEq] at h9; subst h9
    have hnv : (alloc.vec.Vec.len envs).val = E.length := by rw [len_val, hn]
    have ev := range_idx_rel hv
    rw [hnv] at ev
    have ev1 := raw_ins_rel hv1 p'.toExpr
    rw [hnv] at ev1
    -- the raw entries of the root grouping
    let raw : List (AIn Expr) := E.map fun env => (env, some (p'.toExpr, ∅))
    have hraw : List.Forall₂ RInK v1.val (raw.map (·.2)) := by
      have : raw.map (·.2) = (List.range E.length).map (fun _ => some (p'.toExpr, (∅ : Capabilities))) := by
        simp only [raw, List.map_map]; exact map_const_range E _
      rw [this]; exact ev1
    obtain ⟨er0, eo0⟩ := group_first_fit_rel hc' ev hraw (by simp [raw]) hg
    have hvs := RVT_vs hvt
    set K := keysOf (canonRow (canonTab E) (varsOf p'.toExpr)) raw (List.range E.length) with hKdef
    have er : nats reps = (groupFirstFit K).1 := by rw [hKdef, ← hvs]; exact er0
    have eo : nats own = (groupFirstFit K).2 := by rw [hKdef, ← hvs]; exact eo0
    clear er0 eo0
    have hKl : K.length = E.length := by rw [hKdef, keysOf_len' _ _ _ (by simp [raw])]; simp [raw]
    have hRlt : ∀ r ∈ nats reps, r < E.length := by
      intro r hr; rw [er] at hr; have := gff_reps_lt K r hr; omega
    have hOl : (nats own).length = E.length := by rw [eo, gff_own_len, hKl]
    have hins := root_ins_c_rel he hx hvt hRlt hc' hsts
    have henv := root_envs_c_rel he hea
    let L : List (AIn Expr) := (nats reps).map fun r =>
      (E.getD r default, some (Merged.subst (E.getD r default) p'.toExpr, (∅ : Capabilities)))
    have hs : RSts ea sts L := by
      refine ⟨by simpa [L, List.map_map, Function.comp_def] using henv, ?_⟩
      simpa [L, List.map_map, Function.comp_def] using hins
    obtain ⟨wm, wr⟩ := atype_all_c_rel hc' hx hvt hs (by simp [L]) hw
    have hrs := res_ofs_rel wr hv2
    -- the Lean side
    have hgsts : (group (varsOf p'.toExpr) (canonTab E) raw (List.range E.length) (List.range E.length)).sts.map
        (fun (s : AIn Expr) => match s with | (env, _) => ((env, some (Merged.subst env p'.toExpr, ∅)) : AIn Expr)) = L := by
      simp only [group, ← hKdef, ← er, L, List.map_map]
      apply List.map_congr_left
      intro r hr
      have hrE := hRlt r hr
      simp only [Function.comp, raw]
      rw [List.getD_eq_getElem _ _ (by simpa using hrE), List.getD_eq_getElem _ _ hrE]
      simp
    have hgidx : (group (varsOf p'.toExpr) (canonTab E) raw (List.range E.length) (List.range E.length)).idx =
        nats reps := by
      simp only [group, ← hKdef, ← er]
      conv => rhs; rw [← List.map_id (nats reps)]
      apply List.map_congr_left
      intro r hr
      rw [List.getD_eq_getElem _ _ (by simpa using hRlt r hr)]; simp
    have hgmem : (group (varsOf p'.toExpr) (canonTab E) raw (List.range E.length) (List.range E.length)).mem =
        nats own := by
      simp only [group, ← hKdef, ← eo]
      rw [← hOl]; exact map_range_getD0 (nats own)
    unfold typeAllInC typeAllC
    simp only
    rw [hgsts, hgidx, hgmem]
    refine ⟨wm, ?_⟩
    have hAl : (atypeC (canonTab E) p'.toExpr L (nats reps) (nats own)).2.length = (nats reps).length := by
      rw [atypeC_len]; simp [L]
    generalize hA : atypeC (canonTab E) p'.toExpr L (nats reps) (nats own) = A at hAl hrs ⊢
    have hl2 := hrs.length_eq
    simp only [List.length_map] at hl2
    unfold RRootRes
    have e : (nats own).map (fun k => resOf (A.2.getD k none)) =
        own.val.map (fun k => resOf (A.2.getD k.val none)) := by simp [nats]
    rw [e, List.forall₂_map_right_iff]
    apply List.forall₂_same.2
    intro k hk
    have hkl : k.val < (nats reps).length := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
      have := gff_own_lt K i (by rw [hKl, ← hOl, nats_len]; exact hi)
      rw [← eo, ← er, List.getD_eq_getElem _ _ (by rw [nats_len]; exact hi)] at this
      simpa [nats] using this
    refine ⟨by omega, ?_⟩
    have := forall₂_get hrs k.val (by omega) (by simp; omega)
    simp only [List.getElem_map] at this ⊢
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact this

theorem typeAllInC_len (canon : List (List Nat)) (p : Policy) (E : List TypeEnv) :
    (typeAllInC canon p E).2.length = E.length := by
  unfold typeAllInC typeAllC
  simp [group, groupFirstFit, firstOcc, keysOf]

/-- `merged_in_c` refines `mergedInC` (`Policy.lean`) for policy `i` of the set, with the table
    `canonTab` of the environments of the schema. -/
theorem merged_in_c_rel {i : Usize} {p : cedarc_kernel.types.Policy} {p' : Policy} (hp : RPolicy p p')
    {envs : alloc.vec.Vec cedarc_kernel.types.Env} {s' : Schema}
    (he : List.Forall₂ REnv envs.val s'.environments) {canon}
    (hc : 1 < s'.environments.length → RCanon canon (canonTab s'.environments)) {r}
    (h : cedarc_kernel.typing.merged_in_c i p envs canon = ok r) :
    RExc RMExpr r (mergedInC (canonTab s'.environments) p' s') := by
  unfold cedarc_kernel.typing.merged_in_c at h
  obtain ⟨⟨m, rs, mem⟩, ht, h1⟩ := bind_eq_ok h
  obtain ⟨hm, hrr⟩ := type_all_in_c_rel hp he hc ht
  dsimp only at hm hrr
  have hl1 := hrr.length_eq
  have hl2 := typeAllInC_len (canonTab s'.environments) p' s'.environments
  have := exc_loop_k RMExpr (s'.environments.zip (typeAllInC (canonTab s'.environments) p' s'.environments).2)
    (fun x => checkRoot p' x.1 x.2) (.ok (typeAllInC (canonTab s'.environments) p' s'.environments).1)
    (cedarc_kernel.typing.merged_in_c_loop i m rs mem) (fun e r h => by
      rw [cedarc_kernel.typing.merged_in_c_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨k, hk, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hk
        have hil : e.val < (s'.environments.zip (typeAllInC (canonTab s'.environments) p' s'.environments).2).length := by
          simp; omega
        obtain ⟨hkl, hkr⟩ := forall₂_get hrr e.val hi (by omega)
        dsimp only at h1
        rw [ite_eq_left (by rw [usize_lt_len]; exact hkl)] at h1
        obtain ⟨o, hoi, h2⟩ := bind_eq_ok h1
        obtain ⟨_, rfl⟩ := index_eq_ok hoi
        obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h2
        refine Or.inl ⟨hil, r0, ?_, ?_⟩
        · rw [List.getElem_zip]
          exact check_root_rel p' _ hkr hr0
        · rcases r0 with u | x
          · obtain ⟨e1, he1, h4⟩ := bind_eq_ok h3
            exact Or.inr ⟨u, rfl, e1, add1_eq_ok he1, h4⟩
          · simp only [Result.ok.injEq] at h3; exact Or.inl ⟨x, rfl, h3.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        subst h
        exact Or.inr ⟨by simp; omega, hm⟩) 0#usize r h1
  simpa [mergedInC] using this

/-- `merged_in_all_c` is `ps.mapM (mergedInC canon · schema)`. -/
theorem merged_in_all_c_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {envs : alloc.vec.Vec cedarc_kernel.types.Env} {s' : Schema}
    (he : List.Forall₂ REnv envs.val s'.environments) {canon}
    (hc : 1 < s'.environments.length → RCanon canon (canonTab s'.environments)) {r}
    (h : cedarc_kernel.typing.merged_in_all_c ps envs canon = ok r) :
    RExc RMExprVec r (ps'.mapM (mergedInC (canonTab s'.environments) · s')) := by
  have hl := hp.length_eq
  unfold cedarc_kernel.typing.merged_in_all_c at h
  simp only [alloc.vec.Vec.with_capacity] at h
  have := mapM_loop RMExpr ps' (mergedInC (canonTab s'.environments) · s')
    (cedarc_kernel.typing.merged_in_all_c_loop ps envs canon)
    (fun out i r h => by
      rw [cedarc_kernel.typing.merged_in_all_c_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨p, hpi, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hpi
        obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
        have hil : i.val < ps'.length := by omega
        refine Or.inl ⟨hil, r0, merged_in_c_rel (forall₂_get hp i.val hi hil) he hc hr0, ?_⟩
        rcases r0 with m | x
        · obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨m, rfl, out1, i1, push_eq_ok ho1, add1_eq_ok hi1, h4⟩
        · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨x, rfl, h2.symm⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  generalize ps'.mapM (mergedInC (canonTab s'.environments) · s') = e at this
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
  · change RExc RMExprVec r (ps'.forM (checkNames s') >>= fun _ =>
      if s'.environments.isEmpty = true then
        (throw Cedarc.Schema.noEnvironmentError : Except String Unit) >>= fun _ =>
          ps'.mapM (mergedInC (canonTab s'.environments) · s')
      else ps'.mapM (mergedInC (canonTab s'.environments) · s'))
    dsimp only at h1
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    have e1 := check_names_all_rel hs hp hr1
    rcases r1 with _ | x
    · rw [exc_ok e1]
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      have he := environments_rel hs hv
      by_cases h0 : alloc.vec.Vec.len v = 0#usize
      · rw [ite_eq_left h0] at h3
        simp only [Result.ok.injEq] at h3; subst h3
        have hl0 : v.val.length = 0 := by
          have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
        have hnil : s'.environments = [] :=
          List.length_eq_zero_iff.mp (he.length_eq.symm.trans hl0)
        simp [hnil, RExc, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
      rw [ite_eq_right h0] at h3
      have hne : s'.environments.isEmpty = false := by
        cases hl : s'.environments with
        | nil =>
          exact absurd (UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, he.length_eq, hl])) h0
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨canon, hcn, h4⟩ := bind_eq_ok h3
      refine merged_in_all_c_rel hp he (fun hgt => ?_) h4
      have hgt' : 1#usize < alloc.vec.Vec.len v := by
        rw [UScalar.lt_equiv]; simp [alloc.vec.Vec.len, he.length_eq]; omega
      rw [ite_eq_left hgt'] at hcn
      exact canon_of_envs_rel he hcn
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

end CedarcProofs
