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
import CedarcProofs.Complete.Defs
import CedarcProofs.TotalTyping
import CedarcProofs.TotalTypingBound
import CedarcProofs.TotalAtypeAll
import CedarcProofs.Total.Subst
import CedarcProofs.Total.Clone
import CedarcProofs.Total.Canon
import CedarcProofs.Total.RelinkCheck
import CedarcProofs.Total.ArtifactH
import CedarcProofs.Total.WireTypes

/-!
# Totality of the template helpers of the kernel

Aeneas specifications `f args ⦃ _ => True ⦄` (the function returns `ok`) of the functions of
`template.rs`, `tinput.rs` and the template part of `authorizer.rs` that `compile_set_t_i` and
`link_types_section_with` call. A function that types an expression (`type_in`, `slot_ff`) or a
policy (`template_info_live`) takes a bound on the size of the expression (`xsz`, `polMeas`), as
`type_all_in_spec` does. A function that pushes onto a vector takes a bound on the final length.
-/

open Aeneas Aeneas.Std Result
namespace CedarcProofs.TplC
open cedarc_kernel CedarcProofs

/-! ### Clones -/

@[local step] theorem clone_effect_s (e : types.Effect) : clone.clone_effect e ⦃ r => r = e ⦄ := by
  rw [clone_effect_total]; simp
@[local step] theorem clone_action_scope_s (s : types.ActionScope) :
    clone.clone_action_scope s ⦃ r => r = s ⦄ := by
  rw [clone_action_scope_total]; simp
@[local step] theorem clone_conditions_s (a : alloc.vec.Vec types.Condition) :
    clone.clone_conditions a ⦃ r => r = a ⦄ := by
  rw [clone_conditions_total]; simp
@[local step] theorem clone_cty_s (t : types.CedarType) : clone.clone_cty t ⦃ r => r = t ⦄ := by
  rw [clone_cty_total]; simp

/-! ### Typing one expression in one environment -/

@[local step] theorem root_type_s (rs : alloc.vec.Vec types.Out) : typing.root_type rs ⦃ _ => True ⦄ := by
  unfold typing.root_type
  dsimp only
  split
  · rename_i h
    have : 0 < rs.val.length := by
      have := congrArg (·.val) h; simp [alloc.vec.Vec.len] at this; omega
    rw [index_ok rs 0#usize this]
    simp only [Std.bind_ok]
    split <;> tot
  · simp

/-- `type_in env x` returns `ok` when `xsz x` fits. -/
@[local step] theorem type_in_s (env : types.Env) (x : types.Expr) (h : xsz x ≤ Usize.max) :
    typing.type_in env x ⦃ _ => True ⦄ := by
  unfold typing.type_in
  obtain ⟨e, he, -⟩ := spec_ok_exists (clone_env_spec env)
  obtain ⟨envs, henvs, eenvs⟩ := push_ok (alloc.vec.Vec.new types.Env) e (by simp; scalar_tac)
  obtain ⟨e1, he1, -⟩ := spec_ok_exists (subst_spec env x)
  obtain ⟨sts, hsts, ests⟩ := push_ok (alloc.vec.Vec.new types.In)
    (types.In.Live e1 (alloc.vec.Vec.new types.Cap)) (by simp; scalar_tac)
  obtain ⟨e2, he2, ee2⟩ := spec_ok_exists (clone_expr_spec x)
  subst ee2
  obtain ⟨⟨m, rs⟩, hw, -⟩ := spec_ok_exists (atype_all_spec e2 envs sts 0
    (by rw [eenvs, ests]; simp)
    (by rw [ests]; intro s hs; simp at hs; subst hs; simp [InCap])
    (by omega))
  obtain ⟨o, ho, -⟩ := spec_ok_exists (root_type_s rs)
  simp [he, henvs, he1, hsts, he2, hw, ho]

/-! ### The trueified template -/

/-- The scope of `trueify_scope`, as a function. -/
def trueScope : tinput.ScopeTemplate → types.Scope
  | .Any => .Any
  | .Eq (.EntityUid u) => .Eq u
  | .Eq (.Slot _) => .Any
  | .Mem (.EntityUid u) => .Mem u
  | .Mem (.Slot _) => .Any
  | .Is n => .Is n
  | .IsMem n (.EntityUid u) => .IsMem n u
  | .IsMem n (.Slot _) => .Is n

theorem trueify_scope_eq (s : tinput.ScopeTemplate) :
    template.trueify_scope s = ok (trueScope s) := by
  rcases s with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    simp [template.trueify_scope, trueScope, clone_uid_total, clone_name_total]

/-- The policy that `trueified id t` returns. -/
def truePol (id : alloc.vec.Vec Std.U8) (t : tinput.Template) : types.Policy :=
  { id, effect := t.effect, principal_scope := trueScope t.principal_scope,
    action_scope := t.action_scope, resource_scope := trueScope t.resource_scope,
    condition := t.condition }

theorem trueified_eq (id : alloc.vec.Vec Std.U8) (t : tinput.Template) :
    template.trueified id t = ok (truePol id t) := by
  simp [template.trueified, clone_bytes_total, clone_effect_total, trueify_scope_eq,
    clone_action_scope_total, clone_conditions_total, truePol]

/-- The size of the expression of the trueified template (`polMeas`), which does not depend on
    the id of the policy. -/
def tpolMeas (t : tinput.Template) : Nat := polMeas (truePol (alloc.vec.Vec.new Std.U8) t)

theorem polMeas_truePol (id : alloc.vec.Vec Std.U8) (t : tinput.Template) :
    polMeas (truePol id t) = tpolMeas t := rfl

theorem polMeas_permit (p : types.Policy) :
    polMeas { p with effect := types.Effect.Permit } = polMeas p := rfl

/-! ### Slot tests and the link check -/

@[local step] theorem slot_test_s (v : types.RequestVar)
    (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) (st : tinput.ScopeTemplate) :
    template.slot_test v env st ⦃ o => ∀ x, o = some x → xsz x = 1 ⦄ := by
  unfold template.slot_test
  rcases st with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;> simp only <;> tot2

@[local step] theorem test_ff_s (env : types.Env) (o : Option types.Expr)
    (h : ∀ x, o = some x → xsz x = 1) : template.test_ff env o ⦃ _ => True ⦄ := by
  unfold template.test_ff
  rcases o with _ | x
  · simp
  · have := h x rfl
    obtain ⟨t, ht, -⟩ := spec_ok_exists (type_in_s env x (by rw [this]; scalar_tac))
    simp only [ht, Std.bind_ok]
    unfold typing.is_ff
    rcases t with _ | (b | _ | _ | _ | _ | _ | _) <;> simp
    cases b <;> simp

@[local step] theorem is_bool_s (t : Option types.CedarType) : typing.is_bool t ⦃ _ => True ⦄ := by
  unfold typing.is_bool
  rcases t with _ | ty
  · simp
  · exact subty_spec _ _

/-- `slot_ff env t senv` returns `ok` when the trueified template fits (`tpolMeas`). -/
@[local step] theorem slot_ff_s (env : types.Env) (t : tinput.Template)
    (senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) (h : tpolMeas t ≤ Usize.max) :
    template.slot_ff env t senv ⦃ _ => True ⦄ := by
  unfold template.slot_ff
  obtain ⟨o, ho, eo⟩ := spec_ok_exists (slot_test_s types.RequestVar.Principal senv t.principal_scope)
  obtain ⟨b, hb, -⟩ := spec_ok_exists (test_ff_s env o eo)
  simp only [ho, hb, Std.bind_ok]
  split
  · simp
  obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists (slot_test_s types.RequestVar.Resource senv t.resource_scope)
  obtain ⟨b1, hb1, -⟩ := spec_ok_exists (test_ff_s env o1 eo1)
  simp only [ho1, hb1, Std.bind_ok]
  split
  · rw [trueify_scope_eq, Std.bind_ok]
    obtain ⟨e, he, ee⟩ := spec_ok_exists (principal_scope_to_expr_spec (trueScope t.principal_scope))
    obtain ⟨e1, he1, ee1⟩ := spec_ok_exists (action_scope_to_expr_spec t.action_scope)
    have hx : xsz (types.Expr.And e e1) ≤ Usize.max := by
      have : xsz (types.Expr.And e e1) ≤ tpolMeas t := by
        simp only [xsz, ee, ee1, tpolMeas, polMeas, truePol]; omega
      omega
    obtain ⟨o2, ho2, -⟩ := spec_ok_exists (type_in_s env _ hx)
    obtain ⟨b2, hb2, -⟩ := spec_ok_exists (is_bool_s o2)
    simp [he, he1, alloc.rc.Rc.new, ho2, hb2]
  · simp

theorem all_slot_ff_loop_s (envs : alloc.vec.Vec types.Env) (t : tinput.Template)
    (senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) (h : tpolMeas t ≤ Usize.max)
    (i : Usize) : template.all_slot_ff_loop envs t senv i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  induction hm : envs.val.length - i.val generalizing i with
  | zero => rw [template.all_slot_ff_loop.eq_1]; tot
  | succ k ih => rw [template.all_slot_ff_loop.eq_1]; tot

@[local step] theorem slot_uid_valid_s (u : types.Uid) (s : types.Schema) :
    template.slot_uid_valid u s ⦃ _ => True ⦄ := by
  unfold template.slot_uid_valid; tot2

@[local step] theorem scope_slot_s (st : tinput.ScopeTemplate) :
    template.scope_slot st ⦃ _ => True ⦄ := by
  unfold template.scope_slot
  rcases st with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;> simp only <;> tot

@[local step] theorem scope_slot_valid_s (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))
    (s : types.Schema) (st : tinput.ScopeTemplate) :
    template.scope_slot_valid env s st ⦃ _ => True ⦄ := by
  unfold template.scope_slot_valid; tot2

@[local step] theorem slots_valid_s (t : tinput.Template)
    (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) (s : types.Schema) :
    template.slots_valid t env s ⦃ _ => True ⦄ := by
  unfold template.slots_valid; tot2

/-- `link_valid_with` returns `ok` when the trueified template fits. -/
@[local step] theorem link_valid_with_s (info : template.TemplateInfo) (t : tinput.Template)
    (senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) (s : types.Schema)
    (h : tpolMeas t ≤ Usize.max) : template.link_valid_with info t senv s ⦃ _ => True ⦄ := by
  unfold template.link_valid_with
  split
  · obtain ⟨b, hb, -⟩ := spec_ok_exists (slots_valid_s t senv s)
    simp only [hb, Std.bind_ok]
    split
    · unfold template.all_slot_ff; exact all_slot_ff_loop_s _ t senv h _
    · simp
  · simp

theorem any_link_valid_loop_s (info : template.TemplateInfo) (t : tinput.Template)
    (envs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))) (s : types.Schema)
    (h : tpolMeas t ≤ Usize.max) (i : Usize) :
    template.any_link_valid_loop info t envs s i ⦃ _ => True ⦄ := by
  have := vec_len_le envs
  induction hm : envs.val.length - i.val generalizing i with
  | zero => rw [template.any_link_valid_loop.eq_1]; tot
  | succ k ih => rw [template.any_link_valid_loop.eq_1]; tot

/-! ### `fresh_eid` and `slot_candidates` -/

theorem utf8_length_loop_s (v : alloc.vec.Vec Std.U8) :
    ∀ (n i : Usize), n.val ≤ i.val → template.utf8_length_loop v n i ⦃ _ => True ⦄ := by
  have hl := vec_len_le v
  intro n i hni
  induction hm : v.val.length - i.val generalizing n i with
  | zero =>
    rw [template.utf8_length_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.utf8_length_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    have hlt' : i.val < v.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok v i hlt']
    simp only [Std.bind_ok, lift]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    split
    · obtain ⟨n1, hn1, en1⟩ := add1_ok n (by omega)
      simp only [hn1, hi1, Std.bind_ok]
      exact ih n1 i1 (by omega) (by omega)
    · simp only [Std.bind_ok, hi1]
      exact ih n i1 (by omega) (by omega)

@[local step] theorem utf8_length_s (v : alloc.vec.Vec Std.U8) : template.utf8_length v ⦃ _ => True ⦄ :=
  utf8_length_loop_s v 0#usize 0#usize (by simp)

@[local step] theorem max_usize_s (a b : Usize) : template.max_usize a b ⦃ _ => True ⦄ := by
  unfold template.max_usize; split <;> simp

theorem max_len_strs_loop_s (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m i : Usize) :
    template.max_len_strs_loop xs m i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing m i with
  | zero => rw [template.max_len_strs_loop.eq_1]; tot
  | succ k ih => rw [template.max_len_strs_loop.eq_1]; tot

theorem max_len_ets_loop_s (ets : alloc.vec.Vec types.EtsEntry) (m i : Usize) :
    template.max_len_ets_loop ets m i ⦃ _ => True ⦄ := by
  have := vec_len_le ets
  induction hm : ets.val.length - i.val generalizing m i with
  | zero => rw [template.max_len_ets_loop.eq_1]; tot
  | succ k ih =>
    rw [template.max_len_ets_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ets := by rw [usize_lt_len]; omega
    have hlt' : i.val < ets.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ets i hlt']
    simp only [Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    split
    · simp only [Std.bind_ok, hi1]; exact ih m i1 (by omega)
    · rename_i eids _
      obtain ⟨m1, hm1, -⟩ := spec_ok_exists (max_len_strs_loop_s eids m 0#usize)
      simp only [template.max_len_strs, hm1, Std.bind_ok, hi1]; exact ih m1 i1 (by omega)

theorem max_len_acts_loop_s (acts : alloc.vec.Vec types.ActsEntry) (m i : Usize) :
    template.max_len_acts_loop acts m i ⦃ _ => True ⦄ := by
  have := vec_len_le acts
  induction hm : acts.val.length - i.val generalizing m i with
  | zero => rw [template.max_len_acts_loop.eq_1]; tot
  | succ k ih => rw [template.max_len_acts_loop.eq_1]; tot

theorem fresh_eid_loop_s (n : Usize) : ∀ (out : alloc.vec.Vec Std.U8) (i : Usize),
    out.val.length + (n.val - i.val) ≤ Usize.max → template.fresh_eid_loop n out i ⦃ _ => True ⦄ := by
  intro out i h
  induction hm : n.val - i.val generalizing out i with
  | zero =>
    rw [template.fresh_eid_loop.eq_1]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp [this]
  | succ k ih =>
    rw [template.fresh_eid_loop.eq_1]
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out 120#u8 (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := n.hBounds; scalar_tac)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)

/-- `fresh_eid s` returns `ok` when `freshEid` of the Lean schema fits in a `Vec`. -/
theorem fresh_eid_s {s : types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (h : (Cedarc.freshEid s').length ≤ Usize.max) : template.fresh_eid s ⦃ _ => True ⦄ := by
  unfold template.fresh_eid
  obtain ⟨a, ha, -⟩ := spec_ok_exists (max_len_acts_loop_s s.acts 0#usize 0#usize)
  obtain ⟨n, hn, -⟩ := spec_ok_exists (max_len_ets_loop_s s.ets a 0#usize)
  obtain ⟨out, ho, eo⟩ := push_ok (alloc.vec.Vec.new Std.U8) 120#u8 (by simp; scalar_tac)
  have e1 := max_len_acts_loop_ok hs.2 0#usize 0#usize a ha
  have e2 := max_len_ets_loop_ok hs.1 a 0#usize n hn
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at e1 e2
  have hfold : (s'.acts.toList.map (·.1.eid) ++ enumEids s'.ets.toList).foldl
      (fun n s => max n s.length) 0 = n.val := by
    rw [List.foldl_append, ← e1, ← e2]
  have key : Cedarc.freshEid s' = String.ofList (List.replicate (n.val + 1) 'x') := by
    unfold Cedarc.freshEid
    rw [← hfold]
    rfl
  rw [key] at h
  simp only [String.length_ofList, List.length_replicate] at h
  simp only [template.max_len_acts, template.max_len_ets, ha, hn, ho, Std.bind_ok]
  exact fresh_eid_loop_s n out 0#usize (by rw [eo]; simp; omega)

/-- The number of candidates of the entity schema: one per standard entity type, one per member
    of each enumeration. -/
def candN : List types.EtsEntry → Nat
  | [] => 0
  | e :: es => (match e.entry with | .Standard _ => 1 | .Enum eids => eids.val.length) + candN es

theorem enum_uids_into_loop_s (ty : types.Name) (eids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ (out : alloc.vec.Vec types.Uid) (i : Usize), i.val ≤ eids.val.length →
      out.val.length + (eids.val.length - i.val) ≤ Usize.max →
      template.enum_uids_into_loop ty eids out i ⦃ r =>
        r.val.length = out.val.length + (eids.val.length - i.val) ⦄ := by
  have hl := vec_len_le eids
  intro out i hi h
  induction hm : eids.val.length - i.val generalizing out i with
  | zero =>
    rw [template.enum_uids_into_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len eids := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.enum_uids_into_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len eids := by rw [usize_lt_len]; omega
    have hlt' : i.val < eids.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte, clone_name_total, Std.bind_ok]
    rw [index_ok eids i hlt']
    simp only [Std.bind_ok, clone_bytes_total, alloc.rc.Rc.new]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ ty := ty, eid := eids.val[i.val] } : types.Uid) (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    have := ih o1 i1 (by omega) (by rw [eo1]; simp; omega) (by omega)
    refine WP.spec_mono this ?_
    intro r hr; rw [hr, eo1]; simp; omega

theorem slot_candidates_loop0_s (s : types.Schema) (fresh : alloc.rc.Rc (alloc.vec.Vec Std.U8)) :
    ∀ (out : alloc.vec.Vec types.Uid) (i : Usize), i.val ≤ s.ets.val.length →
      out.val.length + candN (s.ets.val.drop i.val) ≤ Usize.max →
      template.slot_candidates_loop0 s fresh out i ⦃ r =>
        r.1 = s.acts ∧ r.2.val.length = out.val.length + candN (s.ets.val.drop i.val) ⦄ := by
  have hl := vec_len_le s.ets
  intro out i hi h
  induction hm : s.ets.val.length - i.val generalizing out i with
  | zero =>
    rw [template.slot_candidates_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len s.ets := by rw [usize_lt_len]; omega
    simp [this, List.drop_eq_nil_of_le (show s.ets.val.length ≤ i.val by omega), candN]
  | succ k ih =>
    rw [template.slot_candidates_loop0.eq_1]
    have hlt : i < alloc.vec.Vec.len s.ets := by rw [usize_lt_len]; omega
    have hlt' : i.val < s.ets.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok s.ets i hlt']
    simp only [Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt'] at h ⊢
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    revert h
    cases he : s.ets.val[i.val].entry with
    | Standard _ =>
      intro h
      simp only [candN, he] at h ⊢
      obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ ty := s.ets.val[i.val].ty, eid := fresh } : types.Uid)
        (by omega)
      simp only [clone_name_total, alloc.rc.Rc.Insts.CoreCloneClone.clone, Std.bind_ok, ho1, hi1]
      have := ih o1 i1 (by omega) (by rw [eo1, ei1]; simp; omega) (by omega)
      refine WP.spec_mono this ?_
      intro r ⟨hr1, hr2⟩; refine ⟨hr1, ?_⟩; rw [hr2, eo1, ei1]; simp; omega
    | Enum eids =>
      intro h
      simp only [candN, he] at h ⊢
      obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists
        (enum_uids_into_loop_s s.ets.val[i.val].ty eids out 0#usize (by simp) (by simp; omega))
      simp only [template.enum_uids_into, ho1, hi1, Std.bind_ok]
      have := ih o1 i1 (by omega) (by rw [eo1, ei1]; simp; omega) (by omega)
      refine WP.spec_mono this ?_
      intro r ⟨hr1, hr2⟩; refine ⟨hr1, ?_⟩; rw [hr2, eo1, ei1]; simp; omega

theorem slot_candidates_loop1_s (v : alloc.vec.Vec types.ActsEntry) :
    ∀ (out : alloc.vec.Vec types.Uid) (j : Usize), j.val ≤ v.val.length →
      out.val.length + (v.val.length - j.val) ≤ Usize.max →
      template.slot_candidates_loop1 v out j ⦃ _ => True ⦄ := by
  have hl := vec_len_le v
  intro out i hi h
  induction hm : v.val.length - i.val generalizing out i with
  | zero =>
    rw [template.slot_candidates_loop1.eq_1]
    have : ¬ i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.slot_candidates_loop1.eq_1]
    have hlt : i < alloc.vec.Vec.len v := by rw [usize_lt_len]; omega
    have hlt' : i.val < v.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok v i hlt']
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (v.val[i.val]).uid (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [Std.bind_ok, clone_uid_total, ho1, hi1]
    exact ih o1 i1 (by omega) (by rw [eo1]; simp; omega) (by omega)

theorem candN_eq_l (f : String) : ∀ {l0 : List types.EtsEntry}
    {l : List (Cedar.Spec.EntityType × Cedar.Validation.EntitySchemaEntry)},
    List.Forall₂ (fun (e : types.EtsEntry) (p : Cedar.Spec.EntityType × Cedar.Validation.EntitySchemaEntry) =>
      RName e.ty p.1 ∧ REntry e.entry p.2) l0 l →
    candN l0 = (l.flatMap (candF f)).length
  | _, _, .nil => rfl
  | a :: _, (ty, e') :: _, .cons h hs => by
    obtain ⟨_, hen⟩ := h
    simp only [candN, List.flatMap_cons, List.length_append, candN_eq_l f hs]
    revert hen
    cases a.entry <;> cases e' <;> intro hen <;> simp only [REntry] at hen
    · simp [candF]
    · simp [candF, hen.length_eq]; rfl

theorem candN_eq {ets : alloc.vec.Vec types.EtsEntry} {ets' : Cedar.Validation.EntitySchema}
    (he : REts ets ets') (f : String) :
    candN ets.val = (ets'.toList.flatMap (candF f)).length := candN_eq_l f he

theorem slotCandidates_eq (s' : Cedar.Validation.Schema) :
    Cedarc.slotCandidates s' = s'.ets.toList.flatMap (candF (Cedarc.freshEid s')) ++
      s'.acts.toList.map (·.1) := by
  unfold Cedarc.slotCandidates
  dsimp only
  congr 2
  funext p
  obtain ⟨ty, e⟩ := p
  cases e <;> rfl

theorem candN_acts {s : types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s') :
    candN s.ets.val + s.acts.val.length = (Cedarc.slotCandidates s').length := by
  rw [slotCandidates_eq, List.length_append, List.length_map, ← candN_eq hs.1, hs.2.length_eq]

/-- `slot_candidates s` returns `ok` when `freshEid` and `slotCandidates` of the Lean schema fit. -/
theorem slot_candidates_s {s : types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (hf : (Cedarc.freshEid s').length ≤ Usize.max)
    (h : (Cedarc.slotCandidates s').length ≤ Usize.max) :
    template.slot_candidates s ⦃ _ => True ⦄ := by
  unfold template.slot_candidates
  obtain ⟨v, hv, -⟩ := spec_ok_exists (fresh_eid_s hs hf)
  rw [← candN_acts hs] at h
  obtain ⟨⟨a, out⟩, ho, ea, eo⟩ := spec_ok_exists
    (slot_candidates_loop0_s s v (alloc.vec.Vec.new types.Uid) 0#usize (by simp) (by simp; omega))
  simp only at ea eo
  subst ea
  simp only [hv, alloc.rc.Rc.new, Std.bind_ok, ho]
  exact slot_candidates_loop1_s _ out 0#usize (by simp) (by simp at eo ⊢; omega)

/-! ### `candidate_envs` -/

@[local step] theorem slot_env1_s (s : alloc.vec.Vec Std.U8) (u : types.Uid) :
    template.slot_env1 s u ⦃ _ => True ⦄ := by
  unfold template.slot_env1
  obtain ⟨o, ho, -⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × types.Uid)) (s, u)
    (by simp; scalar_tac)
  simp [clone_bytes_total, clone_uid_total, ho]

@[local step] theorem slot_env2_s (s : alloc.vec.Vec Std.U8) (u : types.Uid) (s2 : alloc.vec.Vec Std.U8)
    (u2 : types.Uid) : template.slot_env2 s u s2 u2 ⦃ _ => True ⦄ := by
  unfold template.slot_env2
  have hm : (0 : Nat) < Usize.max := by scalar_tac
  have h1 : (1 : Nat) < Usize.max := by have := usize_max_ge; scalar_tac
  obtain ⟨b, hb, -⟩ := spec_ok_exists (canon_bytes_lt_spec s s2)
  simp only [hb, Std.bind_ok, clone_bytes_total, clone_uid_total]
  split
  · obtain ⟨o, ho, eo⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × types.Uid)) (s, u)
      (by simp; omega)
    obtain ⟨o2, ho2, -⟩ := push_ok o (s2, u2) (by rw [eo]; simp; omega)
    simp [ho, ho2]
  · obtain ⟨b1, hb1, -⟩ := spec_ok_exists (canon_bytes_lt_spec s2 s)
    simp only [hb1, Std.bind_ok]
    split
    · obtain ⟨o, ho, eo⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × types.Uid)) (s2, u2)
        (by simp; omega)
      obtain ⟨o2, ho2, -⟩ := push_ok o (s, u) (by rw [eo]; simp; omega)
      simp [ho, ho2]
    · obtain ⟨o, ho, eo⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × types.Uid)) (s, u)
        (by simp; omega)
      simp [ho]

theorem slot_envs1_loop_s (s : alloc.vec.Vec Std.U8) (cs : alloc.vec.Vec types.Uid) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))) (i : Usize),
      i.val ≤ cs.val.length → out.val.length + (cs.val.length - i.val) ≤ Usize.max →
      template.slot_envs1_loop s cs out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le cs
  intro out i hi h
  induction hm : cs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.slot_envs1_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.slot_envs1_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok cs i hlt']
    obtain ⟨v, hv, -⟩ := spec_ok_exists (slot_env1_s s cs.val[i.val])
    obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [Std.bind_ok, hv, ho1, hi1]
    exact ih o1 i1 (by omega) (by rw [eo1]; simp; omega) (by omega)

theorem slot_envs2_into_loop_s (s : alloc.vec.Vec Std.U8) (u : types.Uid) (s2 : alloc.vec.Vec Std.U8)
    (cs : alloc.vec.Vec types.Uid) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))) (i : Usize),
      i.val ≤ cs.val.length → out.val.length + (cs.val.length - i.val) ≤ Usize.max →
      template.slot_envs2_into_loop s u s2 cs out i ⦃ r =>
        r.val.length = out.val.length + (cs.val.length - i.val) ⦄ := by
  have hl := vec_len_le cs
  intro out i hi h
  induction hm : cs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.slot_envs2_into_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.slot_envs2_into_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok cs i hlt']
    obtain ⟨v, hv, -⟩ := spec_ok_exists (slot_env2_s s u s2 cs.val[i.val])
    obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [Std.bind_ok, hv, ho1, hi1]
    refine WP.spec_mono (ih o1 i1 (by omega) (by rw [eo1]; simp; omega) (by omega)) ?_
    intro r hr; rw [hr, eo1]; simp; omega

theorem slot_envs2_loop_s (s s2 : alloc.vec.Vec Std.U8) (cs : alloc.vec.Vec types.Uid) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))) (i : Usize),
      i.val ≤ cs.val.length →
      out.val.length + (cs.val.length - i.val) * cs.val.length ≤ Usize.max →
      template.slot_envs2_loop s s2 cs out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le cs
  intro out i hi h
  induction hm : cs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.slot_envs2_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.slot_envs2_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok cs i hlt']
    have hk : (k + 1) * cs.val.length = k * cs.val.length + cs.val.length := Nat.succ_mul _ _
    have hb : out.val.length + cs.val.length + k * cs.val.length ≤ Usize.max := by
      rw [hm, hk] at h; omega
    obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists
      (slot_envs2_into_loop_s s cs.val[i.val] s2 cs out 0#usize (by simp) (by simp; omega))
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [Std.bind_ok, template.slot_envs2_into, ho1, hi1]
    have e : cs.val.length - i1.val = k := by omega
    exact ih o1 i1 (by omega) (by rw [eo1, e]; simp; omega) (by omega)

/-- `candidate_envs t cs` returns `ok` when the number of slot environments of the Lean
    `candidateEnvs` fits. -/
theorem candidate_envs_s {t : tinput.Template} {t' : Cedar.Spec.Template} (ht : RTemplate t t')
    {cs : alloc.vec.Vec types.Uid} {cs' : List Cedar.Spec.EntityUID}
    (hc : List.Forall₂ RUid cs.val cs')
    (h : (Cedarc.candidateEnvs t' cs').length ≤ Usize.max) :
    template.candidate_envs t cs ⦃ _ => True ⦄ := by
  have hl := hc.length_eq
  have hcl : cs.val.length ≤ Usize.max := vec_len_le cs
  obtain ⟨e', ⟨pst⟩, a', ⟨rst⟩, c'⟩ := t'
  obtain ⟨_, hps, _, hrs, _⟩ := ht
  simp only [ptScope, rtScope] at hps hrs
  unfold template.candidate_envs
  obtain ⟨o, ho, -⟩ := spec_ok_exists (scope_slot_s t.principal_scope)
  obtain ⟨o1, ho1, -⟩ := spec_ok_exists (scope_slot_s t.resource_scope)
  have e1 := scope_slot_rel hps ho
  have e2 := scope_slot_rel hrs ho1
  simp only [ho, ho1, Std.bind_ok]
  unfold Cedarc.candidateEnvs at h
  simp only at h
  cases hx : Cedarc.scopeSlot pst <;> cases hy : Cedarc.scopeSlot rst <;> rw [hx] at e1 h <;>
    rw [hy] at e2 h <;> rcases o with _ | x <;> rcases o1 with _ | y <;>
    simp only [ROpt] at e1 e2 <;> simp only
  · obtain ⟨r, hr, -⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)))
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8 × types.Uid)) (by simp; scalar_tac)
    simp [hr]
  · exact slot_envs1_loop_s y cs _ 0#usize (by simp) (by simp)
  · exact slot_envs1_loop_s x cs _ 0#usize (by simp) (by simp)
  · simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      smul_eq_mul] at h
    exact slot_envs2_loop_s x y cs _ 0#usize (by simp) (by simp; rw [hl]; exact h)

/-- `has_valid_link_with info t s` returns `ok` when `freshEid`, the number of `slotCandidates`
    of the Lean schema, the number of `candidateEnvs` of the Lean template over them, and the
    trueified template fit. -/
theorem has_valid_link_with_s (info : template.TemplateInfo) {t : tinput.Template}
    {t' : Cedar.Spec.Template} (ht : RTemplate t t')
    {s : types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (hf : (Cedarc.freshEid s').length ≤ Usize.max)
    (hc : (Cedarc.slotCandidates s').length ≤ Usize.max)
    (hce : (Cedarc.candidateEnvs t' (Cedarc.slotCandidates s')).length ≤ Usize.max)
    (htp : tpolMeas t ≤ Usize.max) :
    template.has_valid_link_with info t s ⦃ _ => True ⦄ := by
  unfold template.has_valid_link_with
  split
  · obtain ⟨v, hv, -⟩ := spec_ok_exists (slot_candidates_s hs hf hc)
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (candidate_envs_s ht (slot_candidates_rel hs hv) hce)
    simp only [hv, hv1, Std.bind_ok, template.any_link_valid]
    exact any_link_valid_loop_s info t v1 s htp _
  · simp

/-! ### `template_info_live` -/

theorem fail_envs_of_loop_s (envs : alloc.vec.Vec types.Env) (rs : alloc.vec.Vec types.Out) :
    ∀ (out : alloc.vec.Vec types.Env) (i : Usize), out.val.length ≤ i.val →
      template.fail_envs_of_loop envs rs out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le envs
  intro out i ho
  induction hm : envs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.fail_envs_of_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.fail_envs_of_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    have hlt' : i.val < envs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hj
      have hj' : i.val < rs.val.length := by rw [usize_lt_len] at hj; exact hj
      rw [index_ok rs i hj']
      obtain ⟨c, hc, -⟩ := spec_ok_exists (check_root_spec 0#usize i rs.val[i.val])
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [Std.bind_ok, hc]
      rcases c with u | e
      · simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)
      · rw [index_ok envs i hlt']
        obtain ⟨o1, ho1, eo1⟩ := push_ok out envs.val[i.val] (by omega)
        simp only [Std.bind_ok, clone_env_total, ho1, hi1]
        exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp

theorem live_envs_of_loop_s (envs : alloc.vec.Vec types.Env) (rs : alloc.vec.Vec types.Out) :
    ∀ (out : alloc.vec.Vec types.Env) (i : Usize), out.val.length ≤ i.val →
      authorizer.live_envs_of_loop envs rs out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le envs
  intro out i ho
  induction hm : envs.val.length - i.val generalizing out i with
  | zero =>
    rw [authorizer.live_envs_of_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [authorizer.live_envs_of_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    have hlt' : i.val < envs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hj
      have hj' : i.val < rs.val.length := by rw [usize_lt_len] at hj; exact hj
      rw [index_ok rs i hj']
      obtain ⟨c, hc, -⟩ := spec_ok_exists (check_root_spec 0#usize i rs.val[i.val])
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [Std.bind_ok, hc]
      rcases c with u | e
      · rw [index_ok envs i hlt']
        obtain ⟨o1, ho1, eo1⟩ := push_ok out envs.val[i.val] (by omega)
        simp only [Std.bind_ok, clone_env_total, ho1, hi1]
        exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
      · simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)
    · simp

/-- `template_info_live t s` returns `ok` when the environments of the schema and the trueified
    template fit. -/
theorem template_info_live_s (t : tinput.Template) (s : types.Schema)
    (he : envCount s.acts.val ≤ Usize.max) (ht : tpolMeas t ≤ Usize.max) :
    authorizer.template_info_live t s ⦃ _ => True ⦄ := by
  unfold authorizer.template_info_live
  obtain ⟨envs, henvs, -⟩ := spec_ok_exists (environments_total s he)
  obtain ⟨⟨m, rs⟩, hrs, -⟩ := spec_ok_exists
    (type_all_in_spec (truePol (alloc.vec.Vec.new Std.U8) t) envs ht)
  obtain ⟨e, hex, -⟩ := spec_ok_exists (policy_to_expr_size (truePol (alloc.vec.Vec.new Std.U8) t))
  obtain ⟨c, hc, -⟩ := spec_ok_exists (check_entities_spec s e)
  obtain ⟨v, hv, -⟩ := spec_ok_exists (fail_envs_of_loop_s envs rs (alloc.vec.Vec.new _) 0#usize (by simp))
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (live_envs_of_loop_s envs rs (alloc.vec.Vec.new _) 0#usize (by simp))
  simp only [trueified_eq, Std.bind_ok, henvs, typing.root_types, hrs, hex, hc,
    template.fail_envs_of, authorizer.live_envs_of, template.is_ok_entities]
  cases c <;> simp [hv, hv1]

/-! ### Slots and the template index -/

@[local step] theorem has_slot_s (t : tinput.Template) : authorizer.has_slot t ⦃ _ => True ⦄ := by
  unfold authorizer.has_slot authorizer.slot_test_of authorizer.is_none_test
  rcases t.principal_scope with _ | (u | x) | (u | x) | n | ⟨n, u | x⟩ <;>
    rcases t.resource_scope with _ | (u' | x') | (u' | x') | n' | ⟨n', u' | x'⟩ <;> simp

theorem find_template_idx_loop_s (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × tinput.Template))
    (id : alloc.vec.Vec Std.U8) (i : Usize) :
    authorizer.find_template_idx_loop ts id i ⦃ _ => True ⦄ := by
  have := vec_len_le ts
  induction hm : ts.val.length - i.val generalizing i with
  | zero => rw [authorizer.find_template_idx_loop.eq_1]; tot
  | succ k ih => rw [authorizer.find_template_idx_loop.eq_1]; tot

/-! ### `restrict.clone_mexpr` -/

theorem clone_ann_eq (a : types.Ann) : restrict.clone_ann a = ok a := by
  unfold restrict.clone_ann
  cases a <;> simp [alloc.rc.Rc.Insts.CoreCloneClone.clone]

theorem clone_anns_eq (a : alloc.vec.Vec types.Ann) : restrict.clone_anns a = ok a := by
  unfold restrict.clone_anns
  have : alloc.vec.Vec.with_capacity types.Ann (alloc.vec.Vec.len a) = alloc.vec.Vec.new types.Ann := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  simp only [this]
  exact clone_loop_total a restrict.clone_ann (fun j _ => clone_ann_eq _) (restrict.clone_anns_loop a)
    (fun out i => by rw [restrict.clone_anns_loop.eq_1])

theorem clone_mexpr_eq_n : ∀ (n : Nat) (m : types.MTypedExpr), msz m < n →
    restrict.clone_mexpr m = ok m
  | 0, _, h => by omega
  | n + 1, m, hn => by
    have IH := clone_mexpr_eq_n n
    rw [restrict.clone_mexpr.eq_def]
    cases m with
    | Lit p a => simp [clone_prim_total, clone_anns_eq]
    | Var v a => simp [clone_var_total, clone_anns_eq]
    | Ite x y z a =>
      simp only [msz] at hn
      simp [IH x (by omega), IH y (by omega), IH z (by omega), clone_anns_eq]
    | And x y a =>
      simp only [msz] at hn
      simp [IH x (by omega), IH y (by omega), clone_anns_eq]
    | Or x y a =>
      simp only [msz] at hn
      simp [IH x (by omega), IH y (by omega), clone_anns_eq]
    | UnaryApp o x a =>
      simp only [msz] at hn
      simp [clone_unary_op_total, IH x (by omega), clone_anns_eq]
    | BinaryApp o x y a =>
      simp only [msz] at hn
      simp [clone_binary_op_total, IH x (by omega), IH y (by omega), clone_anns_eq]
    | GetAttr x s1 a =>
      simp only [msz] at hn
      simp [clone_bytes_total, IH x (by omega), clone_anns_eq]
    | HasAttr x s1 a =>
      simp only [msz] at hn
      simp [clone_bytes_total, IH x (by omega), clone_anns_eq]
    | ExtHasAttr x s1 l a =>
      simp only [msz] at hn
      simp [clone_bytes_total, clone_path_total, IH x (by omega), clone_anns_eq]
    | Set xs a =>
      simp only [msz] at hn
      have : restrict.clone_mexprs xs = ok xs := by
        rw [restrict.clone_mexprs.eq_1]
        have e : alloc.vec.Vec.with_capacity types.MTypedExpr (alloc.vec.Vec.len xs) =
            alloc.vec.Vec.new types.MTypedExpr := by
          simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
        simp only [e]
        exact clone_loop_total xs restrict.clone_mexpr
          (fun j hj => IH _ (by have := mvsz_get xs j hj; omega))
          (restrict.clone_mexprs_loop xs) (fun out i => by rw [restrict.clone_mexprs_loop.eq_1])
      simp [this, clone_anns_eq]
    | Call f xs a =>
      simp only [msz] at hn
      have : restrict.clone_mexprs xs = ok xs := by
        rw [restrict.clone_mexprs.eq_1]
        have e : alloc.vec.Vec.with_capacity types.MTypedExpr (alloc.vec.Vec.len xs) =
            alloc.vec.Vec.new types.MTypedExpr := by
          simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
        simp only [e]
        exact clone_loop_total xs restrict.clone_mexpr
          (fun j hj => IH _ (by have := mvsz_get xs j hj; omega))
          (restrict.clone_mexprs_loop xs) (fun out i => by rw [restrict.clone_mexprs_loop.eq_1])
      simp [clone_ext_fun_total, this, clone_anns_eq]
    | Record axs a =>
      simp only [msz] at hn
      have : restrict.clone_mexpr_rec axs = ok axs := by
        rw [restrict.clone_mexpr_rec.eq_1]
        exact clone_loop_total axs
          (fun p => do
            let v1 ← clone.clone_bytes p.1
            let e1 ← restrict.clone_mexpr p.2
            ok (v1, e1))
          (fun j hj => by
            have := mavsz_get axs j hj
            simp only [clone_bytes_total, IH axs.val[j].2 (by omega), Std.bind_ok])
          (restrict.clone_mexpr_rec_loop axs)
          (fun out i => by
            rw [restrict.clone_mexpr_rec_loop.eq_1]
            split
            · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
            · rfl)
      simp [this, clone_anns_eq]

theorem clone_mexpr_eq (m : types.MTypedExpr) : restrict.clone_mexpr m = ok m :=
  clone_mexpr_eq_n (msz m + 1) m (by omega)

theorem clone_mexprs_eq (xs : alloc.vec.Vec types.MTypedExpr) : restrict.clone_mexprs xs = ok xs := by
  rw [restrict.clone_mexprs.eq_1]
  have e : alloc.vec.Vec.with_capacity types.MTypedExpr (alloc.vec.Vec.len xs) =
      alloc.vec.Vec.new types.MTypedExpr := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  simp only [e]
  exact clone_loop_total xs restrict.clone_mexpr (fun j _ => clone_mexpr_eq _)
    (restrict.clone_mexprs_loop xs) (fun out i => by rw [restrict.clone_mexprs_loop.eq_1])

/-! ### Linking, link rows, link heads, forbids -/

@[local step] theorem uid_or_slot_link_s (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))
    (e : tinput.UidOrSlot) : tinput.uid_or_slot_link env e ⦃ _ => True ⦄ := by
  unfold tinput.uid_or_slot_link; tot2

@[local step] theorem scope_template_link_s (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))
    (st : tinput.ScopeTemplate) : tinput.scope_template_link env st ⦃ _ => True ⦄ := by
  unfold tinput.scope_template_link; tot2

@[local step] theorem template_link_s (t : tinput.Template) (id : alloc.vec.Vec Std.U8)
    (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) :
    tinput.template_link t id env ⦃ _ => True ⦄ := by
  unfold tinput.template_link; tot2

theorem link_with_loop_s (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × tinput.Template))
    (l : tinput.TemplateLinkedPolicy) (i : Usize) : tinput.link_with_loop ts l i ⦃ _ => True ⦄ := by
  have := vec_len_le ts
  induction hm : ts.val.length - i.val generalizing i with
  | zero => rw [tinput.link_with_loop.eq_1]; tot
  | succ k ih => rw [tinput.link_with_loop.eq_1]; tot

theorem link_all_loop_s (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × tinput.Template))
    (ls : alloc.vec.Vec tinput.TemplateLinkedPolicy) :
    ∀ (out : alloc.vec.Vec types.Policy) (i : Usize), out.val.length ≤ i.val →
      tinput.link_all_loop ts ls out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le ls
  intro out i ho
  induction hm : ls.val.length - i.val generalizing out i with
  | zero =>
    rw [tinput.link_all_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [tinput.link_all_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    have hlt' : i.val < ls.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ls i hlt']
    obtain ⟨r, hr, -⟩ := spec_ok_exists (link_with_loop_s ts ls.val[i.val] 0#usize)
    simp only [Std.bind_ok, tinput.link_with, hr]
    rcases r with p | e
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out p (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp

theorem tinput_linked_s (inp : tinput.TInput) : tinput.tinput_linked inp ⦃ _ => True ⦄ := by
  unfold tinput.tinput_linked tinput.link_all
  exact link_all_loop_s _ _ _ 0#usize (by simp)

theorem forbids_as_permits_loop_s (ps : alloc.vec.Vec types.Policy)
    (ms : alloc.vec.Vec types.MTypedExpr) :
    ∀ (out : alloc.vec.Vec (types.Policy × types.MTypedExpr)) (i : Usize), out.val.length ≤ i.val →
      authorizer.forbids_as_permits_loop ps ms out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le ps
  intro out i ho
  induction hm : ps.val.length - i.val generalizing out i with
  | zero =>
    rw [authorizer.forbids_as_permits_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [authorizer.forbids_as_permits_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
    have hlt' : i.val < ps.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hj
      have hj' : i.val < ms.val.length := by rw [usize_lt_len] at hj; exact hj
      rw [index_ok ps i hlt']
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [Std.bind_ok]
      cases ps.val[i.val].effect with
      | Permit => simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)
      | Forbid =>
        rw [index_ok ms i hj']
        obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ ps.val[i.val] with effect := types.Effect.Permit },
          ms.val[i.val]) (by omega)
        simp only [clone_policy_total, clone_mexpr_eq, Std.bind_ok, ho1, hi1]
        exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp

@[local step] theorem link_row_s (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × tinput.Template)) (li : Usize)
    (l : tinput.TemplateLinkedPolicy) : authorizer.link_row ts li l ⦃ _ => True ⦄ := by
  unfold authorizer.link_row
  obtain ⟨o, ho, -⟩ := spec_ok_exists (find_template_idx_loop_s ts l.template_id 0#usize)
  simp only [authorizer.find_template_idx, ho, Std.bind_ok]
  have h1 : (0 : Nat) < Usize.max := by scalar_tac
  have h2 : (1 : Nat) < Usize.max := by have := usize_max_ge; scalar_tac
  rcases o with _ | k
  · simp [clone_bytes_total]
  · simp only
    split
    · simp [clone_bytes_total]
    · rename_i hk
      have hk' : k.val < ts.val.length := by
        simp only [ge_iff_le, UScalar.le_equiv, not_le] at hk; simpa [alloc.vec.Vec.len] using hk
      rw [index_ok ts k hk', Std.bind_ok]
      generalize ts.val[k.val] = x0
      obtain ⟨v0, t0⟩ := x0
      tot2

theorem link_rows_loop_s (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × tinput.Template))
    (ls : alloc.vec.Vec tinput.TemplateLinkedPolicy) :
    ∀ (out : alloc.vec.Vec bytecode.PLink) (i : Usize), out.val.length ≤ i.val →
      authorizer.link_rows_loop ts ls out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le ls
  intro out i ho
  induction hm : ls.val.length - i.val generalizing out i with
  | zero =>
    rw [authorizer.link_rows_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [authorizer.link_rows_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    have hlt' : i.val < ls.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ls i hlt']
    obtain ⟨r, hr, -⟩ := spec_ok_exists (link_row_s ts i ls.val[i.val])
    simp only [Std.bind_ok, hr]
    rcases r with p | e
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out p (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp

theorem link_heads_loop_s (links : alloc.vec.Vec bytecode.PLink)
    (tpls : alloc.vec.Vec bytecode.PTemplate) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (i : Usize),
      i.val ≤ links.val.length → out.val.length + (links.val.length - i.val) ≤ Usize.max →
      authorizer.link_heads_loop links tpls out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le links
  intro out i hi ho
  induction hm : links.val.length - i.val generalizing out i with
  | zero =>
    rw [authorizer.link_heads_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len links := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [authorizer.link_heads_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len links := by rw [usize_lt_len]; omega
    have hlt' : i.val < links.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok links i hlt', Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    split
    · rename_i hk
      have hk' : links.val[i.val].tpl.val < tpls.val.length := by
        rw [usize_lt_len] at hk; exact hk
      rw [index_ok tpls _ hk']
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (links.val[i.val].id, tpls.val[links.val[i.val].tpl.val].effect)
        (by omega)
      simp only [clone_bytes_total, clone_effect_total, Std.bind_ok, ho1, hi1]
      exact ih o1 i1 (by omega) (by rw [eo1]; simp; omega) (by omega)
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out (links.val[i.val].id, types.Effect.Permit) (by omega)
      simp only [clone_bytes_total, Std.bind_ok, ho1, hi1]
      exact ih o1 i1 (by omega) (by rw [eo1]; simp; omega) (by omega)

/-! ### The link types -/

theorem any_same_ty_loop_s (bs : alloc.vec.Vec types.Uid) (a : types.Uid) (i : Usize) :
    template.any_same_ty_loop bs a i ⦃ _ => True ⦄ := by
  have := vec_len_le bs
  induction hm : bs.val.length - i.val generalizing i with
  | zero => rw [template.any_same_ty_loop.eq_1]; tot
  | succ k ih => rw [template.any_same_ty_loop.eq_1]; tot

theorem erase_dups_ty_loop_s (xs : alloc.vec.Vec types.Uid) :
    ∀ (out : alloc.vec.Vec types.Uid) (i : Usize), out.val.length ≤ i.val →
      template.erase_dups_ty_loop xs out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le xs
  intro out i ho
  induction hm : xs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.erase_dups_ty_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.erase_dups_ty_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
    have hlt' : i.val < xs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok xs i hlt', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (any_same_ty_loop_s out xs.val[i.val] 0#usize)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [template.any_same_ty, hb, Std.bind_ok]
    split
    · simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out xs.val[i.val] (by omega)
      simp only [clone_uid_total, Std.bind_ok, ho1, hi1]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)

theorem valid_uids_loop_s (cs : alloc.vec.Vec types.Uid) (s : types.Schema) :
    ∀ (out : alloc.vec.Vec types.Uid) (i : Usize), out.val.length ≤ i.val →
      template.valid_uids_loop cs s out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le cs
  intro out i ho
  induction hm : cs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.valid_uids_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.valid_uids_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len cs := by rw [usize_lt_len]; omega
    have hlt' : i.val < cs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok cs i hlt', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (slot_uid_valid_s cs.val[i.val] s)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [hb, Std.bind_ok]
    split
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out cs.val[i.val] (by omega)
      simp only [clone_uid_total, Std.bind_ok, ho1, hi1]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)

/-- `type_candidates s` returns `ok` under the bounds of `slot_candidates_s`. -/
theorem type_candidates_s {s : types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (hf : (Cedarc.freshEid s').length ≤ Usize.max)
    (h : (Cedarc.slotCandidates s').length ≤ Usize.max) :
    template.type_candidates s ⦃ _ => True ⦄ := by
  unfold template.type_candidates
  obtain ⟨v, hv, -⟩ := spec_ok_exists (slot_candidates_s hs hf h)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (valid_uids_loop_s v s (alloc.vec.Vec.new _) 0#usize (by simp))
  obtain ⟨v2, hv2, -⟩ := spec_ok_exists (erase_dups_ty_loop_s v1 (alloc.vec.Vec.new _) 0#usize (by simp))
  simp [hv, template.valid_uids, hv1, template.erase_dups_ty, hv2]

@[local step] theorem slot_ids_s (t : tinput.Template) : template.slot_ids t ⦃ r => r.val.length ≤ 2 ⦄ := by
  unfold template.slot_ids
  obtain ⟨o, ho, -⟩ := spec_ok_exists (scope_slot_s t.principal_scope)
  obtain ⟨o1, ho1, -⟩ := spec_ok_exists (scope_slot_s t.resource_scope)
  have h1 : (0 : Nat) < Usize.max := by scalar_tac
  have h2 : (1 : Nat) < Usize.max := by have := usize_max_ge; scalar_tac
  simp only [ho, ho1, Std.bind_ok]
  rcases o with _ | x <;> rcases o1 with _ | y <;> simp only
  · simp
  · obtain ⟨w, hw, ew⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) y (by simp; omega)
    simp [hw, ew]
  · obtain ⟨w, hw, ew⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) x (by simp; omega)
    simp [hw, ew]
  · obtain ⟨w, hw, ew⟩ := push_ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) x (by simp; omega)
    obtain ⟨w2, hw2, ew2⟩ := push_ok w y (by rw [ew]; simp; omega)
    simp [hw, hw2, ew2, ew]

/-- `too_many_candidates t s` returns `ok` when `freshEid` and `slotCandidates` of the Lean schema
    fit. -/
theorem too_many_candidates_s (t : tinput.Template) {s : types.Schema} {s' : Cedar.Validation.Schema}
    (hs : RSchema s s') (hf : (Cedarc.freshEid s').length ≤ Usize.max)
    (h : (Cedarc.slotCandidates s').length ≤ Usize.max) :
    template.too_many_candidates t s ⦃ _ => True ⦄ := by
  unfold template.too_many_candidates
  obtain ⟨v, hv, -⟩ := spec_ok_exists (slot_ids_s t)
  obtain ⟨c, hc, -⟩ := spec_ok_exists (slot_candidates_s hs hf h)
  simp only [hv, Std.bind_ok]
  split
  · simp
  · simp only [hc, Std.bind_ok]; split <;> simp

theorem slot_types_loop_s (senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))
    (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ (out : alloc.vec.Vec types.Name) (i : Usize), out.val.length ≤ i.val →
      template.slot_types_loop senv ids out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le ids
  intro out i ho
  induction hm : ids.val.length - i.val generalizing out i with
  | zero =>
    rw [template.slot_types_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ids := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.slot_types_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ids := by rw [usize_lt_len]; omega
    have hlt' : i.val < ids.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok ids i hlt', Std.bind_ok]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (slot_env_find_spec senv ids.val[i.val])
    simp only [ho, Std.bind_ok]
    rcases o with _ | u
    · simp
    · obtain ⟨o1, ho1, eo1⟩ := push_ok out u.ty (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)

@[local step] theorem slot_types_s (t : tinput.Template)
    (senv : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)) :
    template.slot_types t senv ⦃ _ => True ⦄ := by
  unfold template.slot_types
  obtain ⟨ids, hids, -⟩ := spec_ok_exists (slot_ids_s t)
  simp only [hids, Std.bind_ok]
  exact slot_types_loop_s senv ids _ 0#usize (by simp)

theorem link_types_with_loop_s (info : template.TemplateInfo) (t : tinput.Template) (s : types.Schema)
    (envs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)))
    (ht : tpolMeas t ≤ Usize.max) :
    ∀ (out : alloc.vec.Vec (alloc.vec.Vec types.Name)) (i : Usize), out.val.length ≤ i.val →
      template.link_types_with_loop info t s envs out i ⦃ _ => True ⦄ := by
  have hl := vec_len_le envs
  intro out i ho
  induction hm : envs.val.length - i.val generalizing out i with
  | zero =>
    rw [template.link_types_with_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    simp [this]
  | succ k ih =>
    rw [template.link_types_with_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len envs := by rw [usize_lt_len]; omega
    have hlt' : i.val < envs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok envs i hlt', Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (link_valid_with_s info t envs.val[i.val] s ht)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [hb, Std.bind_ok]
    split
    · obtain ⟨o, hos, -⟩ := spec_ok_exists (slot_types_s t envs.val[i.val])
      simp only [hos, Std.bind_ok]
      rcases o with _ | ts
      · simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)
      · obtain ⟨o1, ho1, eo1⟩ := push_ok out ts (by omega)
        simp only [ho1, hi1, Std.bind_ok]
        exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp only [hi1, Std.bind_ok]; exact ih out i1 (by omega) (by omega)

/-- `link_types_with info t s` returns `ok` when `freshEid`, the number of `slotCandidates` of
    the Lean schema, the number of `candidateEnvs` of the Lean template over `typeCandidates`, and
    the trueified template fit. -/
theorem link_types_with_s (info : template.TemplateInfo) {t : tinput.Template}
    {t' : Cedar.Spec.Template} (ht : RTemplate t t')
    {s : types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (hf : (Cedarc.freshEid s').length ≤ Usize.max)
    (hc : (Cedarc.slotCandidates s').length ≤ Usize.max)
    (hce : (Cedarc.candidateEnvs t' (Cedarc.typeCandidates s')).length ≤ Usize.max)
    (htp : tpolMeas t ≤ Usize.max) :
    template.link_types_with info t s ⦃ _ => True ⦄ := by
  unfold template.link_types_with
  obtain ⟨v, hv, -⟩ := spec_ok_exists (type_candidates_s hs hf hc)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (candidate_envs_s ht (type_candidates_rel hs hv) hce)
  simp only [hv, hv1, Std.bind_ok]
  exact link_types_with_loop_s info t s v1 htp _ 0#usize (by simp)

end CedarcProofs.TplC
