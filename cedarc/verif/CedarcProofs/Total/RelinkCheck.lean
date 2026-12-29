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

import CedarcProofs.Total.RelinkTypes
import CedarcProofs.RelinkCheck

/-!
# Totality of the checks of `relink.rs`

The list searches of `relink.rs` and `schema_decode.rs` return `ok` on every input (no panic and
no overflow): the loops index below the length of the vector they read.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace CedarcProofs


open Lean Elab Tactic in
elab "rl_rw_at" i:ident "at" h:ident : tactic => do
  let n := (Lean.Name.mkNum `_private.CedarcSpec.Exec.Relink 0) ++ `Cedarc ++ i.getId ++ `eq_def
  evalTactic (← `(tactic| rw [$(mkIdent n):ident] at $h:ident))

theorem names_eq_loop_spec (a b : alloc.vec.Vec types.Name) (i : Usize)
    (hl : a.val.length = b.val.length) : eq.names_eq_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [eq.names_eq_loop.eq_1]; tot
  | succ k ih => rw [eq.names_eq_loop.eq_1]; tot
attribute [step] names_eq_loop_spec

@[step] theorem names_eq_spec (a b : alloc.vec.Vec types.Name) : eq.names_eq a b ⦃ _ => True ⦄ := by
  unfold eq.names_eq; tot

theorem contains_bytes_from_loop_spec (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (e : alloc.vec.Vec Std.U8)
    (i : Usize) : relink.contains_bytes_from_loop xs e i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing i with
  | zero => rw [relink.contains_bytes_from_loop.eq_1]; tot
  | succ k ih => rw [relink.contains_bytes_from_loop.eq_1]; tot
attribute [step] contains_bytes_from_loop_spec

theorem contains_bytes_loop_spec (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (e : alloc.vec.Vec Std.U8)
    (i : Usize) : schema_tables.contains_bytes_loop xs e i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing i with
  | zero => rw [schema_tables.contains_bytes_loop.eq_1]; tot
  | succ k ih => rw [schema_tables.contains_bytes_loop.eq_1]; tot
attribute [step] contains_bytes_loop_spec

theorem any_row_id_loop_spec (rows : alloc.vec.Vec bytecode.PLink) (r : alloc.vec.Vec Std.U8)
    (i : Usize) : relink.any_row_id_loop rows r i ⦃ _ => True ⦄ := by
  have := vec_len_le rows
  induction hm : rows.val.length - i.val generalizing i with
  | zero => rw [relink.any_row_id_loop.eq_1]; tot
  | succ k ih => rw [relink.any_row_id_loop.eq_1]; tot
attribute [step] any_row_id_loop_spec

theorem find_raw_template_loop_spec (ts : alloc.vec.Vec relink.RawTemplate) (id : alloc.vec.Vec Std.U8)
    (i : Usize) : relink.find_raw_template_loop ts id i ⦃ _ => True ⦄ := by
  have := vec_len_le ts
  induction hm : ts.val.length - i.val generalizing i with
  | zero => rw [relink.find_raw_template_loop.eq_1]; tot
  | succ k ih => rw [relink.find_raw_template_loop.eq_1]; tot
attribute [step] find_raw_template_loop_spec

theorem sigs_contain_loop_spec (sigs : alloc.vec.Vec (alloc.vec.Vec types.Name))
    (tys : alloc.vec.Vec types.Name) (i : Usize) : relink.sigs_contain_loop sigs tys i ⦃ _ => True ⦄ := by
  have := vec_len_le sigs
  induction hm : sigs.val.length - i.val generalizing i with
  | zero => rw [relink.sigs_contain_loop.eq_1]; tot
  | succ k ih => rw [relink.sigs_contain_loop.eq_1]; tot
attribute [step] sigs_contain_loop_spec

theorem find_ety_loop_spec (ets : alloc.vec.Vec schema_tables.EntityEntry) (ty : types.Name)
    (i : Usize) : schema_decode.find_ety_loop ets ty i ⦃ r => ∀ j, r = some j → j.val < ets.val.length ⦄ := by
  have := vec_len_le ets
  induction hm : ets.val.length - i.val generalizing i with
  | zero => rw [schema_decode.find_ety_loop.eq_1]; tot
  | succ k ih => rw [schema_decode.find_ety_loop.eq_1]; tot
attribute [step] find_ety_loop_spec

theorem any_action_loop_spec (acts : alloc.vec.Vec schema_tables.ActionEntry) (u : types.Uid)
    (i : Usize) : schema_decode.any_action_loop acts u i ⦃ _ => True ⦄ := by
  have := vec_len_le acts
  induction hm : acts.val.length - i.val generalizing i with
  | zero => rw [schema_decode.any_action_loop.eq_1]; tot
  | succ k ih => rw [schema_decode.any_action_loop.eq_1]; tot
attribute [step] any_action_loop_spec

theorem slot_env_find_loop_spec (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))
    (s : alloc.vec.Vec Std.U8) (i : Usize) : tinput.slot_env_find_loop env s i ⦃ _ => True ⦄ := by
  have := vec_len_le env
  induction hm : env.val.length - i.val generalizing i with
  | zero => rw [tinput.slot_env_find_loop.eq_1]; tot
  | succ k ih => rw [tinput.slot_env_find_loop.eq_1]; tot
attribute [step] slot_env_find_loop_spec

@[step] theorem eid_ok_spec (e : schema_tables.Eids) (x : alloc.vec.Vec Std.U8) :
    schema_tables.eid_ok e x ⦃ _ => True ⦄ := by
  unfold schema_tables.eid_ok; tot

@[step] theorem find_ety_spec (ets : alloc.vec.Vec schema_tables.EntityEntry) (ty : types.Name) :
    schema_decode.find_ety ets ty ⦃ r => ∀ j, r = some j → j.val < ets.val.length ⦄ := by
  unfold schema_decode.find_ety; tot

@[step] theorem any_action_spec (acts : alloc.vec.Vec schema_tables.ActionEntry) (u : types.Uid) :
    schema_decode.any_action acts u ⦃ _ => True ⦄ := by
  unfold schema_decode.any_action; tot

@[step] theorem entity_valid_in_spec (cs : schema_tables.CompiledSchema) (u : types.Uid) :
    schema_decode.entity_valid_in cs u ⦃ _ => True ⦄ := by
  unfold schema_decode.entity_valid_in
  tot

@[step] theorem uid_valid_in_spec (cs : schema_tables.CompiledSchema) (u : types.Uid) :
    schema_decode.uid_valid_in cs u ⦃ _ => True ⦄ := by
  unfold schema_decode.uid_valid_in; tot

@[step] theorem slot_env_find_spec (env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid))
    (s : alloc.vec.Vec Std.U8) : tinput.slot_env_find env s ⦃ _ => True ⦄ := by
  unfold tinput.slot_env_find; tot

@[step] theorem sigs_contain_spec (sigs : alloc.vec.Vec (alloc.vec.Vec types.Name))
    (tys : alloc.vec.Vec types.Name) : relink.sigs_contain sigs tys ⦃ _ => True ⦄ := by
  unfold relink.sigs_contain; tot

@[step] theorem contains_bytes_spec (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (e : alloc.vec.Vec Std.U8) :
    schema_tables.contains_bytes xs e ⦃ _ => True ⦄ := by
  unfold schema_tables.contains_bytes; tot

@[step] theorem contains_bytes_from_spec (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (k : Usize)
    (e : alloc.vec.Vec Std.U8) : relink.contains_bytes_from xs k e ⦃ _ => True ⦄ := by
  unfold relink.contains_bytes_from; tot

@[step] theorem any_row_id_spec (rows : alloc.vec.Vec bytecode.PLink) (r : alloc.vec.Vec Std.U8) :
    relink.any_row_id rows r ⦃ _ => True ⦄ := by
  unfold relink.any_row_id; tot

@[step] theorem find_raw_template_spec (ts : alloc.vec.Vec relink.RawTemplate) (id : alloc.vec.Vec Std.U8) :
    relink.find_raw_template ts id ⦃ _ => True ⦄ := by
  unfold relink.find_raw_template; tot

theorem fresh_check_loop_tot {S T K ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {S' T' K' ids' : List String} (hS : List.Forall₂ RStr S.val S')
    (hT : List.Forall₂ RStr T.val T') (hK : List.Forall₂ RStr K.val K')
    (hI : List.Forall₂ RStr ids.val ids') :
    ∀ (m : Nat) (i : Usize), ids'.length - i.val = m →
      (rl% freshCheck) S' T' K' (ids'.drop i.val) = .ok () →
      relink.fresh_check_loop S T K ids i = ok (.Ok ()) := by
  have hl := hI.length_eq
  have hmax := vec_len_le ids
  intro m
  induction m with
  | zero =>
    intro i hm h
    rw [relink.fresh_check_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · rfl
  | succ m ih =>
    intro i hm h
    have hil : i.val < ids'.length := by omega
    have hi : i.val < ids.val.length := by omega
    have hi' : i < alloc.vec.Vec.len ids := by rw [usize_lt_len]; exact hi
    rw [relink.fresh_check_loop.eq_1]
    simp only [hi', ↓reduceIte]
    have ea := forall₂_get hI i.val hi hil
    rw [List.drop_eq_getElem_cons hil] at h
    rl_rw_at freshCheck at h
    dsimp only at h
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    obtain ⟨b, hb, -⟩ := spec_ok_exists (contains_bytes_from_spec ids i2 (ids.val[i.val]'hi))
    have eb := contains_bytes_from_rel hI i2 ea hb
    rw [ei2] at eb
    split at h
    · cases h
    rename_i hb'
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (contains_bytes_spec S (ids.val[i.val]'hi))
    have eb1 := contains_bytes_rel hS ea hb1
    split at h
    · cases h
    rename_i hb1'
    obtain ⟨b2, hb2, -⟩ := spec_ok_exists (contains_bytes_spec T (ids.val[i.val]'hi))
    have eb2 := contains_bytes_rel hT ea hb2
    split at h
    · cases h
    rename_i hb2'
    obtain ⟨b3, hb3, -⟩ := spec_ok_exists (contains_bytes_spec K (ids.val[i.val]'hi))
    have eb3 := contains_bytes_rel hK ea hb3
    split at h
    · cases h
    rename_i hb3'
    have hbf : b = false := by rw [eb]; simpa using hb'
    have hb1f : b1 = false := by rw [eb1]; simpa using hb1'
    have hb2f : b2 = false := by rw [eb2]; simpa using hb2'
    have hb3f : b3 = false := by rw [eb3]; simpa using hb3'
    have := ih i2 (by omega) (by rw [ei2]; exact h)
    simp only [index_ok ids i hi, Std.bind_ok, hi2, hb, hbf, hb1, hb1f, hb2, hb2f, hb3, hb3f,
      Bool.false_eq_true, ↓reduceIte, this]

theorem policy_ids_take_loop_spec (ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (k : Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (ho : out.val.length ≤ i.val) :
    relink.policy_ids_take_loop ps k out i ⦃ _ => True ⦄ := by
  have := vec_len_le ps
  induction hm : ps.val.length - i.val generalizing out i with
  | zero => rw [relink.policy_ids_take_loop.eq_1]; tot
  | succ n ih => rw [relink.policy_ids_take_loop.eq_1]; tot
attribute [step] policy_ids_take_loop_spec

@[step] theorem policy_ids_take_spec (ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Effect)) (k : Usize) :
    relink.policy_ids_take ps k ⦃ _ => True ⦄ := by
  unfold relink.policy_ids_take; tot

theorem raw_template_ids_loop_spec (ts : alloc.vec.Vec relink.RawTemplate)
    (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (ho : out.val.length ≤ i.val) :
    relink.raw_template_ids_loop ts out i ⦃ _ => True ⦄ := by
  have := vec_len_le ts
  induction hm : ts.val.length - i.val generalizing out i with
  | zero => rw [relink.raw_template_ids_loop.eq_1]; tot
  | succ n ih => rw [relink.raw_template_ids_loop.eq_1]; tot
attribute [step] raw_template_ids_loop_spec

@[step] theorem raw_template_ids_spec (ts : alloc.vec.Vec relink.RawTemplate) :
    relink.raw_template_ids ts ⦃ _ => True ⦄ := by
  unfold relink.raw_template_ids; tot

theorem kept_ids_loop_spec (rows : alloc.vec.Vec bytecode.PLink) (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (ho : out.val.length ≤ i.val) :
    relink.kept_ids_loop rows rm out i ⦃ _ => True ⦄ := by
  have hmax := vec_len_le rows
  induction hm : rows.val.length - i.val generalizing out i with
  | zero =>
    rw [relink.kept_ids_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    have hi : i.val < rows.val.length := by omega
    have hi' : i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hi
    rw [relink.kept_ids_loop.eq_1]
    simp only [hi', ↓reduceIte, index_ok rows i hi, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (contains_bytes_spec rm (rows.val[i.val]'hi).id)
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    cases b with
    | true =>
      simp only [hb, Std.bind_ok, ↓reduceIte, hi2]
      exact ih out i2 (by omega) (by omega)
    | false =>
      obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_bytes_spec (rows.val[i.val]'hi).id)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
      simp only [hb, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hv, ho1, hi2]
      exact ih o1 i2 (by rw [eo1]; simp; omega) (by omega)
attribute [step] kept_ids_loop_spec

@[step] theorem kept_ids_spec (rows : alloc.vec.Vec bytecode.PLink) (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    relink.kept_ids rows rm ⦃ _ => True ⦄ := by
  unfold relink.kept_ids; tot

theorem added_ids_loop_spec (a : alloc.vec.Vec tinput.TemplateLinkedPolicy)
    (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (ho : out.val.length ≤ i.val) :
    relink.added_ids_loop a out i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  induction hm : a.val.length - i.val generalizing out i with
  | zero => rw [relink.added_ids_loop.eq_1]; tot
  | succ n ih => rw [relink.added_ids_loop.eq_1]; tot
attribute [step] added_ids_loop_spec

@[step] theorem added_ids_spec (a : alloc.vec.Vec tinput.TemplateLinkedPolicy) :
    relink.added_ids a ⦃ _ => True ⦄ := by
  unfold relink.added_ids; tot

theorem removed_check_loop_tot {rows : alloc.vec.Vec bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R)
    (hall : ∀ x ∈ R, rows'.any (·.id == x) = true) :
    ∀ (m : Nat) (i : Usize), rm.val.length - i.val = m →
      relink.removed_check_loop rows rm i = ok (.Ok ()) := by
  have hl := hR.length_eq
  have hmax := vec_len_le rm
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [relink.removed_check_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rm := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro i hm
    have hi : i.val < rm.val.length := by omega
    have hi' : i < alloc.vec.Vec.len rm := by rw [usize_lt_len]; exact hi
    rw [relink.removed_check_loop.eq_1]
    simp only [hi', ↓reduceIte, index_ok rm i hi, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (any_row_id_spec rows (rm.val[i.val]'hi))
    have eb := any_row_id_rel hr (forall₂_get hR i.val hi (by omega)) hb
    have hx := hall (R[i.val]'(by omega)) (List.getElem_mem (by omega))
    have hbt : b = true := by rw [eb]; exact hx
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    simp only [hb, hbt, Std.bind_ok, ↓reduceIte, hi2]
    have h2 : rm.val.length - i2.val = n := by omega
    exact ih i2 h2

theorem forM_ok_all {α : Type} (f : α → Except String Unit) :
    ∀ (l : List α), l.forM f = .ok () → ∀ x ∈ l, f x = .ok () := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a t ih =>
    intro h x hx
    simp only [List.forM] at h
    cases hfa : f a with
    | error e => rw [hfa] at h; cases h
    | ok u =>
      rw [hfa] at h
      cases hx with
      | head => rw [hfa]
      | tail _ hx => exact ih h x hx

theorem relink_check_tot {sp : relink.Split} {sp' : Split} (hs : RSplit sp sp')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R)
    (h : relinkCheck sp' A R = .ok ()) :
    relink.relink_check sp a rm = ok (.Ok ()) := by
  have hrows := hs.2.2.2.2.2.2.1
  have hpol := hs.2.1
  have ht := hs.2.2.2.2.2.1
  unfold relinkCheck at h
  dsimp only at h
  cases hf : R.forM (fun r => if sp'.links.rows.any (·.id == r) = true then Except.ok ()
      else Except.error s!"link {r} is not in the compiled policy set") with
  | error e => rw [hf] at h; cases h
  | ok u =>
    rw [hf] at h
    have hall : ∀ x ∈ R, sp'.links.rows.any (·.id == x) = true := by
      intro x hx
      have := forM_ok_all _ R hf x hx
      simpa using this
    have hrc := removed_check_loop_tot hrows hR hall rm.val.length 0#usize (by simp)
    obtain ⟨ns, hns, ens⟩ := nat_sub_ex (alloc.vec.Vec.len sp.policies) (alloc.vec.Vec.len sp.links.rows)
    obtain ⟨v, hv, -⟩ := spec_ok_exists (policy_ids_take_spec sp.policies ns)
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (raw_template_ids_spec sp.links.templates)
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (kept_ids_spec sp.links.rows rm)
    obtain ⟨v3, hv3, -⟩ := spec_ok_exists (added_ids_spec a)
    have ens' : ns.val = sp'.policies.length - sp'.links.rows.length := by
      rw [ens]
      simp [alloc.vec.Vec.len, hpol.length_eq, hrows.length_eq]
    have e1 := policy_ids_take_rel hpol ns hv
    have e2 := raw_template_ids_rel ht hv1
    have e3 := kept_ids_rel hrows hR hv2
    have e4 := added_ids_rel ha hv3
    rw [← ens'] at h
    have hfc := fresh_check_loop_tot e1 e2 e3 e4 (A.map (·.id)).length 0#usize (by simp) (by simpa using h)
    unfold relink.relink_check
    have hrc' : relink.removed_check sp.links.rows rm = ok (.Ok ()) := hrc
    have hfc' : relink.fresh_check v v1 v2 v3 = ok (.Ok ()) := hfc
    simp only [hrc', Std.bind_ok, hns, hv, hv1, hv2, hv3, hfc']

end CedarcProofs
