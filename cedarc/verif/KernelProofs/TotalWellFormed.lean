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
import KernelProofs.TotalTables

/-!
# Totality of `schema_wf`

`schema_wf_rel` (`WellFormed.lean`) relates both results of `schema_wf` to those of
`Schema.validateWellFormed`, so the only gap is that `schema_wf` returns at all. It does
when the environments that `validate::environments` builds fit in a `Vec`: `envCount` counts
them on the kernel schema, and `envCount_eq` is the number of environments of the Lean schema.
The other functions of `wellformed.rs` push only onto vectors of error values or copies.
-/
open Aeneas Aeneas.Std Result
namespace KernelProofs
open cedarc_kernel

/-- `induction` on the iterations left of a loop over `v` from `i`, then `tot2` on both cases. -/
macro "loop_tot" v:term:max i:ident eq:ident : tactic => `(tactic| (
  induction hm : ($v).val.length - ($i).val generalizing $i:ident with
  | zero => rw [$eq:ident]; split <;> (try (exfalso; simp_all; scalar_tac)) <;> tot2
  | succ k ih => rw [$eq:ident]; tot2))

@[step] theorem rc_deref_spec {T : Type} (A : Type) (x : alloc.rc.Rc T) :
    alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref A x ⦃ r => r = x ⦄ := by
  simp [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref]

@[step] theorem rc_new_spec {T : Type} (x : T) : alloc.rc.Rc.new x ⦃ r => r = x ⦄ := by
  simp [alloc.rc.Rc.new]

@[step] theorem rc_clone_spec {T A : Type} (i : core.alloc.AllocatorClone A) (x : alloc.rc.Rc T) :
    alloc.rc.Rc.Insts.CoreCloneClone.clone i x ⦃ r => r = x ⦄ := by
  simp [alloc.rc.Rc.Insts.CoreCloneClone.clone]

theorem uid_eq_spec (a b : types.Uid) : eq.uid_eq a b ⦃ _ => True ⦄ := by
  unfold eq.uid_eq; tot

attribute [step] uid_eq_spec

theorem uids_contain_loop_spec (us : alloc.vec.Vec types.Uid) (u : types.Uid) (i : Usize) :
    lookup.uids_contain_loop us u i ⦃ _ => True ⦄ := by
  loop_tot us i lookup.uids_contain_loop.eq_1

theorem find_acts_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (u : types.Uid) (i : Usize) :
    lookup.find_acts_loop acts u i ⦃ r => ∀ j, r = some j → j.val < acts.val.length ⦄ := by
  loop_tot acts i lookup.find_acts_loop.eq_1

theorem names_contain_loop_spec (ns : alloc.vec.Vec types.Name) (n : types.Name) (i : Usize) :
    lookup.names_contain_loop ns n i ⦃ _ => True ⦄ := by
  loop_tot ns i lookup.names_contain_loop.eq_1

theorem action_type_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (n : types.Name) (i : Usize) :
    lookup.action_type_loop acts n i ⦃ _ => True ⦄ := by
  loop_tot acts i lookup.action_type_loop.eq_1

attribute [step] uids_contain_loop_spec find_acts_loop_spec names_contain_loop_spec action_type_loop_spec
  find_ets_loop_spec

@[step] theorem find_ets_spec (ets : alloc.vec.Vec types.EtsEntry) (n : types.Name) :
    lookup.find_ets ets n ⦃ _ => True ⦄ := find_ets_loop_spec ets n 0#usize

@[step] theorem action_type_spec (acts : alloc.vec.Vec types.ActsEntry) (n : types.Name) :
    lookup.action_type acts n ⦃ _ => True ⦄ := by
  unfold lookup.action_type; tot

@[step] theorem ets_contain_spec (ets : alloc.vec.Vec types.EtsEntry) (n : types.Name) :
    validate.ets_contain ets n ⦃ _ => True ⦄ := by
  unfold validate.ets_contain; tot2

theorem acts_contain_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (u : types.Uid) (i : Usize) :
    lookup.acts_contain_loop acts u i ⦃ _ => True ⦄ := by
  loop_tot acts i lookup.acts_contain_loop.eq_1

@[step] theorem acts_contain_spec (acts : alloc.vec.Vec types.ActsEntry) (u : types.Uid) :
    lookup.acts_contain acts u ⦃ _ => True ⦄ := acts_contain_loop_spec acts u 0#usize

theorem fields_sorted_loop_spec (a : alloc.vec.Vec types.Field) (i : Usize) (h0 : 0 < i.val) :
    wellformed.fields_sorted_loop a i ⦃ _ => True ⦄ := by
  loop_tot a i wellformed.fields_sorted_loop.eq_1

theorem names_sorted_loop_spec (a : alloc.vec.Vec types.Name) (i : Usize) (h0 : 0 < i.val) :
    wellformed.names_sorted_loop a i ⦃ _ => True ⦄ := by
  loop_tot a i wellformed.names_sorted_loop.eq_1

theorem eids_sorted_loop_spec (a : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (h0 : 0 < i.val) :
    wellformed.eids_sorted_loop a i ⦃ _ => True ⦄ := by
  loop_tot a i wellformed.eids_sorted_loop.eq_1

theorem ets_sorted_loop_spec (a : alloc.vec.Vec types.EtsEntry) (i : Usize) (h0 : 0 < i.val) :
    wellformed.ets_sorted_loop a i ⦃ _ => True ⦄ := by
  loop_tot a i wellformed.ets_sorted_loop.eq_1

theorem acts_sorted_loop_spec (a : alloc.vec.Vec types.ActsEntry) (i : Usize) (h0 : 0 < i.val) :
    wellformed.acts_sorted_loop a i ⦃ _ => True ⦄ := by
  loop_tot a i wellformed.acts_sorted_loop.eq_1

attribute [step] fields_sorted_loop_spec names_sorted_loop_spec eids_sorted_loop_spec ets_sorted_loop_spec
  acts_sorted_loop_spec

theorem uids_subset_loop_spec (a b : alloc.vec.Vec types.Uid) (i : Usize) :
    wellformed.uids_subset_loop a b i ⦃ _ => True ⦄ := by
  loop_tot a i wellformed.uids_subset_loop.eq_1

attribute [step] uids_subset_loop_spec

theorem transitive_from_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (i j : Usize)
    (hi : i.val < acts.val.length) : wellformed.transitive_from_loop acts i j ⦃ _ => True ⦄ := by
  loop_tot acts j wellformed.transitive_from_loop.eq_1

attribute [step] transitive_from_loop_spec

theorem transitive_action_hierarchy_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (i : Usize) :
    wellformed.transitive_action_hierarchy_loop acts i ⦃ _ => True ⦄ := by
  loop_tot acts i wellformed.transitive_action_hierarchy_loop.eq_1

theorem acyclic_action_hierarchy_loop_spec (acts : alloc.vec.Vec types.ActsEntry) (i : Usize) :
    wellformed.acyclic_action_hierarchy_loop acts i ⦃ _ => True ⦄ := by
  loop_tot acts i wellformed.acyclic_action_hierarchy_loop.eq_1

theorem ancestors_actions_loop_spec (env : types.Env) (us : alloc.vec.Vec types.Uid) (i : Usize) :
    wellformed.ancestors_actions_loop env us i ⦃ _ => True ⦄ := by
  loop_tot us i wellformed.ancestors_actions_loop.eq_1

theorem ancestors_declared_loop_spec (env : types.Env) (ns : alloc.vec.Vec types.Name) (i : Usize) :
    wellformed.ancestors_declared_loop env ns i ⦃ _ => True ⦄ := by
  loop_tot ns i wellformed.ancestors_declared_loop.eq_1

attribute [step] transitive_action_hierarchy_loop_spec acyclic_action_hierarchy_loop_spec
  ancestors_actions_loop_spec ancestors_declared_loop_spec

theorem entity_type_wf_spec (env : types.Env) (n : types.Name) :
    wellformed.entity_type_wf env n ⦃ _ => True ⦄ := by
  unfold wellformed.entity_type_wf; tot2

attribute [step] entity_type_wf_spec

theorem entity_types_wf_loop_spec (env : types.Env) (ns : alloc.vec.Vec types.Name) (i : Usize) :
    wellformed.entity_types_wf_loop env ns i ⦃ _ => True ⦄ := by
  loop_tot ns i wellformed.entity_types_wf_loop.eq_1

attribute [step] entity_types_wf_loop_spec

/-! ### Types -/

@[step] theorem fields_sorted_spec (a : alloc.vec.Vec types.Field) :
    wellformed.fields_sorted a ⦃ _ => True ⦄ := by
  unfold wellformed.fields_sorted; tot

@[step] theorem names_sorted_spec (a : alloc.vec.Vec types.Name) :
    wellformed.names_sorted a ⦃ _ => True ⦄ := by
  unfold wellformed.names_sorted; tot

@[step] theorem eids_sorted_spec (a : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    wellformed.eids_sorted a ⦃ _ => True ⦄ := by
  unfold wellformed.eids_sorted; tot

@[step] theorem ets_sorted_spec (a : alloc.vec.Vec types.EtsEntry) :
    wellformed.ets_sorted a ⦃ _ => True ⦄ := by
  unfold wellformed.ets_sorted; tot

@[step] theorem acts_sorted_spec (a : alloc.vec.Vec types.ActsEntry) :
    wellformed.acts_sorted a ⦃ _ => True ⦄ := by
  unfold wellformed.acts_sorted; tot

/-- A loop over the fields that calls a function that returns on each field. -/
theorem fields_loop_total {β : Type} (fs : alloc.vec.Vec types.Field)
    (g : types.CedarType → Result (core.result.Result Unit β))
    (hg : ∀ f ∈ fs.val, g f.ty ⦃ _ => True ⦄)
    (L : Usize → Result (core.result.Result Unit β))
    (hL : ∀ i, L i = if i < alloc.vec.Vec.len fs then (do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice types.Field) fs i
        let r ← g f.ty
        match r with
        | core.result.Result.Ok _ => do let i2 ← i + 1#usize; L i2
        | core.result.Result.Err _ => ok r) else ok (core.result.Result.Ok ())) :
    ∀ i, L i ⦃ _ => True ⦄ := by
  intro i
  have := vec_len_le fs
  induction hm : fs.val.length - i.val generalizing i with
  | zero =>
    rw [hL]; split
    · rename_i h; rw [usize_lt_len] at h; omega
    · simp
  | succ m ih =>
    rw [hL]; split
    · rename_i h; rw [usize_lt_len] at h
      rw [index_ok _ _ h, Std.bind_ok]
      obtain ⟨r, hr, -⟩ := spec_ok_exists (hg _ (List.getElem_mem h))
      rw [hr, Std.bind_ok]
      cases r with
      | Ok _ =>
        obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
        simp only [hi1, Std.bind_ok]
        exact ih i1 (by omega)
      | Err _ => simp
    · simp

theorem cedar_type_lifted_total : ∀ n (t : types.CedarType), tsz t < n →
    wellformed.cedar_type_lifted t ⦃ _ => True ⦄
  | 0, _, h => by omega
  | n + 1, t, hn => by
    rw [wellformed.cedar_type_lifted.eq_def]
    cases t with
    | Bool b => cases b <;> simp
    | Set t1 => exact cedar_type_lifted_total n t1 (by simp only [tsz] at hn; omega)
    | Record fs =>
      simp only [deref_bind]
      rw [wellformed.fields_lifted.eq_1]
      exact fields_loop_total fs _ (fun f hf => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
          exact cedar_type_lifted_total n _ (by have := tsz_get fs j hj; omega))
        (wellformed.fields_lifted_loop fs) (fun i => by
          rw [wellformed.fields_lifted_loop.eq_1]; split <;> try rfl
          congr 1; funext f; congr 1; funext r; cases r <;> rfl) _
    | _ => simp

theorem cedar_type_wf_total (env : types.Env) : ∀ n (t : types.CedarType), tsz t < n →
    wellformed.cedar_type_wf env t ⦃ _ => True ⦄
  | 0, _, h => by omega
  | n + 1, t, hn => by
    rw [wellformed.cedar_type_wf.eq_def]
    cases t with
    | Entity e => exact entity_type_wf_spec env e
    | Set t1 => exact cedar_type_wf_total env n t1 (by simp only [tsz] at hn; omega)
    | Record fs =>
      simp only [deref_bind]
      rw [wellformed.record_wf.eq_1]
      obtain ⟨b, hb, -⟩ := spec_ok_exists (fields_sorted_spec fs)
      rw [hb, Std.bind_ok]
      split
      · rw [wellformed.attrs_wf.eq_1]
        exact fields_loop_total fs _ (fun f hf => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
            exact cedar_type_wf_total env n _ (by have := tsz_get fs j hj; omega))
          (wellformed.attrs_wf_loop env fs) (fun i => by
            rw [wellformed.attrs_wf_loop.eq_1]; split <;> try rfl
            congr 1; funext f; congr 1; funext r; cases r <;> rfl) _
      · simp
    | _ => simp

@[step] theorem cedar_type_wf_spec (env : types.Env) (t : types.CedarType) :
    wellformed.cedar_type_wf env t ⦃ _ => True ⦄ := cedar_type_wf_total env _ t (Nat.lt_succ_self _)

@[step] theorem cedar_type_lifted_spec (t : types.CedarType) :
    wellformed.cedar_type_lifted t ⦃ _ => True ⦄ := cedar_type_lifted_total _ t (Nat.lt_succ_self _)

@[step] theorem record_wf_spec (env : types.Env) (fs : alloc.vec.Vec types.Field) :
    wellformed.record_wf env fs ⦃ _ => True ⦄ := by
  have := cedar_type_wf_spec env (.Record fs)
  rw [wellformed.cedar_type_wf.eq_def] at this
  simpa using this

@[step] theorem fields_lifted_spec (fs : alloc.vec.Vec types.Field) :
    wellformed.fields_lifted fs ⦃ _ => True ⦄ := by
  have := cedar_type_lifted_spec (.Record fs)
  rw [wellformed.cedar_type_lifted.eq_def] at this
  simpa using this

@[step] theorem record_wf_lifted_spec (env : types.Env) (fs : alloc.vec.Vec types.Field) :
    wellformed.record_wf_lifted env fs ⦃ _ => True ⦄ := by
  unfold wellformed.record_wf_lifted; tot2

@[step] theorem acyclic_action_hierarchy_spec (acts : alloc.vec.Vec types.ActsEntry) :
    wellformed.acyclic_action_hierarchy acts ⦃ _ => True ⦄ := by
  unfold wellformed.acyclic_action_hierarchy; tot

@[step] theorem transitive_action_hierarchy_spec (acts : alloc.vec.Vec types.ActsEntry) :
    wellformed.transitive_action_hierarchy acts ⦃ _ => True ⦄ := by
  unfold wellformed.transitive_action_hierarchy; tot

@[step] theorem ancestors_actions_spec (env : types.Env) (us : alloc.vec.Vec types.Uid) :
    wellformed.ancestors_actions env us ⦃ _ => True ⦄ := by
  unfold wellformed.ancestors_actions; tot

@[step] theorem ancestors_declared_spec (env : types.Env) (ns : alloc.vec.Vec types.Name) :
    wellformed.ancestors_declared env ns ⦃ _ => True ⦄ := by
  unfold wellformed.ancestors_declared; tot

@[step] theorem entity_types_wf_spec (env : types.Env) (ns : alloc.vec.Vec types.Name) :
    wellformed.entity_types_wf env ns ⦃ _ => True ⦄ := by
  unfold wellformed.entity_types_wf; tot

@[step] theorem standard_entry_wf_spec (env : types.Env) (e : types.StdEntry) :
    wellformed.standard_entry_wf env e ⦃ _ => True ⦄ := by
  unfold wellformed.standard_entry_wf; tot2

@[step] theorem entry_wf_spec (env : types.Env) (e : types.Entry) :
    wellformed.entry_wf env e ⦃ _ => True ⦄ := by
  unfold wellformed.entry_wf; tot2

theorem entity_schema_wf_loop_spec (env : types.Env) (ets : alloc.vec.Vec types.EtsEntry) (i : Usize) :
    wellformed.entity_schema_wf_loop env ets i ⦃ _ => True ⦄ := by
  loop_tot ets i wellformed.entity_schema_wf_loop.eq_1

attribute [step] entity_schema_wf_loop_spec

@[step] theorem entity_schema_wf_spec (env : types.Env) (ets : alloc.vec.Vec types.EtsEntry) :
    wellformed.entity_schema_wf env ets ⦃ _ => True ⦄ := by
  unfold wellformed.entity_schema_wf; tot2

@[step] theorem action_entry_wf_spec (env : types.Env) (e : types.ActEntry) :
    wellformed.action_entry_wf env e ⦃ _ => True ⦄ := by
  unfold wellformed.action_entry_wf; tot2

theorem action_schema_wf_loop_spec (env : types.Env) (acts : alloc.vec.Vec types.ActsEntry) (i : Usize) :
    wellformed.action_schema_wf_loop env acts i ⦃ _ => True ⦄ := by
  loop_tot acts i wellformed.action_schema_wf_loop.eq_1

attribute [step] action_schema_wf_loop_spec

@[step] theorem action_schema_wf_spec (env : types.Env) (acts : alloc.vec.Vec types.ActsEntry) :
    wellformed.action_schema_wf env acts ⦃ _ => True ⦄ := by
  unfold wellformed.action_schema_wf; tot2

/-! ### Request types -/

theorem cty_eq_total : ∀ n (a b : types.CedarType), tsz a < n → eq.cty_eq a b ⦃ _ => True ⦄
  | 0, _, _, h => by omega
  | n + 1, a, b, hn => by
    rw [eq.cty_eq.eq_def]
    cases a <;> cases b <;> simp only
    case Bool.Bool x y => cases x <;> cases y <;> simp [eq.bt_eq]
    case Entity.Entity x y => exact name_eq_spec x y
    case Set.Set x y => exact cty_eq_total n x y (by simp only [tsz] at hn; omega)
    case Record.Record x y =>
      simp only [deref_bind]
      rw [eq.fields_eq.eq_1]
      split
      · simp
      · rename_i hl
        have hl' : x.val.length = y.val.length := by
          simp [alloc.vec.Vec.len] at hl; exact hl
        have : ∀ i, eq.fields_eq_loop x y i ⦃ _ => True ⦄ := by
          intro i
          have := vec_len_le x
          induction hm : x.val.length - i.val generalizing i with
          | zero =>
            rw [eq.fields_eq_loop.eq_1]; split
            · rename_i h; rw [usize_lt_len] at h; omega
            · simp
          | succ m ih =>
            rw [eq.fields_eq_loop.eq_1]; split
            · rename_i h; rw [usize_lt_len] at h
              rw [index_ok _ _ h, Std.bind_ok, index_ok _ _ (by omega), Std.bind_ok]
              obtain ⟨b1, hb1, -⟩ := spec_ok_exists (bytes_eq_spec x.val[i.val].attr y.val[i.val].attr)
              rw [hb1, Std.bind_ok]
              split
              · split
                · obtain ⟨b2, hb2, -⟩ := spec_ok_exists
                    (cty_eq_total n x.val[i.val].ty y.val[i.val].ty (by have := tsz_get x i.val h; omega))
                  rw [hb2, Std.bind_ok]
                  split
                  · obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
                    simp only [hi1, Std.bind_ok]
                    exact ih i1 (by omega)
                  · simp
                · simp
              · simp
            · simp
        exact this _
    case Ext.Ext x y => cases x <;> cases y <;> simp [eq.ext_eq]
    all_goals simp

@[step] theorem fields_eq_spec (a b : alloc.vec.Vec types.Field) : eq.fields_eq a b ⦃ _ => True ⦄ := by
  have := cty_eq_total _ (.Record a) (.Record b) (Nat.lt_succ_self _)
  rw [eq.cty_eq.eq_def] at this
  simpa using this

theorem names_contain_spec (ns : alloc.vec.Vec types.Name) (n : types.Name) :
    lookup.names_contain ns n ⦃ _ => True ⦄ := names_contain_loop_spec ns n 0#usize

theorem find_acts_spec (acts : alloc.vec.Vec types.ActsEntry) (u : types.Uid) :
    lookup.find_acts acts u ⦃ r => ∀ j, r = some j → j.val < acts.val.length ⦄ :=
  find_acts_loop_spec acts u 0#usize

attribute [step] names_contain_spec find_acts_spec

@[step] theorem request_type_wf_spec (env : types.Env) (r : types.RequestType) :
    wellformed.request_type_wf env r ⦃ _ => True ⦄ := by
  unfold wellformed.request_type_wf; tot2

theorem schema_wf_loop_spec (envs : alloc.vec.Vec types.Env) (i : Usize) :
    wellformed.schema_wf_loop envs i ⦃ _ => True ⦄ := by
  loop_tot envs i wellformed.schema_wf_loop.eq_1

attribute [step] schema_wf_loop_spec

/-! ### Environments -/

theorem clone_cty_spec : ∀ (t : types.CedarType), clone.clone_cty t ⦃ _ => True ⦄
  | .Set t1 => by rw [clone.clone_cty.eq_def]; have := clone_cty_spec t1; tot
  | .Bool b => by rw [clone.clone_cty.eq_def]; cases b <;> simp [clone.clone_bt]
  | .Ext e => by rw [clone.clone_cty.eq_def]; cases e <;> simp [clone.clone_ext]
  | .Entity n => by rw [clone.clone_cty.eq_def]; tot
  | .Record fs => by rw [clone.clone_cty.eq_def]; simp
  | .Int => by rw [clone.clone_cty.eq_def]; simp
  | .Str => by rw [clone.clone_cty.eq_def]; simp

attribute [step] clone_cty_spec

/-- A loop `out.push (g a[i])` from `i` with `out.len = i` returns when `g` does. -/
theorem push_loop_total {α β : Type} (a : alloc.vec.Vec α) (g : α → Result β)
    (hg : ∀ x, g x ⦃ _ => True ⦄)
    (L : alloc.vec.Vec β → Usize → Result (alloc.vec.Vec β))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← g x
        let out1 ← alloc.vec.Vec.push out y
        let i1 ← i + 1#usize
        L out1 i1) else ok out) :
    ∀ out i, out.val.length = i.val → L out i ⦃ _ => True ⦄ := by
  intro out i ho
  have := vec_len_le a
  induction hm : a.val.length - i.val generalizing out i with
  | zero =>
    rw [hL]; split
    · rename_i h; rw [usize_lt_len] at h; omega
    · simp
  | succ m ih =>
    rw [hL]; split
    · rename_i h; rw [usize_lt_len] at h
      rw [index_ok _ _ h, Std.bind_ok]
      obtain ⟨y, hy, -⟩ := spec_ok_exists (hg a.val[i.val])
      obtain ⟨o1, ho1, eo1⟩ := push_ok out y (by omega)
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [hy, ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1]; simp; omega) (by omega)
    · simp

@[step] theorem clone_fields_spec (fs : alloc.vec.Vec types.Field) : clone.clone_fields fs ⦃ _ => True ⦄ :=
  push_loop_total fs (fun f => do
      let v ← clone.clone_bytes f.attr
      let ct ← clone.clone_cty f.ty
      ok (types.Field.mk v f.required ct)) (fun f => by tot)
    (clone.clone_fields_loop fs) (fun out i => by
      rw [clone.clone_fields_loop.eq_1]; split <;> try rfl
      simp) _ _ (by simp)

@[step] theorem clone_names_spec (ns : alloc.vec.Vec types.Name) : clone.clone_names ns ⦃ _ => True ⦄ :=
  push_loop_total ns clone.clone_name (fun n => by tot) (clone.clone_names_loop ns)
    (fun out i => by rw [clone.clone_names_loop.eq_1]) _ _ (by simp)

@[step] theorem clone_entry_spec (e : types.Entry) : clone.clone_entry e ⦃ _ => True ⦄ := by
  unfold clone.clone_entry clone.clone_cty_opt; cases e <;> tot2

@[step] theorem clone_act_entry_spec (e : types.ActEntry) : clone.clone_act_entry e ⦃ _ => True ⦄ := by
  unfold clone.clone_act_entry; tot

@[step] theorem clone_ets_spec (ets : alloc.vec.Vec types.EtsEntry) : clone.clone_ets ets ⦃ _ => True ⦄ :=
  push_loop_total ets (fun e => do
      let n ← clone.clone_name e.ty
      let e1 ← clone.clone_entry e.entry
      ok ({ ty := n, entry := e1 } : types.EtsEntry)) (fun e => by tot)
    (clone.clone_ets_loop ets) (fun out i => by
      rw [clone.clone_ets_loop.eq_1]; split <;> try rfl
      simp) _ _ (by simp)

@[step] theorem clone_acts_spec (acts : alloc.vec.Vec types.ActsEntry) : clone.clone_acts acts ⦃ _ => True ⦄ :=
  push_loop_total acts (fun a => do
      let u ← clone.clone_uid a.uid
      let ae ← clone.clone_act_entry a.entry
      ok ({ uid := u, entry := ae } : types.ActsEntry)) (fun a => by tot)
    (clone.clone_acts_loop acts) (fun out i => by
      rw [clone.clone_acts_loop.eq_1]; split <;> try rfl
      simp) _ _ (by simp)

@[step] theorem clone_request_type_spec (r : types.RequestType) : clone.clone_request_type r ⦃ _ => True ⦄ := by
  unfold clone.clone_request_type; tot

theorem request_types_loop0_loop0_total (action : types.Uid) (v : alloc.vec.Vec types.Field)
    (ps rs : alloc.vec.Vec types.Name) (i : Usize) (hi : i.val < ps.val.length) :
    ∀ (out : alloc.vec.Vec types.RequestType) (j : Usize), j.val ≤ rs.val.length →
      out.val.length + (rs.val.length - j.val) ≤ Usize.max →
      validate.request_types_loop0_loop0 action v ps rs out i j ⦃ r =>
        r.val.length = out.val.length + (rs.val.length - j.val) ⦄ := by
  intro out j hj hb
  have := vec_len_le rs
  induction hm : rs.val.length - j.val generalizing out j with
  | zero =>
    rw [validate.request_types_loop0_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h; omega
    · simp
  | succ m ih =>
    rw [validate.request_types_loop0_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h
      rw [index_ok _ _ hi, Std.bind_ok]
      obtain ⟨n1, hn1, -⟩ := spec_ok_exists (clone_name_spec ps.val[i.val])
      obtain ⟨u, hu, -⟩ := spec_ok_exists (clone_uid_spec action)
      rw [index_ok _ _ h]
      obtain ⟨n3, hn3, -⟩ := spec_ok_exists (clone_name_spec rs.val[j.val])
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_fields_spec v)
      obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ principal := n1, action := u, resource := n3, context := v1 } :
        types.RequestType) (by omega)
      obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      simp only [hn1, hu, hn3, hv1, Std.bind_ok, rc_new_bind, ho1, hj1]
      refine WP.spec_mono (ih o1 j1 (by omega) (by rw [eo1]; simp; omega) (by omega)) ?_
      intro r hr; rw [hr, eo1]; simp; omega
    · rename_i h; rw [usize_lt_len] at h; omega

theorem request_types_loop0_total (action : types.Uid) (v : alloc.vec.Vec types.Field)
    (ps rs : alloc.vec.Vec types.Name) :
    ∀ (out : alloc.vec.Vec types.RequestType) (i : Usize), i.val ≤ ps.val.length →
      out.val.length + (ps.val.length - i.val) * rs.val.length ≤ Usize.max →
      validate.request_types_loop0 action v ps rs out i ⦃ r =>
        r.val.length = out.val.length + (ps.val.length - i.val) * rs.val.length ⦄ := by
  intro out i hi hb
  have := vec_len_le ps
  induction hm : ps.val.length - i.val generalizing out i with
  | zero =>
    rw [validate.request_types_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h; omega
    · simp
  | succ m ih =>
    rw [validate.request_types_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h
      have hb' : out.val.length + rs.val.length + m * rs.val.length ≤ Usize.max := by
        rw [hm, Nat.add_mul, Nat.one_mul] at hb; omega
      obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists (request_types_loop0_loop0_total action v ps rs i h out 0#usize
        (by simp) (by simp; omega))
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      simp at eo1
      refine WP.spec_mono (ih o1 i1 (by omega)
        (by rw [eo1, show ps.val.length - i1.val = m by omega]; omega) (by omega)) ?_
      intro r hr; rw [hr, eo1, Nat.add_mul, Nat.one_mul]; omega
    · rename_i h; rw [usize_lt_len] at h; omega

/-- The number of environments of the actions `acts`: `Schema.environments` has one per
    principal and resource of each action. -/
def envCount (acts : List types.ActsEntry) : Nat :=
  (acts.map fun a => a.entry.applies_to_principal.val.length * a.entry.applies_to_resource.val.length).sum

theorem environments_loop0_loop0_total (ets_s : alloc.rc.Rc (alloc.vec.Vec types.EtsEntry))
    (acts_s : alloc.rc.Rc (alloc.vec.Vec types.ActsEntry)) (rts : alloc.vec.Vec types.RequestType) :
    ∀ (out : alloc.vec.Vec types.Env) (j : Usize), out.val.length + (rts.val.length - j.val) ≤ Usize.max →
      validate.environments_loop0_loop0 ets_s acts_s out rts j ⦃ r =>
        r.val.length = out.val.length + (rts.val.length - j.val) ⦄ := by
  intro out j hb
  have := vec_len_le rts
  induction hm : rts.val.length - j.val generalizing out j with
  | zero =>
    rw [validate.environments_loop0_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h; omega
    · simp
  | succ m ih =>
    rw [validate.environments_loop0_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h
      simp only [rc_clone_bind]
      rw [index_ok _ _ h, Std.bind_ok]
      obtain ⟨r1, hr1, -⟩ := spec_ok_exists (clone_request_type_spec rts.val[j.val])
      obtain ⟨o1, ho1, eo1⟩ := push_ok out ({ ets := ets_s, acts := acts_s, reqty := r1 } : types.Env) (by omega)
      obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by omega)
      simp only [hr1, Std.bind_ok, rc_new_bind, ho1, hj1]
      refine WP.spec_mono (ih o1 j1 (by rw [eo1]; simp; omega) (by omega)) ?_
      intro r hr; rw [hr, eo1]; simp; omega
    · rename_i h; rw [usize_lt_len] at h; omega

theorem environments_loop0_total (acts : alloc.vec.Vec types.ActsEntry)
    (ets_s : alloc.rc.Rc (alloc.vec.Vec types.EtsEntry)) (acts_s : alloc.rc.Rc (alloc.vec.Vec types.ActsEntry)) :
    ∀ (out : alloc.vec.Vec types.Env) (i : Usize),
      out.val.length + envCount (acts.val.drop i.val) ≤ Usize.max →
      validate.environments_loop0 acts ets_s acts_s out i ⦃ _ => True ⦄ := by
  intro out i hb
  have := vec_len_le acts
  induction hm : acts.val.length - i.val generalizing out i with
  | zero =>
    rw [validate.environments_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h; omega
    · simp
  | succ m ih =>
    rw [validate.environments_loop0.eq_1]; split
    · rename_i h; rw [usize_lt_len] at h
      rw [index_ok _ _ h, Std.bind_ok]
      rw [List.drop_eq_getElem_cons h] at hb
      simp only [envCount, List.map_cons, List.sum_cons] at hb
      obtain ⟨rts, hrts, ers⟩ := spec_ok_exists (request_types_loop0_total acts.val[i.val].uid
        acts.val[i.val].entry.context acts.val[i.val].entry.applies_to_principal
        acts.val[i.val].entry.applies_to_resource (alloc.vec.Vec.new _) 0#usize (by simp) (by simp; omega))
      simp at ers
      obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists (environments_loop0_loop0_total ets_s acts_s rts out 0#usize
        (by simp; omega))
      simp at eo1
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      simp only [validate.request_types, hrts, ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by rw [eo1, ei1]; simp only [envCount] at hb ⊢; omega) (by omega)
    · simp

theorem environments_total (s : types.Schema) (hb : envCount s.acts.val ≤ Usize.max) :
    validate.environments s ⦃ _ => True ⦄ := by
  unfold validate.environments
  obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_ets_spec s.ets)
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_acts_spec s.acts)
  simp only [hv, hv1, rc_new_bind, Std.bind_ok]
  exact environments_loop0_total _ _ _ _ _ (by simpa using hb)

theorem schema_wf_total (s : types.Schema) (hb : envCount s.acts.val ≤ Usize.max) :
    wellformed.schema_wf s ⦃ _ => True ⦄ := by
  unfold wellformed.schema_wf
  obtain ⟨envs, he, -⟩ := spec_ok_exists (environments_total s hb)
  simp only [he, Std.bind_ok]
  tot2

end KernelProofs

open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs
open cedarc_kernel

theorem product_length {α β : Type} (a : List α) (b : List β) :
    (a.product b).length = a.length * b.length := by
  simp only [List.product, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
    smul_eq_mul]

theorem envCount_rel : ∀ {acts : List types.ActsEntry} {acts' : List (EntityUID × ActionSchemaEntry)},
    List.Forall₂ (fun (e : types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
      RUid e.uid p.1 ∧ RActEntry e.entry p.2) acts acts' →
    envCount acts = (acts'.flatMap (fun p => requestTypesC p.1 p.2)).length
  | [], [], _ => rfl
  | a :: acts, (u, e) :: acts', .cons h hs => by
    simp only [envCount, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [← envCount, envCount_rel hs]
    simp only [requestTypesC, List.length_map, Set.toList]
    rw [product_length, h.2.1.length_eq, h.2.2.1.length_eq]

/-- On related schemas, `envCount` is the number of environments of the Lean schema. -/
theorem envCount_eq {s : types.Schema} {s' : Schema} (hs : RSchema s s') :
    envCount s.acts.val = s'.environments.length := by
  rw [envCount_rel hs.2, environments_eq]
  simp [List.length_flatMap]

end KernelProofs