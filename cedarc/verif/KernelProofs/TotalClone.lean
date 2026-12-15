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
import KernelProofs.Clone
import KernelProofs.Bytecode
import KernelProofs.TotalSchemaWrite

/-!
# Totality of the clones

`clone_x x = ok x` for every clone function of the kernel. A clone pushes at most one item per
item of its argument, so it needs no bound beyond the length of the argument.
-/

open Aeneas Aeneas.Std Result
open cedarc_kernel.caps cedarc_kernel.clone cedarc_kernel.comb cedarc_kernel.eq cedarc_kernel.lookup cedarc_kernel.lub cedarc_kernel.types cedarc_kernel.walk
open Aeneas.Data.ListN

namespace KernelProofs

/-- Totality of the loop `out.push (g a[i])` for `i` from `0`, with `g` an identity on the
elements of `a`. -/
theorem clone_loop_total {α : Type} (a : alloc.vec.Vec α) (g : α → Result α)
    (hg : ∀ j (h : j < a.val.length), g a.val[j] = ok a.val[j])
    (L : alloc.vec.Vec α → Usize → Result (alloc.vec.Vec α))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← g x
        let out1 ← alloc.vec.Vec.push out y
        let i1 ← i + 1#usize
        L out1 i1) else ok out) :
    L (alloc.vec.Vec.new α) 0#usize = ok a := by
  have hal := vec_len_le a
  have key : ∀ k (out : alloc.vec.Vec α) (i : Usize), a.val.length - i.val = k →
      out.val = a.val.take i.val → i.val ≤ a.val.length → L out i = ok a := by
    intro k
    induction k with
    | zero =>
      intro out i hk ho hi
      rw [hL]
      have : ¬ i < alloc.vec.Vec.len a := by
        rw [usize_lt_len]; omega
      rw [if_neg this]
      apply congrArg
      apply alloc.vec.Vec.ext
      rw [ho]; simp [List.take_of_length_le (by omega : a.val.length ≤ i.val)]
    | succ k ih =>
      intro out i hk ho hi
      rw [hL]
      have hlt : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
      rw [if_pos hlt]
      have hlt' : i.val < a.val.length := by rw [usize_lt_len] at hlt; exact hlt
      rw [index_ok _ _ hlt', Std.bind_ok, hg _ hlt', Std.bind_ok]
      have hol : out.val.length < Usize.max := by
        rw [ho]; simp; omega
      obtain ⟨o1, ho1, eo1⟩ := push_ok out a.val[i.val] hol
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by rw [eo1, ho, ei1]; exact (List.take_succ_eq_append_getElem hlt').symm) (by omega)
  exact key _ _ 0#usize rfl (by simp) (by simp)

theorem clone_bytes_total (a : alloc.vec.Vec Std.U8) : clone_bytes a = ok a := by
  have : ∃ r, clone_bytes a = ok r := by
    unfold clone_bytes alloc.vec.Vec.extend_from_slice
    dsimp only
    split
    · have hsp := List.clone_spec (clone := core.clone.CloneU8.clone) (l := (alloc.vec.Vec.deref a).val)
        (fun _ _ => rfl)
      obtain ⟨s', hs, -⟩ := spec_ok_exists hsp
      rw [hs]
      first
        | exact ⟨_, by rfl⟩
        | exact ⟨_, Std.bind_ok _ _⟩
        | (refine ⟨_, ?_⟩; simp only [Std.bind_ok]; done)
        | (refine ⟨alloc.vec.Vec.from _ ?_, ?_⟩ <;> [skip; skip]; done)
    · rename_i hn
      exfalso; apply hn
      simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.len, vec_len_le a]
  obtain ⟨r, hr⟩ := this
  rw [hr, clone_bytes_ok _ _ hr]

theorem clone_path_total (a : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : clone_path a = ok a :=
  clone_loop_total a clone_bytes (fun _ _ => clone_bytes_total _) (clone_path_loop a)
    (fun out i => by rw [clone_path_loop.eq_1])

theorem clone_name_total (n : Name) : clone_name n = ok n := by
  unfold clone_name
  simp only [clone_bytes_total, clone_path_total, Std.bind_ok]

theorem clone_uid_total (u : Uid) : clone_uid u = ok u := by
  unfold clone_uid
  simp only [clone_name_total, clone_bytes_total, Std.bind_ok]

theorem clone_prim_total (p : Prim) : clone_prim p = ok p := by
  unfold clone_prim
  cases p with
  | Bool b => rfl
  | Int i => rfl
  | Str s => simp only [clone_bytes_total, Std.bind_ok]
  | Uid u => simp only [clone_uid_total, Std.bind_ok]

theorem clone_var_total (v : Var) : clone_var v = ok v := by
  unfold clone_var; cases v <;> rfl

theorem clone_pat_elem_total (p : PatElem) : clone_pat_elem p = ok p := by
  unfold clone_pat_elem; cases p <;> rfl

theorem clone_pattern_total (a : alloc.vec.Vec PatElem) : clone_pattern a = ok a :=
  clone_loop_total a clone_pat_elem (fun _ _ => clone_pat_elem_total _) (clone_pattern_loop a)
    (fun out i => by rw [clone_pattern_loop.eq_1])

theorem clone_unary_op_total (o : UnaryOp) : clone_unary_op o = ok o := by
  unfold clone_unary_op
  cases o with
  | Like p => simp only [clone_pattern_total, Std.bind_ok]
  | Is n => simp only [clone_name_total, Std.bind_ok]
  | _ => rfl

theorem clone_binary_op_total (o : BinaryOp) : clone_binary_op o = ok o := by
  unfold clone_binary_op; cases o <;> rfl

theorem clone_ext_fun_total (f : ExtFun) : clone_ext_fun f = ok f := by
  unfold clone_ext_fun; cases f <;> rfl

theorem clone_bt_total (b : BoolType) : clone_bt b = ok b := by
  unfold clone_bt; cases b <;> rfl

theorem clone_ext_total (b : ExtType) : clone_ext b = ok b := by
  unfold clone_ext; cases b <;> rfl

theorem clone_expr_total_n : ∀ (n : Nat) (x : Expr), esz x < n → clone_expr x = ok x
  | 0, _, h => by omega
  | n + 1, x, hn => by
    rw [clone_expr.eq_def]
    cases x with
    | Lit p => simp only [clone_prim_total, Std.bind_ok]
    | Var v => simp only [clone_var_total, Std.bind_ok]
    | Ite a b c => simp only [rc_clone_bind]
    | And a b => simp only [rc_clone_bind]
    | Or a b => simp only [rc_clone_bind]
    | UnaryApp o a => simp only [clone_unary_op_total, rc_clone_bind, Std.bind_ok]
    | BinaryApp o a b => simp only [clone_binary_op_total, rc_clone_bind, Std.bind_ok]
    | GetAttr a s => simp only [clone_bytes_total, rc_clone_bind, Std.bind_ok]
    | HasAttr a s => simp only [clone_bytes_total, rc_clone_bind, Std.bind_ok]
    | ExtHasAttr a s l => simp only [clone_bytes_total, clone_path_total, rc_clone_bind, Std.bind_ok]
    | Set xs =>
      dsimp only
      rw [clone_exprs.eq_1]
      rw [clone_loop_total xs clone_expr
        (fun j hj => clone_expr_total_n n _ (by have := evsz_get xs j hj; simp only [esz] at hn; omega))
        (clone_exprs_loop xs) (fun out i => by rw [clone_exprs_loop.eq_1])]
      simp only [Std.bind_ok]
    | Record axs =>
      dsimp only
      rw [clone_attr_exprs.eq_1]
      rw [clone_loop_total axs
        (fun p => do
          let v1 ← clone_bytes p.1
          let e1 ← clone_expr p.2
          ok (v1, e1))
        (fun j hj => by
          have := avsz_get axs j hj
          simp only [esz] at hn
          simp only [clone_bytes_total, clone_expr_total_n n axs.val[j].2 (by omega), Std.bind_ok])
        (clone_attr_exprs_loop axs)
        (fun out i => by
          rw [clone_attr_exprs_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl)]
      simp only [Std.bind_ok]
    | Call f xs =>
      dsimp only
      rw [clone_exprs.eq_1]
      rw [clone_ext_fun_total]
      simp only [Std.bind_ok]
      rw [clone_loop_total xs clone_expr
        (fun j hj => clone_expr_total_n n _ (by have := evsz_get xs j hj; simp only [esz] at hn; omega))
        (clone_exprs_loop xs) (fun out i => by rw [clone_exprs_loop.eq_1])]
      simp only [Std.bind_ok]

theorem clone_expr_total (x : Expr) : clone_expr x = ok x :=
  clone_expr_total_n (esz x + 1) x (by omega)

theorem clone_cty_total_n : ∀ (n : Nat) (t : CedarType), tsz t < n → clone_cty t = ok t
  | 0, _, h => by omega
  | n + 1, t, hn => by
    rw [clone_cty.eq_def]
    cases t with
    | Bool b => simp only [clone_bt_total, Std.bind_ok]
    | Int => rfl
    | Str => rfl
    | Entity nm => simp only [clone_name_total, Std.bind_ok]
    | Set s =>
      simp only [clone_cty_total_n n s (by simp only [tsz] at hn; omega), Std.bind_ok]
    | Record fs => simp only [rc_clone_bind]
    | Ext e => simp only [clone_ext_total, Std.bind_ok]

theorem clone_cty_total (t : CedarType) : clone_cty t = ok t :=
  clone_cty_total_n (tsz t + 1) t (by omega)

theorem clone_fields_total (fs : alloc.vec.Vec cedarc_kernel.types.Field) : clone_fields fs = ok fs := by
  rw [clone_fields.eq_1]
  exact clone_loop_total fs
    (fun f => do
      let v ← clone_bytes f.attr
      let ct ← clone_cty f.ty
      ok (cedarc_kernel.types.Field.mk v f.required ct))
    (fun j _ => by
      simp only [clone_bytes_total, clone_cty_total, Std.bind_ok]
      cases fs.val[j]; rfl)
    (clone_fields_loop fs)
    (fun out i => by rw [clone_fields_loop.eq_1]; simp)

theorem clone_key_total (k : Key) : clone_key k = ok k := by
  unfold clone_key
  cases k with
  | Attr a => simp only [clone_bytes_total, Std.bind_ok]
  | Tag x => simp only [clone_expr_total, Std.bind_ok]

theorem clone_cap_total (c : Cap) : clone_cap c = ok c := by
  unfold clone_cap
  simp only [clone_expr_total, clone_key_total, Std.bind_ok]

theorem clone_caps_total (a : alloc.vec.Vec Cap) : clone_caps a = ok a :=
  clone_loop_total a clone_cap (fun _ _ => clone_cap_total _) (clone_caps_loop a)
    (fun out i => by rw [clone_caps_loop.eq_1])

theorem clone_read_total (c : Read) : clone_read c = ok c := by
  unfold clone_read
  simp only [clone_expr_total, clone_bytes_total, Std.bind_ok]

theorem clone_reads_total (a : alloc.vec.Vec Read) : clone_reads a = ok a :=
  clone_loop_total a clone_read (fun _ _ => clone_read_total _) (clone_reads_loop a)
    (fun out i => by rw [clone_reads_loop.eq_1])

theorem clone_reads_opt_total (a : Option (alloc.vec.Vec Read)) : clone_reads_opt a = ok a := by
  unfold clone_reads_opt
  cases a with
  | none => rfl
  | some rs => simp only [clone_reads_total, Std.bind_ok]

theorem clone_slim_total (s : Slim) : clone_slim s = ok s := by
  unfold clone_slim
  simp only [clone_cty_total, clone_reads_opt_total, clone_reads_total, Std.bind_ok]

theorem clone_names_total (a : alloc.vec.Vec Name) : clone_names a = ok a :=
  clone_loop_total a clone_name (fun _ _ => clone_name_total _) (clone_names_loop a)
    (fun out i => by rw [clone_names_loop.eq_1])

theorem clone_uids_total (a : alloc.vec.Vec Uid) : clone_uids a = ok a :=
  clone_loop_total a clone_uid (fun _ _ => clone_uid_total _) (clone_uids_loop a)
    (fun out i => by rw [clone_uids_loop.eq_1])

theorem clone_cty_opt_total (t : Option CedarType) : clone_cty_opt t = ok t := by
  unfold clone_cty_opt
  cases t with
  | none => rfl
  | some t => simp only [clone_cty_total, Std.bind_ok]

theorem clone_entry_total (e : Entry) : clone_entry e = ok e := by
  unfold clone_entry
  cases e with
  | Standard s =>
    obtain ⟨_, _, _⟩ := s
    simp only [clone_names_total, clone_fields_total, clone_cty_opt_total, Std.bind_ok]
  | Enum eids => simp only [clone_path_total, Std.bind_ok]

theorem clone_ets_total (a : alloc.vec.Vec EtsEntry) : clone_ets a = ok a :=
  clone_loop_total a
    (fun e => do
      let n ← clone_name e.ty
      let e1 ← clone_entry e.entry
      ok ({ ty := n, entry := e1 } : EtsEntry))
    (fun j _ => by
      simp only [clone_name_total, clone_entry_total, Std.bind_ok])
    (clone_ets_loop a)
    (fun out i => by rw [clone_ets_loop.eq_1]; simp)

theorem clone_act_entry_total (e : ActEntry) : clone_act_entry e = ok e := by
  unfold clone_act_entry
  obtain ⟨_, _, _, _⟩ := e
  simp only [clone_names_total, clone_uids_total, clone_fields_total, Std.bind_ok]

theorem clone_acts_total (a : alloc.vec.Vec ActsEntry) : clone_acts a = ok a :=
  clone_loop_total a
    (fun e => do
      let u ← clone_uid e.uid
      let ae ← clone_act_entry e.entry
      ok ({ uid := u, entry := ae } : ActsEntry))
    (fun j _ => by
      simp only [clone_uid_total, clone_act_entry_total, Std.bind_ok])
    (clone_acts_loop a)
    (fun out i => by rw [clone_acts_loop.eq_1]; simp)

theorem clone_scope_total (s : Scope) : clone_scope s = ok s := by
  unfold clone_scope
  cases s <;> simp only [clone_uid_total, clone_name_total, Std.bind_ok]

theorem clone_action_scope_total (s : ActionScope) : clone_action_scope s = ok s := by
  unfold clone_action_scope
  cases s <;> simp only [clone_scope_total, clone_uids_total, Std.bind_ok]

theorem clone_condition_kind_total (k : ConditionKind) : clone_condition_kind k = ok k := by
  unfold clone_condition_kind; cases k <;> rfl

theorem clone_effect_total (e : Effect) : clone_effect e = ok e := by
  unfold clone_effect; cases e <;> rfl

theorem clone_condition_total (c : Condition) : clone_condition c = ok c := by
  unfold clone_condition
  obtain ⟨_, _⟩ := c
  simp only [clone_condition_kind_total, clone_expr_total, Std.bind_ok]

theorem clone_conditions_total (a : alloc.vec.Vec Condition) : clone_conditions a = ok a :=
  clone_loop_total a clone_condition (fun _ _ => clone_condition_total _) (clone_conditions_loop a)
    (fun out i => by rw [clone_conditions_loop.eq_1])

theorem with_conditions_total (p : Policy) (cs : alloc.vec.Vec Condition) :
    with_conditions p cs = ok { p with condition := cs } := by
  unfold with_conditions
  simp only [clone_bytes_total, clone_effect_total, clone_scope_total, clone_action_scope_total,
    Std.bind_ok]

theorem clone_policy_total (p : Policy) : clone_policy p = ok p := by
  unfold clone_policy
  simp only [clone_conditions_total, with_conditions_total, Std.bind_ok]

theorem clone_request_type_total (r : RequestType) : clone_request_type r = ok r := by
  unfold clone_request_type
  obtain ⟨_, _, _, _⟩ := r
  simp only [clone_name_total, clone_uid_total, rc_clone_bind, Std.bind_ok]

theorem clone_env_total (e : Env) : clone_env e = ok e := by
  unfold clone_env
  obtain ⟨_, _, _⟩ := e
  simp only [rc_clone_bind]

theorem clone_ext_op_total (o : cedarc_kernel.bytecode.ExtOp) : clone_ext_op o = ok o := by
  unfold clone_ext_op; cases o <;> rfl

theorem clone_attr_hint_total (a : cedarc_kernel.bytecode.AttrHint) : clone_attr_hint a = ok a := by
  unfold clone_attr_hint
  cases a <;> simp only [clone_name_total, Std.bind_ok]

theorem clone_num_kind_total (k : cedarc_kernel.bytecode.NumKind) : clone_num_kind k = ok k := by
  unfold clone_num_kind; cases k <;> rfl

theorem clone_error_total (e : cedarc_kernel.bytecode.Error) : clone_error e = ok e := by
  unfold clone_error; cases e <;> rfl

theorem clone_opt_u8_total (p : Option Std.U8) : clone_opt_u8 p = ok p := by
  unfold clone_opt_u8; cases p <;> rfl

theorem clone_ip_net_total (n : cedar_common_kernel.ext.ipaddr.IpNet) : clone_ip_net n = ok n := by
  unfold clone_ip_net
  cases n with
  | V4 c => simp only [clone_opt_u8_total, Std.bind_ok]
  | V6 c => simp only [clone_opt_u8_total, Std.bind_ok]

theorem clone_lit_total (l : cedarc_kernel.bytecode.Lit) : clone_lit l = ok l := by
  unfold clone_lit
  cases l <;> simp only [clone_bytes_total, clone_uid_total, clone_ip_net_total, Std.bind_ok]

theorem clone_lits_total (a : alloc.vec.Vec cedarc_kernel.bytecode.Lit) : clone_lits a = ok a :=
  clone_loop_total a clone_lit (fun _ _ => clone_lit_total _) (clone_lits_loop a)
    (fun out i => by rw [clone_lits_loop.eq_1])

theorem clone_jmp_tbl_total (a : alloc.vec.Vec (Std.Usize × Std.Usize)) : clone_jmp_tbl a = ok a :=
  clone_loop_total a (fun x => ok x) (fun _ _ => rfl) (clone_jmp_tbl_loop a)
    (fun out i => by rw [clone_jmp_tbl_loop.eq_1]; simp; rfl)

theorem clone_instr_total (x : cedarc_kernel.bytecode.Instr) : clone_instr x = ok x := by
  unfold clone_instr
  cases x <;> simp only [clone_num_kind_total, clone_var_total, clone_jmp_tbl_total,
    clone_name_total, clone_pattern_total, clone_bytes_total, clone_attr_hint_total,
    clone_path_total, clone_ext_op_total, clone_error_total, Std.bind_ok]

theorem clone_instrs_total (a : alloc.vec.Vec cedarc_kernel.bytecode.Instr) : clone_instrs a = ok a :=
  clone_loop_total a clone_instr (fun _ _ => clone_instr_total _) (clone_instrs_loop a)
    (fun out i => by rw [clone_instrs_loop.eq_1])

end KernelProofs
