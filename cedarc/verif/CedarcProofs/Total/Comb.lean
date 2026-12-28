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
import CedarcProofs.TotalTypingBound
import CedarcProofs.Total.Subst
import CedarcProofs.Total.WellFormed
import CedarcProofs.Total.Lub

/-!
# Totality and size of the combinators

`comb.rs`. Every combinator returns `ok`. The pushes that can fail are the ones that append two
lists (`caps_union`, `append_reads`, `cat_reads`, `and_reads`) and `get_attr_slim`, which adds one
read to the reads of its operand. Each of them is given the hypothesis that the sum of the lengths
fits in a `Vec`.

`outSz o` is the largest of the lengths of the reads, the guards and the capabilities of a typed
result (`0` for `Dead` and `Error`). `OutLe n o` says `outSz o ≤ n`. Each spec bounds `outSz` of
the result by `slimSz`/`outSz` of the arguments, with the hypothesis that this bound is at most
`Usize.max`. A node `x` of the typing walk gets `OutLe (xsz x)`; the hypotheses hold when the input
capabilities `I` and `xsz x` satisfy `I + xsz x ≤ Usize.max` (`TotalTypingBound.lean`). The
`*_outLe` corollaries are in `Total/CombCall.lean`.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-- The largest length among the reads and the guards of a slim annotation. A `none` reads
list counts as `0`. -/
def slimSz (s : types.Slim) : Nat := max (rlen s.reads) s.guards.val.length

/-- The largest length among the reads, the guards and the capabilities of a typed result. -/
def outSz : types.Out → Nat
  | .Typed s _ c => max (slimSz s) c.val.length
  | _ => 0

/-- The lists of the result `o` have length at most `n`. -/
def OutLe (n : Nat) (o : types.Out) : Prop := outSz o ≤ n

theorem OutLe_mono {n m : Nat} {o : types.Out} (h : OutLe n o) (hnm : n ≤ m) : OutLe m o :=
  Nat.le_trans h hnm

@[simp] theorem outSz_dead : outSz types.Out.Dead = 0 := rfl
@[simp] theorem outSz_error : outSz types.Out.Error = 0 := rfl
@[simp] theorem outSz_typed (s : alloc.rc.Rc types.Slim) (e : types.Expr)
    (c : alloc.vec.Vec types.Cap) : outSz (types.Out.Typed s e c) = max (slimSz s) c.val.length := rfl

theorem ssz_mk (ty : types.CedarType) (b : Bool) (r : Option (alloc.vec.Vec types.Read))
    (g : alloc.vec.Vec types.Read) : slimSz ⟨ty, b, r, g⟩ = max (rlen r) g.val.length := rfl

theorem rlen_none : rlen (none : Option (alloc.vec.Vec types.Read)) = 0 := rfl
theorem rlen_some (a : alloc.vec.Vec types.Read) : rlen (some a) = a.val.length := rfl

/-- The capabilities of an optional type-and-capabilities result number at most one. -/
def capsLe1 : Option (types.CedarType × alloc.vec.Vec types.Cap) → Prop
  | none => True
  | some p => p.2.val.length ≤ 1

theorem capsLe1_none : capsLe1 none = True := rfl
theorem capsLe1_some (p : types.CedarType × alloc.vec.Vec types.Cap) :
    capsLe1 (some p) = (p.2.val.length ≤ 1) := rfl

theorem vec_new_len (α : Type) : (alloc.vec.Vec.new α).val.length = 0 := rfl
theorem usize_zero_val : (0#usize).val = 0 := rfl

/-- `step` through the body, splitting `if`s and matches, then the arithmetic of the bounds. -/
macro "bnd" : tactic =>
  `(tactic| ((repeat' (first | step | rw [WP.spec_ok] | simp only [Std.bind_ok] | split)) <;>
    (try subst_vars) <;>
    (try simp_all only [slimSz, outSz, rlen_none, rlen_some, vec_new_len, vec_new_val,
      usize_zero_val, capsLe1_none, capsLe1_some, List.length_append, List.length_cons, List.length_nil, List.nil_append,
      Nat.sub_zero]) <;> (try omega)))

/-! ## Length bounds of the list operations, with the sums of the lengths as hypotheses -/

@[step] theorem caps_union_step (c1 c2 : alloc.vec.Vec types.Cap)
    (h : c1.val.length + c2.val.length ≤ Usize.max) :
    caps.caps_union c1 c2 ⦃ o => o.val.length ≤ c1.val.length + c2.val.length ⦄ :=
  caps_union_spec c1 c2 h

@[step] theorem append_reads_step (a b : alloc.vec.Vec types.Read)
    (h : a.val.length + b.val.length ≤ Usize.max) :
    caps.append_reads a b ⦃ r => r.val.length = a.val.length + b.val.length ⦄ :=
  append_reads_spec a b h

@[step] theorem cat_reads_step (r1 r2 : Option (alloc.vec.Vec types.Read))
    (h : rlen r1 + rlen r2 ≤ Usize.max) :
    caps.cat_reads r1 r2 ⦃ o => rlen o ≤ rlen r1 + rlen r2 ⦄ :=
  cat_reads_spec r1 r2 (fun a b ha hb => by subst ha hb; simpa [rlen] using h)

@[step] theorem and_reads_step (r1 r2 : Option (alloc.vec.Vec types.Read))
    (g : alloc.vec.Vec types.Read) (h : rlen r1 + rlen r2 ≤ Usize.max) :
    caps.and_reads r1 r2 g ⦃ o => rlen o ≤ rlen r1 + rlen r2 ⦄ :=
  and_reads_spec r1 r2 g (fun a b ha hb => by subst ha hb; simpa [rlen] using h)

/-! ## Leaves -/

@[step] theorem leaf_slim_spec (ty : types.CedarType) :
    comb.leaf_slim ty ⦃ s => slimSz s = 0 ⦄ := by
  unfold comb.leaf_slim; step*; simp [slimSz, rlen, *]

@[step] theorem type_of_lit_spec (p : types.Prim) (env : types.Env) :
    comb.type_of_lit p env ⦃ o => outSz o = 0 ⦄ := by
  unfold comb.type_of_lit
  cases p with
  | Bool b => cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok] <;> step* <;> simp_all
  | _ => step* <;> simp_all

@[step] theorem type_of_var_spec (v : types.RequestVar) (env : types.Env) :
    comb.type_of_var v env ⦃ o => outSz o = 0 ⦄ := by
  unfold comb.type_of_var
  cases v <;> step* <;> simp_all

/-! ## Constants and small helpers -/

@[step] theorem bt_not_spec (b : types.BoolType) : comb.bt_not b ⦃ _ => True ⦄ := by
  unfold comb.bt_not; cases b <;> simp
@[step] theorem tt_if_spec (b : Bool) : comb.tt_if b ⦃ _ => True ⦄ := by
  unfold comb.tt_if; cases b <;> simp
@[step] theorem safe_op1_spec (op : types.UnaryOp) : comb.safe_op1 op ⦃ _ => True ⦄ := by
  unfold comb.safe_op1; cases op <;> simp
@[step] theorem safe_op2_spec (op : types.BinaryOp) : comb.safe_op2 op ⦃ _ => True ⦄ := by
  unfold comb.safe_op2; cases op <;> simp
@[step] theorem ite_expr_spec (a b c : types.Expr) : comb.ite_expr a b c ⦃ _ => True ⦄ := by
  unfold comb.ite_expr; simp
@[step] theorem and_expr_spec (a b : types.Expr) : comb.and_expr a b ⦃ _ => True ⦄ := by
  unfold comb.and_expr; simp
@[step] theorem unary_expr_spec (op : types.UnaryOp) (a : types.Expr) :
    comb.unary_expr op a ⦃ _ => True ⦄ := by
  unfold comb.unary_expr; step*
@[step] theorem binary_expr_spec (op : types.BinaryOp) (a b : types.Expr) :
    comb.binary_expr op a b ⦃ _ => True ⦄ := by
  unfold comb.binary_expr; step*

@[step] theorem opt_reads_spec (b : Bool) (r : Option (alloc.vec.Vec types.Read)) :
    comb.opt_reads b r ⦃ o => rlen o ≤ rlen r ⦄ := by
  unfold comb.opt_reads
  cases b <;> step*
  simp_all [rlen]

/-! ## `if` and `&&` -/

@[step] theorem and_slim_spec (s1 s2 : types.Slim) (ty : types.BoolType)
    (h : slimSz s1 + slimSz s2 ≤ Usize.max) :
    comb.and_slim s1 s2 ty ⦃ s => slimSz s ≤ slimSz s1 + slimSz s2 ⦄ := by
  unfold comb.and_slim
  simp only [slimSz] at h
  bnd

@[step] theorem ite_slim_spec (s1 s2 s3 : types.Slim) (ty : types.CedarType)
    (h : slimSz s1 + slimSz s2 + slimSz s3 ≤ Usize.max) :
    comb.ite_slim s1 s2 s3 ty ⦃ s => slimSz s ≤ slimSz s1 + slimSz s2 + slimSz s3 ⦄ := by
  unfold comb.ite_slim
  simp only [slimSz] at h
  bnd

@[step] theorem ite_slim_tt_spec (s1 s2 : types.Slim) (ty : types.CedarType)
    (h : slimSz s1 + slimSz s2 ≤ Usize.max) :
    comb.ite_slim_tt s1 s2 ty ⦃ s => slimSz s ≤ slimSz s1 + slimSz s2 ⦄ := by
  unfold comb.ite_slim_tt
  simp only [slimSz] at h
  bnd

@[step] theorem ite_slim_ff_spec (s1 s3 : types.Slim) (ty : types.CedarType)
    (h : slimSz s1 + slimSz s3 ≤ Usize.max) :
    comb.ite_slim_ff s1 s3 ty ⦃ s => slimSz s ≤ slimSz s1 + slimSz s3 ⦄ := by
  unfold comb.ite_slim_ff
  simp only [slimSz] at h
  bnd

/-- `type_of_if`: the lists of the result are bounded by those of the guard (`s1`, `c1`) and the
two branches. For a constant guard the result keeps only one branch, so the bound still holds. -/
@[step] theorem type_of_if_spec (s1 : types.Slim) (e1 : types.Expr) (c1 : alloc.vec.Vec types.Cap)
    (r2 r3 : types.Out)
    (h : max (slimSz s1) c1.val.length + outSz r2 + outSz r3 ≤ Usize.max) :
    comb.type_of_if s1 e1 c1 r2 r3 ⦃ o =>
      outSz o ≤ max (slimSz s1) c1.val.length + outSz r2 + outSz r3 ⦄ := by
  unfold comb.type_of_if
  obtain ⟨o, ho, -⟩ := spec_ok_exists (as_bool_spec s1.ty)
  rw [ho, Std.bind_ok]
  rcases o with _ | bt
  · simp
  cases bt <;> cases r2 <;> cases r3 <;> bnd

/-- `type_of_and`. -/
@[step] theorem type_of_and_spec (s1 : alloc.rc.Rc types.Slim) (e1 : types.Expr)
    (c1 : alloc.vec.Vec types.Cap) (r2 : types.Out)
    (h : max (slimSz s1) c1.val.length + outSz r2 ≤ Usize.max) :
    comb.type_of_and s1 e1 c1 r2 ⦃ o => outSz o ≤ max (slimSz s1) c1.val.length + outSz r2 ⦄ := by
  unfold comb.type_of_and
  cases r2 <;> bnd

/-! ## Attribute access -/

theorem get_attr_slim_loop_spec (r : alloc.vec.Vec types.Read) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Read) (i : Usize), r.val.length - i.val = n →
      i.val ≤ r.val.length → out.val.length + (r.val.length - i.val) ≤ Usize.max →
      comb.get_attr_slim_loop r out i ⦃ o => o.val.length = out.val.length + (r.val.length - i.val) ⦄ := by
  have := vec_len_le r
  clear get_attr_slim_loop_spec
  intro n
  induction n with
  | zero => intro out i hn hi ho; rw [comb.get_attr_slim_loop.eq_1]; tot3
  | succ n ih => intro out i hn hi ho; rw [comb.get_attr_slim_loop.eq_1]; tot3

@[step] theorem get_attr_slim_loop_step (r out : alloc.vec.Vec types.Read) (i : Usize)
    (hi : i.val ≤ r.val.length) (ho : out.val.length + (r.val.length - i.val) ≤ Usize.max) :
    comb.get_attr_slim_loop r out i ⦃ o => o.val.length = out.val.length + (r.val.length - i.val) ⦄ :=
  get_attr_slim_loop_spec r _ out i rfl hi ho

/-- `get_attr_slim` adds one read to the reads of its operand. -/
@[step] theorem get_attr_slim_spec (s1 : types.Slim) (e1 : types.Expr) (a : alloc.vec.Vec Std.U8)
    (ty : types.CedarType) (h : slimSz s1 + 1 ≤ Usize.max) :
    comb.get_attr_slim s1 e1 a ty ⦃ s => slimSz s ≤ slimSz s1 + 1 ⦄ := by
  unfold comb.get_attr_slim
  simp only [slimSz] at h
  bnd

-- The index post of `find_ets` is needed for `env.ets[i]`.
attribute [step] find_ets_lt

@[step] theorem get_attr_in_record_spec (s1 : types.Slim) (e1 : types.Expr)
    (rty : alloc.vec.Vec types.Field) (x : types.Expr) (a : alloc.vec.Vec Std.U8)
    (c : alloc.vec.Vec types.Cap) (h : slimSz s1 + 1 ≤ Usize.max) :
    comb.get_attr_in_record s1 e1 rty x a c ⦃ o => outSz o ≤ slimSz s1 + 1 ⦄ := by
  unfold comb.get_attr_in_record
  bnd

@[step] theorem type_of_get_attr_spec (s1 : types.Slim) (e1 : types.Expr) (x : types.Expr)
    (a : alloc.vec.Vec Std.U8) (c : alloc.vec.Vec types.Cap) (env : types.Env)
    (h : slimSz s1 + 1 ≤ Usize.max) :
    comb.type_of_get_attr s1 e1 x a c env ⦃ o => outSz o ≤ slimSz s1 + 1 ⦄ := by
  unfold comb.type_of_get_attr
  bnd

/-! ## Unary and binary operators -/

@[step] theorem unary_slim_spec (op : types.UnaryOp) (s1 : types.Slim) (ty : types.CedarType) :
    comb.unary_slim op s1 ty ⦃ s => slimSz s ≤ slimSz s1 ⦄ := by
  unfold comb.unary_slim
  bnd

@[step] theorem unary_ty_spec (op : types.UnaryOp) (t : types.CedarType) :
    comb.unary_ty op t ⦃ _ => True ⦄ := by
  unfold comb.unary_ty
  cases op <;> cases t <;> tot2

@[step] theorem type_of_unary_app_spec (op : types.UnaryOp) (s1 : types.Slim) (e1 : types.Expr) :
    comb.type_of_unary_app op s1 e1 ⦃ o => outSz o ≤ slimSz s1 ⦄ := by
  unfold comb.type_of_unary_app
  bnd

@[step] theorem binary_slim_spec (op : types.BinaryOp) (s1 s2 : types.Slim) (ty : types.CedarType)
    (h : slimSz s1 + slimSz s2 ≤ Usize.max) :
    comb.binary_slim op s1 s2 ty ⦃ s => slimSz s ≤ slimSz s1 + slimSz s2 ⦄ := by
  unfold comb.binary_slim
  simp only [slimSz] at h
  bnd

@[step] theorem lit_pair_eq_spec (x1 x2 : types.Expr) : comb.lit_pair_eq x1 x2 ⦃ _ => True ⦄ := by
  unfold comb.lit_pair_eq
  tot2

@[step] theorem eq_ty_spec (t1 t2 : types.CedarType) (x1 x2 : types.Expr) :
    comb.eq_ty t1 t2 x1 x2 ⦃ _ => True ⦄ := by
  unfold comb.eq_ty
  tot2

@[step] theorem entity_uid_spec (x : types.Expr) : comb.entity_uid x ⦃ _ => True ⦄ := by
  unfold comb.entity_uid
  tot2

theorem entity_uids_list_loop_tot (xs : alloc.vec.Vec types.Expr) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Uid) (i : Usize), xs.val.length - i.val = n →
      i.val ≤ xs.val.length → out.val.length ≤ i.val →
      comb.entity_uids_list_loop xs out i ⦃ _ => True ⦄ := by
  have := vec_len_le xs
  clear entity_uids_list_loop_tot
  intro n
  induction n with
  | zero => intro out i hn hi ho; rw [comb.entity_uids_list_loop.eq_1]; tot3
  | succ n ih => intro out i hn hi ho; rw [comb.entity_uids_list_loop.eq_1]; tot3

@[step] theorem entity_uids_list_spec (xs : alloc.vec.Vec types.Expr) :
    comb.entity_uids_list xs ⦃ _ => True ⦄ :=
  entity_uids_list_loop_tot xs _ _ 0#usize rfl (by simp) (by simp)

@[step] theorem entity_uids_spec (x : types.Expr) : comb.entity_uids x ⦃ _ => True ⦄ := by
  unfold comb.entity_uids
  tot2

@[step] theorem action_uid_spec (x : types.Expr) (acts : alloc.vec.Vec types.ActsEntry) :
    comb.action_uid x acts ⦃ _ => True ⦄ := by
  unfold comb.action_uid
  tot2

@[step] theorem in_ety_spec (env : types.Env) (e1 e2 : types.Name) :
    comb.in_ety env e1 e2 ⦃ _ => True ⦄ := by
  unfold comb.in_ety
  tot2

@[step] theorem type_of_in_e_spec (e1 e2 : types.Name) (x1 x2 : types.Expr) (env : types.Env) :
    comb.type_of_in_e e1 e2 x1 x2 env ⦃ _ => True ⦄ := by
  unfold comb.type_of_in_e
  tot2

theorem any_act_descendent_of_loop_tot (acts : alloc.vec.Vec types.ActsEntry) (u1 : types.Uid)
    (uids : alloc.vec.Vec types.Uid) (i : Usize) :
    comb.any_act_descendent_of_loop acts u1 uids i ⦃ _ => True ⦄ := by
  loop_tot uids i comb.any_act_descendent_of_loop.eq_1

@[step] theorem any_act_descendent_of_spec (acts : alloc.vec.Vec types.ActsEntry) (u1 : types.Uid)
    (uids : alloc.vec.Vec types.Uid) : comb.any_act_descendent_of acts u1 uids ⦃ _ => True ⦄ :=
  any_act_descendent_of_loop_tot acts u1 uids 0#usize

@[step] theorem type_of_in_s_spec (e1 e2 : types.Name) (x1 x2 : types.Expr) (env : types.Env) :
    comb.type_of_in_s e1 e2 x1 x2 env ⦃ _ => True ⦄ := by
  unfold comb.type_of_in_s
  tot2

@[step] theorem ets_tags_spec (ets : alloc.vec.Vec types.EtsEntry) (ety : types.Name) :
    comb.ets_tags ets ety ⦃ _ => True ⦄ := by
  unfold comb.ets_tags
  obtain ⟨o, ho, hlt⟩ := spec_ok_exists (find_ets_lt ets ety)
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some i =>
    dsimp only
    rw [index_ok _ _ (hlt i rfl), Std.bind_ok]
    tot2

/-- The capabilities `typeOfHasTag` learns: at most one. -/
@[step] theorem type_of_has_tag_spec (ety : types.Name) (x t : types.Expr)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb.type_of_has_tag ety x t c env ⦃ o => capsLe1 o ⦄ := by
  unfold comb.type_of_has_tag
  bnd

@[step] theorem type_of_get_tag_spec (ety : types.Name) (x t : types.Expr)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb.type_of_get_tag ety x t c env ⦃ o => capsLe1 o ⦄ := by
  unfold comb.type_of_get_tag
  bnd

@[step] theorem if_lub_then_bool_spec (t1 t2 : types.CedarType) :
    comb.if_lub_then_bool t1 t2 ⦃ o => capsLe1 o ⦄ := by
  unfold comb.if_lub_then_bool
  bnd

@[step] theorem no_caps_spec (ty : types.CedarType) :
    comb.no_caps ty ⦃ o => capsLe1 o ⦄ := by
  unfold comb.no_caps
  bnd

@[step] theorem sets_ty_spec (t1 t2 : types.CedarType) :
    comb.sets_ty t1 t2 ⦃ o => capsLe1 o ⦄ := by
  unfold comb.sets_ty
  bnd

@[step] theorem mem_set_ty_spec (e1 : types.Name) (t3 : types.CedarType) (x1 x2 : types.Expr)
    (env : types.Env) : comb.mem_set_ty e1 t3 x1 x2 env ⦃ o => capsLe1 o ⦄ := by
  unfold comb.mem_set_ty
  bnd

@[step] theorem mem_ty_spec (t1 t2 : types.CedarType) (x1 x2 : types.Expr) (env : types.Env) :
    comb.mem_ty t1 t2 x1 x2 env ⦃ o => capsLe1 o ⦄ := by
  unfold comb.mem_ty
  bnd

@[step] theorem tag_ty_spec (get : Bool) (t1 t2 : types.CedarType) (x1 x2 : types.Expr)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb.tag_ty get t1 t2 x1 x2 c env ⦃ o => capsLe1 o ⦄ := by
  unfold comb.tag_ty
  bnd

@[step] theorem ordered_pair_spec (t1 t2 : types.CedarType) :
    comb.ordered_pair t1 t2 ⦃ _ => True ⦄ := by
  unfold comb.ordered_pair
  tot2

@[step] theorem int_pair_spec (t1 t2 : types.CedarType) : comb.int_pair t1 t2 ⦃ _ => True ⦄ := by
  unfold comb.int_pair
  tot2

@[step] theorem binary_ty_spec (op : types.BinaryOp) (t1 t2 : types.CedarType)
    (x1 x2 : types.Expr) (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb.binary_ty op t1 t2 x1 x2 c env ⦃ o => capsLe1 o ⦄ := by
  unfold comb.binary_ty
  cases op <;> bnd

/-- `type_of_binary_app`: the reads are those of the two operands, the capabilities at most one. -/
@[step] theorem type_of_binary_app_spec (op : types.BinaryOp) (s1 : types.Slim) (e1 : types.Expr)
    (s2 : types.Slim) (e2 x1 x2 : types.Expr) (c : alloc.vec.Vec types.Cap) (env : types.Env)
    (h : slimSz s1 + slimSz s2 ≤ Usize.max) :
    comb.type_of_binary_app op s1 e1 s2 e2 x1 x2 c env ⦃ o =>
      outSz o ≤ slimSz s1 + slimSz s2 + 1 ⦄ := by
  unfold comb.type_of_binary_app
  obtain ⟨o, ho, hc⟩ := spec_ok_exists (binary_ty_spec op s1.ty s2.ty x1 x2 c env)
  rw [ho, Std.bind_ok]
  rcases o with _ | ⟨ty, cs⟩
  · simp
  · simp only [capsLe1_some] at hc
    bnd

end CedarcProofs
