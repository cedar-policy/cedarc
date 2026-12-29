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
import CedarcProofs.Total.Comb
import CedarcProofs.Total.Canon

/-!
# Totality and size of the `||`, `has`, set and record combinators

`comb_attr.rs`. Sizes are stated with `slimSz` and `outSz` (`Total/Comb.lean`).

`type_of_ext_has_attr` walks the attributes of `x has a.b.c` one at a time. It learns at most one
capability per attribute, so its capabilities number at most `attrs.len - i`. The input
capabilities grow by one per attribute on the way down, so the hypothesis is
`c.len + (attrs.len - i) ≤ Usize.max`.

The loops over a vector of results add the lengths of the reads of the items, so they need the sum
to fit in a `Vec`: `outsSz rs` is that sum.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-- The capabilities of an optional boolean-and-capabilities result number at most `k`. -/
def capsLeB (k : Nat) : Option (types.BoolType × alloc.vec.Vec types.Cap) → Prop
  | none => True
  | some p => p.2.val.length ≤ k

theorem capsLeB_none (k : Nat) : capsLeB k none = True := rfl
theorem capsLeB_some (k : Nat) (p : types.BoolType × alloc.vec.Vec types.Cap) :
    capsLeB k (some p) = (p.2.val.length ≤ k) := rfl

open Lean Elab Tactic in
/-- Split the first hypothesis of product type, so that `let (a, b) := p` reduces. -/
elab "destruct_pair" : tactic => do
  let g ← getMainGoal
  let lctx ← g.withContext getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← g.withContext (Meta.whnfR d.type)
    if ty.isAppOf ``Prod then
      let gs ← g.cases d.fvarId
      replaceMainGoal (gs.map (fun (sg : Meta.CasesSubgoal) => sg.mvarId)).toList
      return
  throwError "no hypothesis of product type"

/-- `bnd` for the loops and chains: it also splits the pairs that the steps return. -/
macro "bnd2" : tactic =>
  `(tactic| ((repeat' (first
      | step
      | rw [WP.spec_ok]
      | simp only [Std.bind_ok]
      | destruct_pair
      | simp only [uncurry_apply_pair]
      | split)) <;>
    (try subst_vars) <;>
    (try simp_all only [slimSz, outSz, rlen_none, rlen_some, vec_new_len, vec_new_val,
      usize_zero_val, capsLe1_none, capsLe1_some, capsLeB_none, capsLeB_some, List.length_append,
      List.length_cons, List.length_nil, List.nil_append, Nat.sub_zero]) <;> (try omega)))

/-! ## `||` -/

@[step] theorem or_slim_spec (s1 s2 : types.Slim) (ty : types.CedarType)
    (h : slimSz s1 + slimSz s2 ≤ Usize.max) :
    comb_attr.or_slim s1 s2 ty ⦃ s => slimSz s ≤ slimSz s1 + slimSz s2 ⦄ := by
  unfold comb_attr.or_slim
  simp only [slimSz] at h
  bnd

@[step] theorem or_expr_spec (a b : types.Expr) : comb_attr.or_expr a b ⦃ _ => True ⦄ := by
  unfold comb_attr.or_expr; simp

@[step] theorem type_of_or_spec (s1 : alloc.rc.Rc types.Slim) (e1 : types.Expr)
    (c1 : alloc.vec.Vec types.Cap) (r2 : types.Out)
    (h : max (slimSz s1) c1.val.length + outSz r2 ≤ Usize.max) :
    comb_attr.type_of_or s1 e1 c1 r2 ⦃ o =>
      outSz o ≤ max (slimSz s1) c1.val.length + outSz r2 ⦄ := by
  unfold comb_attr.type_of_or
  cases r2 <;> bnd

/-! ## `has` -/

@[step] theorem has_attr_in_record_spec (rty : alloc.vec.Vec types.Field) (x : types.Expr)
    (a : alloc.vec.Vec Std.U8) (c : alloc.vec.Vec types.Cap) (known : Bool) :
    comb_attr.has_attr_in_record rty x a c known ⦃ p => p.2.val.length ≤ 1 ⦄ := by
  unfold comb_attr.has_attr_in_record
  bnd

@[step] theorem has_attr_ty_spec (t : types.CedarType) (x : types.Expr) (a : alloc.vec.Vec Std.U8)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb_attr.has_attr_ty t x a c env ⦃ o => capsLe1 o ⦄ := by
  unfold comb_attr.has_attr_ty
  bnd

@[step] theorem has_attr_slim_spec (s1 : types.Slim) (e1 : types.Expr) (a : alloc.vec.Vec Std.U8)
    (ty : types.CedarType) :
    comb_attr.has_attr_slim s1 e1 a ty ⦃ s => slimSz s ≤ slimSz s1 + 1 ⦄ := by
  unfold comb_attr.has_attr_slim
  bnd

@[step] theorem type_of_has_attr_spec (s1 : types.Slim) (e1 x : types.Expr)
    (a : alloc.vec.Vec Std.U8) (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb_attr.type_of_has_attr s1 e1 x a c env ⦃ o => outSz o ≤ slimSz s1 + 1 ⦄ := by
  unfold comb_attr.type_of_has_attr
  obtain ⟨o, ho, hc⟩ := spec_ok_exists (has_attr_ty_spec s1.ty x a c env)
  rw [ho, Std.bind_ok]
  rcases o with _ | ⟨ty, cs⟩
  · simp
  · simp only [capsLe1_some] at hc
    bnd

@[step] theorem get_attr_in_record_ty_spec (rty : alloc.vec.Vec types.Field) (x : types.Expr)
    (a : alloc.vec.Vec Std.U8) (c : alloc.vec.Vec types.Cap) :
    comb_attr.get_attr_in_record_ty rty x a c ⦃ _ => True ⦄ := by
  unfold comb_attr.get_attr_in_record_ty
  obtain ⟨o, ho, hlt⟩ := spec_ok_exists (find_field_spec rty a)
  rw [ho, Std.bind_ok]
  cases o with
  | none => simp
  | some j =>
    dsimp only
    rw [index_ok _ _ (hlt j rfl), Std.bind_ok]
    tot2

@[step] theorem get_attr_ty_spec (t : types.CedarType) (x : types.Expr) (a : alloc.vec.Vec Std.U8)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) :
    comb_attr.get_attr_ty t x a c env ⦃ _ => True ⦄ := by
  unfold comb_attr.get_attr_ty
  tot2

/-! ## `has` chains -/

/-- `type_of_ext_has_attr` and `ext_has_attr_rest` together, by induction on the attributes left. -/
theorem ext_has_attr_tot (attrs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ k : Nat,
      (∀ (i : Usize) (t : types.CedarType) (x : types.Expr) (c : alloc.vec.Vec types.Cap)
          (env : types.Env), attrs.val.length - i.val = k →
        c.val.length + (attrs.val.length - i.val) ≤ Usize.max →
        comb_attr.type_of_ext_has_attr t x attrs i c env ⦃ o =>
          capsLeB (attrs.val.length - i.val) o ⦄) ∧
      (∀ (i : Usize) (t : types.CedarType) (x : types.Expr) (ty_has : types.CedarType)
          (ci c : alloc.vec.Vec types.Cap) (env : types.Env), attrs.val.length - i.val = k →
        ci.val.length ≤ 1 → c.val.length + (attrs.val.length - i.val) ≤ Usize.max →
        comb_attr.ext_has_attr_rest t x attrs i ty_has ci c env ⦃ o =>
          capsLeB (attrs.val.length - i.val) o ⦄) := by
  have hmax := vec_len_le attrs
  intro k
  induction k with
  | zero =>
    refine ⟨fun i t x c env hk hc => ?_, fun i t x ty_has ci c env hk hci hc => ?_⟩
    · rw [comb_attr.type_of_ext_has_attr.eq_1]
      have : i ≥ alloc.vec.Vec.len attrs := by
        rw [ge_iff_le, UScalar.le_equiv]; simp [alloc.vec.Vec.len]; omega
      simp [this, capsLeB]
    · rw [comb_attr.ext_has_attr_rest.eq_1]
      have : i ≥ alloc.vec.Vec.len attrs := by
        rw [ge_iff_le, UScalar.le_equiv]; simp [alloc.vec.Vec.len]; omega
      simp [this, capsLeB]
  | succ k ih =>
    obtain ⟨ih1, -⟩ := ih
    have hrest : ∀ (i : Usize) (t : types.CedarType) (x : types.Expr) (ty_has : types.CedarType)
        (ci c : alloc.vec.Vec types.Cap) (env : types.Env), attrs.val.length - i.val = k + 1 →
        ci.val.length ≤ 1 → c.val.length + (attrs.val.length - i.val) ≤ Usize.max →
        comb_attr.ext_has_attr_rest t x attrs i ty_has ci c env ⦃ o =>
          capsLeB (attrs.val.length - i.val) o ⦄ := by
      intro i t x ty_has ci c env hk hci hc
      have hlt : i.val < attrs.val.length := by omega
      rw [comb_attr.ext_has_attr_rest.eq_1]
      have : ¬ i ≥ alloc.vec.Vec.len attrs := by
        rw [ge_iff_le, UScalar.le_equiv]; simp [alloc.vec.Vec.len]; omega
      simp only [this, ↓reduceIte]
      bnd2
    refine ⟨fun i t x c env hk hc => ?_, hrest⟩
    have hlt : i.val < attrs.val.length := by omega
    rw [comb_attr.type_of_ext_has_attr.eq_1]
    have : ¬ i ≥ alloc.vec.Vec.len attrs := by
      rw [ge_iff_le, UScalar.le_equiv]; simp [alloc.vec.Vec.len]; omega
    simp only [this, ↓reduceIte]
    bnd2

@[step] theorem type_of_ext_has_attr_spec (t : types.CedarType) (x : types.Expr)
    (attrs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (c : alloc.vec.Vec types.Cap)
    (env : types.Env) (h : c.val.length + (attrs.val.length - i.val) ≤ Usize.max) :
    comb_attr.type_of_ext_has_attr t x attrs i c env ⦃ o =>
      capsLeB (attrs.val.length - i.val) o ⦄ :=
  (ext_has_attr_tot attrs _).1 i t x c env rfl h

@[step] theorem ext_has_attr_rest_spec (t : types.CedarType) (x : types.Expr)
    (attrs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) (ty_has : types.CedarType)
    (ci c : alloc.vec.Vec types.Cap) (env : types.Env) (hci : ci.val.length ≤ 1)
    (h : c.val.length + (attrs.val.length - i.val) ≤ Usize.max) :
    comb_attr.ext_has_attr_rest t x attrs i ty_has ci c env ⦃ o =>
      capsLeB (attrs.val.length - i.val) o ⦄ :=
  (ext_has_attr_tot attrs _).2 i t x ty_has ci c env rfl hci h

theorem cons_attr_loop_spec (rest : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    ∀ (n : Nat) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize),
      rest.val.length - i.val = n → i.val ≤ rest.val.length →
      out.val.length + (rest.val.length - i.val) ≤ Usize.max →
      comb_attr.cons_attr_loop rest out i ⦃ r =>
        r.val.length = out.val.length + (rest.val.length - i.val) ⦄ := by
  have := vec_len_le rest
  clear cons_attr_loop_spec
  intro n
  induction n with
  | zero => intro out i hn hi ho; rw [comb_attr.cons_attr_loop.eq_1]; tot3
  | succ n ih => intro out i hn hi ho; rw [comb_attr.cons_attr_loop.eq_1]; tot3

@[step] theorem cons_attr_spec (a : alloc.vec.Vec Std.U8) (rest : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (h : rest.val.length + 1 ≤ Usize.max) :
    comb_attr.cons_attr a rest ⦃ r => r.val.length = rest.val.length + 1 ⦄ := by
  unfold comb_attr.cons_attr
  step*
  refine WP.spec_mono (cons_attr_loop_spec rest _ out 0#usize rfl (by simp)
    (by simp [out_post]; omega)) ?_
  intro r hr; simp [hr, out_post]; omega

/-- The node `x has a.rest`: the capabilities number at most `rest.len + 1`, and the reads are
those of the operand. -/
@[step] theorem type_of_ext_has_attr_node_spec (s1 : types.Slim) (e1 x : types.Expr)
    (a : alloc.vec.Vec Std.U8) (rest : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (c : alloc.vec.Vec types.Cap) (env : types.Env)
    (h : c.val.length + (rest.val.length + 1) ≤ Usize.max) :
    comb_attr.type_of_ext_has_attr_node s1 e1 x a rest c env ⦃ o =>
      outSz o ≤ max (slimSz s1) (rest.val.length + 1) ⦄ := by
  unfold comb_attr.type_of_ext_has_attr_node
  bnd2

/-! ## Vectors of results: sets, records, calls -/

/-- The sum of `outSz` over a list of results. -/
def outsSz : List types.Out → Nat
  | [] => 0
  | o :: l => outSz o + outsSz l

theorem outsSz_drop (l : List types.Out) (i : Nat) (h : i < l.length) :
    outsSz (l.drop i) = outSz l[i] + outsSz (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem outsSz_drop_len (l : List types.Out) : outsSz (l.drop l.length) = 0 := by
  simp [outsSz]

theorem outs_typed_loop_spec (rs : alloc.vec.Vec types.Out) (i : Usize) :
    comb_attr.outs_typed_loop rs i ⦃ _ => True ⦄ := by
  loop_tot rs i comb_attr.outs_typed_loop.eq_1

@[step] theorem outs_typed_spec (rs : alloc.vec.Vec types.Out) :
    comb_attr.outs_typed rs ⦃ _ => True ⦄ :=
  outs_typed_loop_spec rs 0#usize

theorem outs_safe_loop_spec (rs : alloc.vec.Vec types.Out) (i : Usize) :
    comb_attr.outs_safe_loop rs i ⦃ _ => True ⦄ := by
  loop_tot rs i comb_attr.outs_safe_loop.eq_1

@[step] theorem outs_safe_spec (rs : alloc.vec.Vec types.Out) :
    comb_attr.outs_safe rs ⦃ _ => True ⦄ :=
  outs_safe_loop_spec rs 0#usize

theorem outs_lub_loop_spec (rs : alloc.vec.Vec types.Out) (acc : types.CedarType) (i : Usize) :
    comb_attr.outs_lub_loop rs acc i ⦃ _ => True ⦄ := by
  induction hm : rs.val.length - i.val generalizing i acc with
  | zero => rw [comb_attr.outs_lub_loop.eq_1]; split <;> (try (exfalso; simp_all; scalar_tac)); tot2
  | succ k ih => rw [comb_attr.outs_lub_loop.eq_1]; tot2

@[step] theorem outs_lub_spec (rs : alloc.vec.Vec types.Out) :
    comb_attr.outs_lub rs ⦃ _ => True ⦄ := by
  unfold comb_attr.outs_lub
  by_cases h0 : alloc.vec.Vec.len rs = 0#usize
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < rs.val.length := by
      by_contra hc
      apply h0; apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len]
      exact List.length_eq_zero_iff.mp (by omega)
    rw [index_ok _ 0#usize hpos, Std.bind_ok]
    split
    · simp
    · simp
    · simp only [deref_bind]
      rw [clone_cty_total, Std.bind_ok]
      exact outs_lub_loop_spec _ _ _

theorem outs_exprs_loop_spec (rs : alloc.vec.Vec types.Out) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Expr) (i : Usize), rs.val.length - i.val = n →
      i.val ≤ rs.val.length → out.val.length ≤ i.val →
      comb_attr.outs_exprs_loop rs out i ⦃ _ => True ⦄ := by
  have := vec_len_le rs
  clear outs_exprs_loop_spec
  intro n
  induction n with
  | zero => intro out i hn hi ho; rw [comb_attr.outs_exprs_loop.eq_1]; tot3
  | succ n ih => intro out i hn hi ho; rw [comb_attr.outs_exprs_loop.eq_1]; tot3

@[step] theorem outs_exprs_spec (rs : alloc.vec.Vec types.Out) :
    comb_attr.outs_exprs rs ⦃ _ => True ⦄ :=
  outs_exprs_loop_spec rs _ _ 0#usize rfl (by simp) (by simp)

/-- `take_out` keeps the length of the vector. -/
@[step] theorem take_out_spec (rs : alloc.vec.Vec types.Out) (i : Usize)
    (h : i.val < rs.val.length) :
    walk.take_out rs i ⦃ p => p.2.val.length = rs.val.length ⦄ := by
  unfold walk.take_out
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  rw [← alloc.vec.Vec.index_slice_index, index_ok _ _ h]
  simp [core.mem.swap]

theorem take_exprs_loop_spec :
    ∀ (n : Nat) (rs : alloc.vec.Vec types.Out) (out : alloc.vec.Vec types.Expr) (i : Usize),
      rs.val.length - i.val = n → i.val ≤ rs.val.length → out.val.length ≤ i.val →
      comb_attr.take_exprs_loop rs out i ⦃ _ => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs out i hn hi ho
    rw [comb_attr.take_exprs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro rs out i hn hi ho
    have := vec_len_le rs
    rw [comb_attr.take_exprs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨⟨o, rs1⟩, hp, hl⟩ := spec_ok_exists (take_out_spec rs i (by omega))
    rw [hp, Std.bind_ok]
    dsimp only at hl ⊢
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    simp only [uncurry_apply_pair]
    cases o with
    | Typed s e c =>
      obtain ⟨o1, ho1, eo1⟩ := push_ok out e (by omega)
      simp only [ho1, Std.bind_ok, hi1]
      exact ih rs1 o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
    | _ =>
      simp only [Std.bind_ok, hi1]
      exact ih rs1 out i1 (by omega) (by omega) (by omega)

@[step] theorem take_exprs_spec (rs : alloc.vec.Vec types.Out) :
    comb_attr.take_exprs rs ⦃ _ => True ⦄ :=
  take_exprs_loop_spec _ rs _ 0#usize rfl (by simp) (by simp)

theorem outs_reads_loop0_loop0_spec (r : alloc.vec.Vec types.Read) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Read) (j : Usize), r.val.length - j.val = n →
      j.val ≤ r.val.length → out.val.length + (r.val.length - j.val) ≤ Usize.max →
      comb_attr.outs_reads_loop0_loop0 out r j ⦃ o =>
        o.val.length = out.val.length + (r.val.length - j.val) ⦄ := by
  have := vec_len_le r
  clear outs_reads_loop0_loop0_spec
  intro n
  induction n with
  | zero => intro out j hn hj ho; rw [comb_attr.outs_reads_loop0_loop0.eq_1]; tot3
  | succ n ih => intro out j hn hj ho; rw [comb_attr.outs_reads_loop0_loop0.eq_1]; tot3

theorem outs_reads_loop0_spec (rs : alloc.vec.Vec types.Out) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Read) (i : Usize), rs.val.length - i.val = n →
      i.val ≤ rs.val.length → out.val.length + outsSz (rs.val.drop i.val) ≤ Usize.max →
      comb_attr.outs_reads_loop0 rs out i ⦃ o =>
        rlen o ≤ out.val.length + outsSz (rs.val.drop i.val) ⦄ := by
  have := vec_len_le rs
  clear outs_reads_loop0_spec
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [comb_attr.outs_reads_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok, rlen]; omega
  | succ n ih =>
    intro out i hn hi ho
    rw [comb_attr.outs_reads_loop0.eq_1]
    have hlt : i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    have hlt' : i.val < rs.val.length := by omega
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    rw [outsSz_drop _ _ hlt'] at ho ⊢
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hx : rs.val[i.val] with _ | _ | ⟨s, e, c⟩
    · simp only [hi1, Std.bind_ok]
      refine WP.spec_mono (ih out i1 (by omega) (by omega) (by rw [ei1]; simp [outSz] at ho ⊢; omega)) ?_
      intro o h; rw [ei1] at h; simp [outSz]; omega
    · simp only [hi1, Std.bind_ok]
      refine WP.spec_mono (ih out i1 (by omega) (by omega) (by rw [ei1]; simp [outSz] at ho ⊢; omega)) ?_
      intro o h; rw [ei1] at h; simp [outSz]; omega
    · simp only [deref_bind]
      rw [hx] at ho
      rcases hr : s.reads with _ | rd
      · simp [rlen]
      · simp only []
        have hrd : rd.val.length ≤ outSz (types.Out.Typed s e c) := by
          simp [outSz, slimSz, hr, rlen]
        obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists
          (outs_reads_loop0_loop0_spec rd _ out 0#usize rfl (by simp) (by simp; omega))
        rw [ho1, Std.bind_ok, hi1, Std.bind_ok]
        simp only [usize_zero_val, Nat.sub_zero] at eo1
        refine WP.spec_mono (ih o1 i1 (by omega) (by omega) (by rw [ei1, eo1]; omega)) ?_
        intro o h; rw [ei1, eo1] at h; omega

/-- The reads of a vector of results: at most the sum of their sizes. -/
@[step] theorem outs_reads_spec (rs : alloc.vec.Vec types.Out) (h : outsSz rs.val ≤ Usize.max) :
    comb_attr.outs_reads rs ⦃ o => rlen o ≤ outsSz rs.val ⦄ := by
  unfold comb_attr.outs_reads
  refine WP.spec_mono (outs_reads_loop0_spec rs _ _ 0#usize rfl (by simp) (by simpa using h)) ?_
  intro o ho; simpa using ho

/-- `type_of_set`: no capabilities; the reads are those of the elements. -/
@[step] theorem type_of_set_spec (rs : alloc.vec.Vec types.Out) (h : outsSz rs.val ≤ Usize.max) :
    comb_attr.type_of_set rs ⦃ o => outSz o ≤ outsSz rs.val ⦄ := by
  unfold comb_attr.type_of_set
  bnd2

/-- `rec_outs` copies the results of the fields. -/
theorem rec_outs_loop_spec (ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Out)) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Out) (i : Usize), ars.val.length - i.val = n →
      i.val ≤ ars.val.length → out.val.length ≤ i.val →
      comb_attr.rec_outs_loop ars out i ⦃ r =>
        r.val = out.val ++ (ars.val.drop i.val).map Prod.snd ⦄ := by
  have := vec_len_le ars
  clear rec_outs_loop_spec
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [comb_attr.rec_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ars := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show ars.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro out i hn hi ho
    rw [comb_attr.rec_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ars := by rw [usize_lt_len]; omega
    have hlt' : i.val < ars.val.length := by omega
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hx : ars.val[i.val] with ⟨a, o⟩
    simp only [uncurry_apply_pair]
    have hd : ars.val.drop i.val = (a, o) :: ars.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt', hx]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    have key : ∀ (q : Result (alloc.vec.Vec types.Out)), q = ok o1 →
        (do let out1 ← q; let i2 ← i + 1#usize; comb_attr.rec_outs_loop ars out1 i2) ⦃ r =>
          r.val = out.val ++ (ars.val.drop i.val).map Prod.snd ⦄ := by
      intro q hq
      rw [hq, Std.bind_ok, hi1, Std.bind_ok]
      refine WP.spec_mono (ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)) ?_
      intro r hr; rw [hr, eo1, hd, ei1]; simp
    cases o with
    | Dead => exact key _ ho1
    | Error => exact key _ ho1
    | Typed s e c =>
      simp only [rc_clone_bind]
      rw [clone_expr_total, Std.bind_ok, clone_caps_total, Std.bind_ok]
      exact key _ ho1

@[step] theorem rec_outs_spec (ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Out)) :
    comb_attr.rec_outs ars ⦃ r => r.val = ars.val.map Prod.snd ⦄ := by
  unfold comb_attr.rec_outs
  refine WP.spec_mono (rec_outs_loop_spec ars _ _ 0#usize rfl (by simp) (by simp)) ?_
  intro r hr; simpa using hr

theorem rec_parts_loop_spec (ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Out)) :
    ∀ (n : Nat) (es : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr))
      (fs : alloc.vec.Vec types.Field) (i : Usize), ars.val.length - i.val = n →
      i.val ≤ ars.val.length → es.val.length ≤ i.val → fs.val.length ≤ i.val →
      comb_attr.rec_parts_loop ars es fs i ⦃ _ => True ⦄ := by
  have := vec_len_le ars
  clear rec_parts_loop_spec
  intro n
  induction n with
  | zero =>
    intro es fs i hn hi he hf
    rw [comb_attr.rec_parts_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ars := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro es fs i hn hi he hf
    rw [comb_attr.rec_parts_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ars := by rw [usize_lt_len]; omega
    have hlt' : i.val < ars.val.length := by omega
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hx : ars.val[i.val] with ⟨a, o⟩
    simp only [uncurry_apply_pair]
    cases o with
    | Dead =>
      simp only [Std.bind_ok, uncurry_apply_pair, hi1]
      exact ih es fs i1 (by omega) (by omega) (by omega) (by omega)
    | Error =>
      simp only [Std.bind_ok, uncurry_apply_pair, hi1]
      exact ih es fs i1 (by omega) (by omega) (by omega) (by omega)
    | Typed s e c =>
      simp only [deref_bind]
      rw [clone_bytes_total, Std.bind_ok, clone_expr_total, Std.bind_ok]
      obtain ⟨es1, hes1, ees1⟩ := push_ok es (a, e) (by omega)
      rw [hes1, Std.bind_ok]
      simp only [Std.bind_ok]
      rw [clone_cty_total, Std.bind_ok]
      obtain ⟨fs1, hfs1, efs1⟩ := push_ok fs (types.Field.mk a true s.ty) (by omega)
      rw [hfs1, Std.bind_ok]
      simp only [Std.bind_ok, uncurry_apply_pair, hi1]
      exact ih es1 fs1 i1 (by omega) (by omega) (by rw [ees1]; simp; omega)
        (by rw [efs1]; simp; omega)

@[step] theorem rec_parts_spec (ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Out)) :
    comb_attr.rec_parts ars ⦃ _ => True ⦄ :=
  rec_parts_loop_spec ars _ _ _ 0#usize rfl (by simp) (by simp) (by simp)

attribute [local step] canonicalize_spec

/-- `type_of_record`: no capabilities; the reads are those of the fields. -/
@[step] theorem type_of_record_spec (ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Out))
    (h : outsSz (ars.val.map Prod.snd) ≤ Usize.max) :
    comb_attr.type_of_record ars ⦃ o => outSz o ≤ outsSz (ars.val.map Prod.snd) ⦄ := by
  unfold comb_attr.type_of_record
  bnd2

end CedarcProofs
