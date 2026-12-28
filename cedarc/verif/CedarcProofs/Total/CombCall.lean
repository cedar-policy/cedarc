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
import CedarcProofs.Total.CombAttr
import CommonProofs.Complete

/-!
# Totality and size of the call combinators

`comb_call.rs`. The constructors call the parsers of `cedar-common` on the whole string, whose
totality is `decimal_parse_total`, `ip_total`, `datetime_parse_total` and `duration_parse_total`.
A call has no capabilities and the reads of its arguments, so its size is bounded by `outsSz` of
the argument results.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

@[step] theorem ctor_accepts_spec (f : types.ExtFun) (s : alloc.vec.Vec Std.U8) :
    comb_call.ctor_accepts f s ⦃ _ => True ⦄ := by
  unfold comb_call.ctor_accepts
  have h2 : (alloc.vec.Vec.len s).val ≤ (alloc.vec.Vec.deref s).val.length := by
    simp [alloc.vec.Vec.len, alloc.vec.Vec.deref]
  have h1 : (0#usize).val ≤ (alloc.vec.Vec.len s).val := by simp
  cases f
  case Decimal =>
    obtain ⟨o, ho, -⟩ := spec_ok_exists (CommonProofs.decimal_parse_total _ _ _ h1 h2)
    simp only [ho, Std.bind_ok]; cases o <;> simp
  case Ip =>
    obtain ⟨o, ho, -⟩ := spec_ok_exists (CommonProofs.ip_total _ _ _ h1 h2)
    simp only [ho, Std.bind_ok]; cases o <;> simp
  case Datetime =>
    obtain ⟨o, ho, -⟩ := spec_ok_exists (CommonProofs.datetime_parse_total _ _ _ h1 h2)
    simp only [ho, Std.bind_ok]; cases o <;> simp
  case Duration =>
    obtain ⟨o, ho, -⟩ := spec_ok_exists (CommonProofs.duration_parse_total _ _ _ h1 h2)
    simp only [ho, Std.bind_ok]; cases o <;> simp
  all_goals simp

@[step] theorem lit_str_spec (xs : alloc.vec.Vec types.Expr) : comb_call.lit_str xs ⦃ _ => True ⦄ := by
  unfold comb_call.lit_str
  by_cases h : alloc.vec.Vec.len xs != 1#usize
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hl : xs.val.length = 1 := by simp [alloc.vec.Vec.len] at h; exact h
    rw [index_ok _ 0#usize (by simp [hl]), Std.bind_ok]
    tot2

@[step] theorem safe_ctor_spec (f : types.ExtFun) (xs : alloc.vec.Vec types.Expr) :
    comb_call.safe_ctor f xs ⦃ _ => True ⦄ := by
  unfold comb_call.safe_ctor; tot2

@[step] theorem safe_call_spec (f : types.ExtFun) (xs : alloc.vec.Vec types.Expr) :
    comb_call.safe_call f xs ⦃ _ => True ⦄ := by
  unfold comb_call.safe_call; cases f <;> tot2

@[step] theorem ty_if_spec (b : Bool) (ty : types.CedarType) : comb_call.ty_if b ty ⦃ _ => True ⦄ := by
  unfold comb_call.ty_if; cases b <;> simp

@[step] theorem ty_ext_spec (r : types.Out) (e : types.ExtType) : comb_call.ty_ext r e ⦃ _ => True ⦄ := by
  unfold comb_call.ty_ext; tot2

@[step] theorem args1_spec (rs : alloc.vec.Vec types.Out) (e : types.ExtType) :
    comb_call.args1 rs e ⦃ _ => True ⦄ := by
  unfold comb_call.args1
  by_cases h : alloc.vec.Vec.len rs = 1#usize
  · have hl : rs.val.length = 1 := by
      have := congrArg UScalar.val h; simpa [alloc.vec.Vec.len] using this
    simp only [h, ↓reduceIte]
    rw [index_ok _ 0#usize (by simp [hl]), Std.bind_ok]
    exact ty_ext_spec _ _
  · simp [h]

@[step] theorem args2_spec (rs : alloc.vec.Vec types.Out) (e1 e2 : types.ExtType) :
    comb_call.args2 rs e1 e2 ⦃ _ => True ⦄ := by
  unfold comb_call.args2
  by_cases h : alloc.vec.Vec.len rs = 2#usize
  · have hl : rs.val.length = 2 := by
      have := congrArg UScalar.val h; simpa [alloc.vec.Vec.len] using this
    simp only [h, ↓reduceIte]
    rw [index_ok _ 0#usize (by simp [hl]), Std.bind_ok]
    step
    split
    · step*
    · simp
  · simp [h]

theorem type_of_is_in_range_loop_spec (rs : alloc.vec.Vec types.Out) (i : Usize) :
    comb_call.type_of_is_in_range_loop rs i ⦃ _ => True ⦄ := by
  loop_tot rs i comb_call.type_of_is_in_range_loop.eq_1

@[step] theorem type_of_is_in_range_spec (rs : alloc.vec.Vec types.Out) :
    comb_call.type_of_is_in_range rs ⦃ _ => True ⦄ := by
  unfold comb_call.type_of_is_in_range
  by_cases h : alloc.vec.Vec.len rs < 2#usize
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hl : 2 ≤ rs.val.length := by
      have : ¬ (alloc.vec.Vec.len rs).val < 2 := fun h' => h (by scalar_tac)
      simp [alloc.vec.Vec.len] at this; omega
    rw [index_ok _ 0#usize (by simp; omega), Std.bind_ok]
    step
    split
    · exact type_of_is_in_range_loop_spec _ _
    · simp

@[step] theorem type_of_constructor_spec (f : types.ExtFun) (xs : alloc.vec.Vec types.Expr) :
    comb_call.type_of_constructor f xs ⦃ _ => True ⦄ := by
  unfold comb_call.type_of_constructor
  by_cases h : alloc.vec.Vec.len xs != 1#usize
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hl : xs.val.length = 1 := by simp [alloc.vec.Vec.len] at h; exact h
    rw [index_ok _ 0#usize (by simp [hl]), Std.bind_ok]
    tot2

@[step] theorem call_ty_spec (f : types.ExtFun) (rs : alloc.vec.Vec types.Out)
    (xs : alloc.vec.Vec types.Expr) : comb_call.call_ty f rs xs ⦃ _ => True ⦄ := by
  unfold comb_call.call_ty; cases f <;> tot2

@[step] theorem call_slim_spec (f : types.ExtFun) (rs : alloc.vec.Vec types.Out)
    (es : alloc.vec.Vec types.Expr) (ty : types.CedarType) (h : outsSz rs.val ≤ Usize.max) :
    comb_call.call_slim f rs es ty ⦃ s => slimSz s ≤ outsSz rs.val ⦄ := by
  unfold comb_call.call_slim
  bnd2

/-- `type_of_call`: no capabilities; the reads are those of the arguments. -/
@[step] theorem type_of_call_spec (f : types.ExtFun) (rs : alloc.vec.Vec types.Out)
    (xs : alloc.vec.Vec types.Expr) (h : outsSz rs.val ≤ Usize.max) :
    comb_call.type_of_call f rs xs ⦃ o => outSz o ≤ outsSz rs.val ⦄ := by
  unfold comb_call.type_of_call
  bnd2

/-! ## The bounds in `OutLe` form

For the walk (`walk.rs`): if the results of the children have lists of length at most `n1`, `n2`,
`n3`, the result of the node has lists of length at most `n1 + n2 + n3 + 1`, given that this sum
fits in a `Vec`. With `nk = xsz` of the children this is `xsz` of the node. -/

theorem type_of_if_outLe {s1 : alloc.rc.Rc types.Slim} {e1 : types.Expr}
    {c1 : alloc.vec.Vec types.Cap} {r2 r3 : types.Out} {n1 n2 n3 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) (h2 : OutLe n2 r2) (h3 : OutLe n3 r3)
    (h : n1 + n2 + n3 + 1 ≤ Usize.max) :
    comb.type_of_if s1 e1 c1 r2 r3 ⦃ o => OutLe (n1 + n2 + n3 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1 h2 h3
  refine WP.spec_mono (type_of_if_spec s1 e1 c1 r2 r3 (by omega)) ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_and_outLe {s1 : alloc.rc.Rc types.Slim} {e1 : types.Expr}
    {c1 : alloc.vec.Vec types.Cap} {r2 : types.Out} {n1 n2 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) (h2 : OutLe n2 r2)
    (h : n1 + n2 + 1 ≤ Usize.max) :
    comb.type_of_and s1 e1 c1 r2 ⦃ o => OutLe (n1 + n2 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1 h2
  refine WP.spec_mono (type_of_and_spec s1 e1 c1 r2 (by omega)) ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_or_outLe {s1 : alloc.rc.Rc types.Slim} {e1 : types.Expr}
    {c1 : alloc.vec.Vec types.Cap} {r2 : types.Out} {n1 n2 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) (h2 : OutLe n2 r2)
    (h : n1 + n2 + 1 ≤ Usize.max) :
    comb_attr.type_of_or s1 e1 c1 r2 ⦃ o => OutLe (n1 + n2 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1 h2
  refine WP.spec_mono (type_of_or_spec s1 e1 c1 r2 (by omega)) ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_binary_app_outLe (op : types.BinaryOp) {s1 s2 : alloc.rc.Rc types.Slim}
    {e1 e2 : types.Expr} {c1 c2 : alloc.vec.Vec types.Cap} (e1' e2' x1 x2 : types.Expr)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) {n1 n2 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) (h2 : OutLe n2 (types.Out.Typed s2 e2 c2))
    (h : n1 + n2 + 1 ≤ Usize.max) :
    comb.type_of_binary_app op s1 e1' s2 e2' x1 x2 c env ⦃ o => OutLe (n1 + n2 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1 h2
  refine WP.spec_mono (type_of_binary_app_spec op s1 e1' s2 e2' x1 x2 c env (by omega)) ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_unary_app_outLe (op : types.UnaryOp) {s1 : alloc.rc.Rc types.Slim}
    {e1 : types.Expr} {c1 : alloc.vec.Vec types.Cap} (e1' : types.Expr) {n1 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) :
    comb.type_of_unary_app op s1 e1' ⦃ o => OutLe (n1 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1
  refine WP.spec_mono (type_of_unary_app_spec op s1 e1') ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_get_attr_outLe {s1 : alloc.rc.Rc types.Slim} {e1 : types.Expr}
    {c1 : alloc.vec.Vec types.Cap} (e1' x : types.Expr) (a : alloc.vec.Vec Std.U8)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) {n1 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) (h : n1 + 1 ≤ Usize.max) :
    comb.type_of_get_attr s1 e1' x a c env ⦃ o => OutLe (n1 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1
  refine WP.spec_mono (type_of_get_attr_spec s1 e1' x a c env (by omega)) ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_has_attr_outLe {s1 : alloc.rc.Rc types.Slim} {e1 : types.Expr}
    {c1 : alloc.vec.Vec types.Cap} (e1' x : types.Expr) (a : alloc.vec.Vec Std.U8)
    (c : alloc.vec.Vec types.Cap) (env : types.Env) {n1 : Nat}
    (h1 : OutLe n1 (types.Out.Typed s1 e1 c1)) :
    comb_attr.type_of_has_attr s1 e1' x a c env ⦃ o => OutLe (n1 + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1
  refine WP.spec_mono (type_of_has_attr_spec s1 e1' x a c env) ?_
  intro o ho; simp only [OutLe]; omega

/-- `x has a.rest`: the bound is `n1 + rest.len + 1`, the `xsz` of `ExtHasAttr` when `n1` is the
`xsz` of the operand. The input capabilities `c` must leave room for one per attribute. -/
theorem type_of_ext_has_attr_node_outLe {s1 : alloc.rc.Rc types.Slim} {e1 : types.Expr}
    {c1 : alloc.vec.Vec types.Cap} (e1' x : types.Expr) (a : alloc.vec.Vec Std.U8)
    (rest : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (c : alloc.vec.Vec types.Cap) (env : types.Env)
    {n1 : Nat} (h1 : OutLe n1 (types.Out.Typed s1 e1 c1))
    (h : c.val.length + (rest.val.length + 1) ≤ Usize.max) :
    comb_attr.type_of_ext_has_attr_node s1 e1' x a rest c env ⦃ o =>
      OutLe (n1 + rest.val.length + 1) o ⦄ := by
  simp only [OutLe, outSz_typed] at h1
  refine WP.spec_mono (type_of_ext_has_attr_node_spec s1 e1' x a rest c env h) ?_
  intro o ho; simp only [OutLe]; omega

theorem type_of_set_outLe {rs : alloc.vec.Vec types.Out} {n : Nat} (hr : outsSz rs.val ≤ n)
    (h : n ≤ Usize.max) : comb_attr.type_of_set rs ⦃ o => OutLe n o ⦄ :=
  WP.spec_mono (type_of_set_spec rs (by omega)) (fun o ho => by simp only [OutLe]; omega)

theorem type_of_record_outLe {ars : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Out)} {n : Nat}
    (hr : outsSz (ars.val.map Prod.snd) ≤ n) (h : n ≤ Usize.max) :
    comb_attr.type_of_record ars ⦃ o => OutLe n o ⦄ :=
  WP.spec_mono (type_of_record_spec ars (by omega)) (fun o ho => by simp only [OutLe]; omega)

theorem type_of_call_outLe (f : types.ExtFun) {rs : alloc.vec.Vec types.Out}
    (xs : alloc.vec.Vec types.Expr) {n : Nat} (hr : outsSz rs.val ≤ n) (h : n ≤ Usize.max) :
    comb_call.type_of_call f rs xs ⦃ o => OutLe n o ⦄ :=
  WP.spec_mono (type_of_call_spec f rs xs (by omega)) (fun o ho => by simp only [OutLe]; omega)

end CedarcProofs
