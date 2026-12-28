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
import CedarcProofs.Total.CombCall

/-!
# Totality and size of the helpers of the typing walk

The helpers of `walk.rs` return `ok`, and their results keep the size bounds of
`Total/Comb.lean`: each `*_outs` function returns a list of typed results each of which satisfies
`OutLe N` (`AllOutLe N`) when its arguments satisfy the bound `N`, and `down`, `elem_ins`,
`ff_ins` and `tt_ins` return input states whose capabilities have length at most `I`
(`AllInCap I`) when the input states do. A loop is proved by induction on the number of
iterations left.
-/

open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

def AllOutLe (n : Nat) (l : List types.Out) : Prop := ∀ o ∈ l, OutLe n o

def InCap (I : Nat) : types.In → Prop
  | .Dead => True
  | .Live _ c => c.val.length ≤ I

def AllInCap (I : Nat) (l : List types.In) : Prop := ∀ s ∈ l, InCap I s

theorem AllOutLe.mono {n m : Nat} {l : List types.Out} (h : AllOutLe n l) (hnm : n ≤ m) :
    AllOutLe m l := fun o ho => OutLe_mono (h o ho) hnm

theorem AllOutLe.push {n : Nat} {l : List types.Out} {o : types.Out} (h : AllOutLe n l)
    (ho : OutLe n o) : AllOutLe n (l ++ [o]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · simp at hx; subst hx; exact ho

theorem AllInCap.push {I : Nat} {l : List types.In} {s : types.In} (h : AllInCap I l)
    (hs : InCap I s) : AllInCap I (l ++ [s]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · simp at hx; subst hx; exact hs

theorem AllInCap.mono {I J : Nat} {l : List types.In} (h : AllInCap I l) (hIJ : I ≤ J) :
    AllInCap J l := by
  intro s hs; have := h s hs; cases s <;> simp only [InCap] at this ⊢; omega

/-- `take_out` moves `rs[i]` out and leaves `Dead`: the bound on all the entries is kept. -/
theorem take_out_le (rs : alloc.vec.Vec types.Out) (i : Usize) {n : Nat}
    (h : i.val < rs.val.length) (hr : AllOutLe n rs.val) :
    walk.take_out rs i ⦃ p => p.2.val.length = rs.val.length ∧ OutLe n p.1 ∧ AllOutLe n p.2.val ⦄ := by
  unfold walk.take_out
  obtain ⟨⟨x, back⟩, hm, -⟩ := spec_ok_exists
    (show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice types.Out) rs i ⦃ _ => True ⦄ by
      rw [alloc.vec.Vec.index_mut_slice_index]; unfold alloc.vec.Vec.index_mut_usize
      rw [← alloc.vec.Vec.index_slice_index, index_ok _ _ h]; simp [WP.spec_ok])
  obtain ⟨hi, rfl, hb⟩ := index_mut_eq_ok hm
  rw [hm, Std.bind_ok]
  simp only [core.mem.swap]
  show WP.spec (ok (rs.val[i.val], back types.Out.Dead)) _
  rw [WP.spec_ok]
  refine ⟨by rw [hb]; simp, hr _ (List.getElem_mem _), ?_⟩
  intro o ho
  rw [hb] at ho
  rcases List.mem_or_eq_of_mem_set ho with ho | rfl
  · exact hr o ho
  · simp [OutLe]


/-! ## Small functions -/

theorem rc_deref_bind {T β : Type} (A : Type) (x : alloc.rc.Rc T) (f : alloc.rc.Rc T → Result β) :
    (do let v ← alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref A x; f v) = f x := by
  simp [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref]

@[step] theorem kid_ref_spec (k : U8) (y : types.Expr) : walk.kid_ref k y ⦃ _ => True ⦄ := by
  unfold walk.kid_ref
  cases y <;> (repeat' split) <;> simp

@[step] theorem kid_spec (k : U8) (y : types.Expr) : walk.kid k y ⦃ _ => True ⦄ := by
  unfold walk.kid; step*

@[step] theorem elem_at_spec (j : Usize) (xs : alloc.vec.Vec types.Expr) :
    walk.elem_at j xs ⦃ _ => True ⦄ := by
  unfold walk.elem_at
  dsimp only
  split
  · rename_i hj
    rw [usize_lt_len] at hj
    rw [index_ok _ _ hj, Std.bind_ok]; step*
  · simp

@[step] theorem elem_e_spec (j : Usize) (y : types.Expr) : walk.elem_e j y ⦃ _ => True ⦄ := by
  unfold walk.elem_e; cases y <;> simp <;> step*

@[step] theorem elems_e_spec (y : types.Expr) : walk.elems_e y ⦃ _ => True ⦄ := by
  unfold walk.elems_e; cases y <;> simp <;> step*

@[step] theorem field_e_spec (j : Usize) (y : types.Expr) : walk.field_e j y ⦃ _ => True ⦄ := by
  unfold walk.field_e
  cases y <;> try (simp; done)
  dsimp only
  split
  · rename_i axs hj
    rw [usize_lt_len] at hj
    rw [index_ok _ _ hj]
    rcases hpe : axs.val[j.val] with ⟨v, e⟩
    simp only [Std.bind_ok]
    step*
  · simp

@[step] theorem slim_ann_spec (r : types.Out) : walk.slim_ann r ⦃ _ => True ⦄ := by
  unfold walk.slim_ann; cases r <;> simp

theorem res_of_le {n : Nat} {r : types.Out} (h : OutLe n r) : walk.res_of r ⦃ o => OutLe n o ⦄ := by
  unfold walk.res_of; cases r <;> simp_all [OutLe]

theorem var_out_le (v : types.RequestVar) (env : types.Env) : walk.var_out v env ⦃ o => OutLe 0 o ⦄ := by
  unfold walk.var_out
  cases v <;> step* <;> simp_all [OutLe]

theorem lit_out_le (p : types.Prim) (env : types.Env) : comb.type_of_lit p env ⦃ o => OutLe 0 o ⦄ :=
  WP.spec_mono (type_of_lit_spec p env) (fun o ho => by simp [OutLe, ho])

/-! ## One environment of each `*_outs` loop -/

theorem and_out_le (st : types.In) {r1 r2 : types.Out} {n1 n2 : Nat}
    (h1 : OutLe n1 r1) (h2 : OutLe n2 r2) (h : n1 + n2 + 1 ≤ Usize.max) :
    walk.and_out st r1 r2 ⦃ o => OutLe (n1 + n2 + 1) o ⦄ := by
  unfold walk.and_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 => exact type_of_and_outLe h1 h2 h
    | _ => simp [OutLe]

theorem or_out_le (st : types.In) {r1 r2 : types.Out} {n1 n2 : Nat}
    (h1 : OutLe n1 r1) (h2 : OutLe n2 r2) (h : n1 + n2 + 1 ≤ Usize.max) :
    walk.or_out st r1 r2 ⦃ o => OutLe (n1 + n2 + 1) o ⦄ := by
  unfold walk.or_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 => exact type_of_or_outLe h1 h2 h
    | _ => simp [OutLe]

theorem ite_out_le (st : types.In) {r1 r2 r3 : types.Out} {n1 n2 n3 : Nat}
    (h1 : OutLe n1 r1) (h2 : OutLe n2 r2) (h3 : OutLe n3 r3) (h : n1 + n2 + n3 + 1 ≤ Usize.max) :
    walk.ite_out st r1 r2 r3 ⦃ o => OutLe (n1 + n2 + n3 + 1) o ⦄ := by
  unfold walk.ite_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 => simp only [rc_deref_bind]; exact type_of_if_outLe h1 h2 h3 h
    | _ => simp [OutLe]

theorem unary_out_le (op : types.UnaryOp) (st : types.In) {r1 : types.Out} {n1 : Nat}
    (h1 : OutLe n1 r1) : walk.unary_out op st r1 ⦃ o => OutLe (n1 + 1) o ⦄ := by
  unfold walk.unary_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 => simp only [rc_deref_bind]; exact type_of_unary_app_outLe op _ h1
    | _ => simp [OutLe]

theorem binary_out_le (op : types.BinaryOp) (env : types.Env) (st : types.In)
    {r1 r2 : types.Out} {n1 n2 : Nat} (h1 : OutLe n1 r1) (h2 : OutLe n2 r2)
    (h : n1 + n2 + 1 ≤ Usize.max) :
    walk.binary_out op env st r1 r2 ⦃ o => OutLe (n1 + n2 + 1) o ⦄ := by
  unfold walk.binary_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 =>
      cases r2 with
      | Typed s2 e2 c2 =>
        obtain ⟨k0, hk0, -⟩ := spec_ok_exists (kid_ref_spec 0#u8 y)
        obtain ⟨k1, hk1, -⟩ := spec_ok_exists (kid_ref_spec 1#u8 y)
        simp only [rc_deref_bind, hk0, hk1, Std.bind_ok]
        exact type_of_binary_app_outLe op _ _ _ _ c env h1 h2 h
      | _ => simp [OutLe]
    | _ => simp [OutLe]

theorem get_attr_out_le (a : alloc.vec.Vec U8) (env : types.Env) (st : types.In)
    {r1 : types.Out} {n1 : Nat} (h1 : OutLe n1 r1) (h : n1 + 1 ≤ Usize.max) :
    walk.get_attr_out a env st r1 ⦃ o => OutLe (n1 + 1) o ⦄ := by
  unfold walk.get_attr_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 =>
      obtain ⟨k0, hk0, -⟩ := spec_ok_exists (kid_ref_spec 0#u8 y)
      simp only [rc_deref_bind, hk0, Std.bind_ok]
      exact type_of_get_attr_outLe _ _ a c env h1 h
    | _ => simp [OutLe]

theorem has_attr_out_le (a : alloc.vec.Vec U8) (env : types.Env) (st : types.In)
    {r1 : types.Out} {n1 : Nat} (h1 : OutLe n1 r1) :
    walk.has_attr_out a env st r1 ⦃ o => OutLe (n1 + 1) o ⦄ := by
  unfold walk.has_attr_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r1 with
    | Typed s e c1 =>
      obtain ⟨k0, hk0, -⟩ := spec_ok_exists (kid_ref_spec 0#u8 y)
      simp only [rc_deref_bind, hk0, Std.bind_ok]
      exact type_of_has_attr_outLe _ _ a c env h1
    | _ => simp [OutLe]

theorem ext_has_attr_out_le (a : alloc.vec.Vec U8) (rest : alloc.vec.Vec (alloc.vec.Vec U8))
    (env : types.Env) (st : types.In) {I : Nat} (hs : InCap I st) {r1 : types.Out} {n1 : Nat}
    (h1 : OutLe n1 r1) (h : I + (rest.val.length + 1) ≤ Usize.max) :
    walk.ext_has_attr_out a rest env st r1 ⦃ o => OutLe (n1 + rest.val.length + 1) o ⦄ := by
  unfold walk.ext_has_attr_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    simp only [InCap] at hs
    cases r1 with
    | Typed s e c1 =>
      obtain ⟨k0, hk0, -⟩ := spec_ok_exists (kid_ref_spec 0#u8 y)
      simp only [rc_deref_bind, hk0, Std.bind_ok]
      exact type_of_ext_has_attr_node_outLe _ _ a rest c env h1 (by omega)
    | _ => simp [OutLe]

theorem ff_in_le (k : U8) (st : types.In) {I : Nat} (hs : InCap I st) {r1 : types.Out} {n1 : Nat}
    (h1 : OutLe n1 r1) (h : I + n1 ≤ Usize.max) :
    walk.ff_in k st r1 ⦃ o => InCap (I + n1) o ⦄ := by
  unfold walk.ff_in
  cases st with
  | Dead => simp [InCap]
  | Live y c =>
    simp only [InCap] at hs
    cases r1 with
    | Typed s e c1 =>
      simp only [OutLe, outSz_typed] at h1
      step*
      all_goals first
        | (simp only [InCap]; done)
        | (subst_vars; (try simp only [InCap]); omega)
    | _ => simp [InCap]

theorem tt_in_le (k : U8) (st : types.In) {I : Nat} (hs : InCap I st) (r1 : types.Out) :
    walk.tt_in k st r1 ⦃ o => InCap I o ⦄ := by
  unfold walk.tt_in
  cases st with
  | Dead => simp [InCap]
  | Live y c =>
    simp only [InCap] at hs
    cases r1 with
    | Typed s e c1 =>
      step*
      all_goals first
        | (simp only [InCap]; done)
        | (subst_vars; simp only [InCap]; omega)
    | _ => simp [InCap]

theorem elem_in_le (rec : Bool) (j : Usize) (st : types.In) {I : Nat} (hs : InCap I st) :
    walk.elem_in rec j st ⦃ o => InCap I o ⦄ := by
  unfold walk.elem_in
  cases st with
  | Dead => simp [InCap]
  | Live y c =>
    simp only [InCap] at hs
    cases rec <;> step* <;> simp_all [InCap]

theorem call_out_le (f : types.ExtFun) (st : types.In) (r : Option (alloc.vec.Vec types.Out))
    {n : Nat} (hr : ∀ rs, r = some rs → outsSz rs.val ≤ n) (h : n ≤ Usize.max) :
    walk.call_out f st r ⦃ o => OutLe n o ⦄ := by
  unfold walk.call_out
  cases st with
  | Dead => simp [OutLe]
  | Live y c =>
    cases r with
    | none => simp [OutLe]
    | some rs =>
      obtain ⟨v, hv, -⟩ := spec_ok_exists (elems_e_spec y)
      simp only [hv, Std.bind_ok]
      exact type_of_call_outLe f _ (hr rs rfl) h

theorem set_out_le (r : Option (alloc.vec.Vec types.Out)) {n : Nat}
    (hr : ∀ rs, r = some rs → outsSz rs.val ≤ n) (h : n ≤ Usize.max) :
    walk.set_out r ⦃ o => OutLe n o ⦄ := by
  unfold walk.set_out
  cases r with
  | none => simp [OutLe]
  | some rs => exact type_of_set_outLe (hr rs rfl) h

theorem record_out_le (r : Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out))) {n : Nat}
    (hr : ∀ ars, r = some ars → outsSz (ars.val.map Prod.snd) ≤ n) (h : n ≤ Usize.max) :
    walk.record_out r ⦃ o => OutLe n o ⦄ := by
  unfold walk.record_out
  cases r with
  | none => simp [OutLe]
  | some ars => exact type_of_record_outLe (hr ars rfl) h

/-! ## Loops over the environments that consume `Out` vectors -/

theorem and_outs_loop_le (sts : alloc.vec.Vec types.In) {n1 n2 : Nat} (h : n1 + n2 + 1 ≤ Usize.max) :
    ∀ (n : Nat) (rs1 rs2 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → rs2.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe n2 rs2.val → AllOutLe (n1 + n2 + 1) out.val →
      walk.and_outs_loop sts rs1 rs2 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 rs2 out i hn hi h1 h2 ho a1 a2 ao
    rw [walk.and_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 rs2 out i hn hi h1 h2 ho a1 a2 ao
    rw [walk.and_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    obtain ⟨⟨r2, rs2'⟩, hp2, l2, b2, c2⟩ := spec_ok_exists (take_out_le rs2 i (by omega) a2)
    dsimp only at l1 b1 c1 l2 b2 c2
    rw [index_ok sts i hlt']
    simp only [hp1, hp2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (and_out_le (sts.val[i.val]'hlt') b1 b2 h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' rs2' o1 i1 (by omega) (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 c2 (by rw [eo1]; exact ao.push hO)

theorem and_outs_le (sts : alloc.vec.Vec types.In) {n1 n2 : Nat} (h : n1 + n2 + 1 ≤ Usize.max) (rs1 rs2 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) (h2 : rs2.val.length = sts.val.length) (a2 : AllOutLe n2 rs2.val) :
    walk.and_outs sts rs1 rs2 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + 1) r.val ⦄ := by
  unfold walk.and_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact and_outs_loop_le sts h sts.val.length rs1 rs2 out0 0#usize (by simp) (by simp) h1 h2 (by simp [h0]) a1 a2 (by simp [h0, AllOutLe])

theorem or_outs_loop_le (sts : alloc.vec.Vec types.In) {n1 n2 : Nat} (h : n1 + n2 + 1 ≤ Usize.max) :
    ∀ (n : Nat) (rs1 rs2 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → rs2.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe n2 rs2.val → AllOutLe (n1 + n2 + 1) out.val →
      walk.or_outs_loop sts rs1 rs2 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 rs2 out i hn hi h1 h2 ho a1 a2 ao
    rw [walk.or_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 rs2 out i hn hi h1 h2 ho a1 a2 ao
    rw [walk.or_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    obtain ⟨⟨r2, rs2'⟩, hp2, l2, b2, c2⟩ := spec_ok_exists (take_out_le rs2 i (by omega) a2)
    dsimp only at l1 b1 c1 l2 b2 c2
    rw [index_ok sts i hlt']
    simp only [hp1, hp2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (or_out_le (sts.val[i.val]'hlt') b1 b2 h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' rs2' o1 i1 (by omega) (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 c2 (by rw [eo1]; exact ao.push hO)

theorem or_outs_le (sts : alloc.vec.Vec types.In) {n1 n2 : Nat} (h : n1 + n2 + 1 ≤ Usize.max) (rs1 rs2 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) (h2 : rs2.val.length = sts.val.length) (a2 : AllOutLe n2 rs2.val) :
    walk.or_outs sts rs1 rs2 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + 1) r.val ⦄ := by
  unfold walk.or_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact or_outs_loop_le sts h sts.val.length rs1 rs2 out0 0#usize (by simp) (by simp) h1 h2 (by simp [h0]) a1 a2 (by simp [h0, AllOutLe])

theorem ite_outs_loop_le (sts : alloc.vec.Vec types.In) {n1 n2 n3 : Nat} (h : n1 + n2 + n3 + 1 ≤ Usize.max) :
    ∀ (n : Nat) (rs1 rs2 rs3 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → rs2.val.length = sts.val.length → rs3.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe n2 rs2.val → AllOutLe n3 rs3.val → AllOutLe (n1 + n2 + n3 + 1) out.val →
      walk.ite_outs_loop sts rs1 rs2 rs3 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + n3 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 rs2 rs3 out i hn hi h1 h2 h3 ho a1 a2 a3 ao
    rw [walk.ite_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 rs2 rs3 out i hn hi h1 h2 h3 ho a1 a2 a3 ao
    rw [walk.ite_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    obtain ⟨⟨r2, rs2'⟩, hp2, l2, b2, c2⟩ := spec_ok_exists (take_out_le rs2 i (by omega) a2)
    obtain ⟨⟨r3, rs3'⟩, hp3, l3, b3, c3⟩ := spec_ok_exists (take_out_le rs3 i (by omega) a3)
    dsimp only at l1 b1 c1 l2 b2 c2 l3 b3 c3
    rw [index_ok sts i hlt']
    simp only [hp1, hp2, hp3, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (ite_out_le (sts.val[i.val]'hlt') b1 b2 b3 h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' rs2' rs3' o1 i1 (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 c2 c3 (by rw [eo1]; exact ao.push hO)

theorem ite_outs_le (sts : alloc.vec.Vec types.In) {n1 n2 n3 : Nat} (h : n1 + n2 + n3 + 1 ≤ Usize.max) (rs1 rs2 rs3 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) (h2 : rs2.val.length = sts.val.length) (a2 : AllOutLe n2 rs2.val) (h3 : rs3.val.length = sts.val.length) (a3 : AllOutLe n3 rs3.val) :
    walk.ite_outs sts rs1 rs2 rs3 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + n3 + 1) r.val ⦄ := by
  unfold walk.ite_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact ite_outs_loop_le sts h sts.val.length rs1 rs2 rs3 out0 0#usize (by simp) (by simp) h1 h2 h3 (by simp [h0]) a1 a2 a3 (by simp [h0, AllOutLe])

theorem unary_outs_loop_le (op : types.UnaryOp) (sts : alloc.vec.Vec types.In) {n1 : Nat} :
    ∀ (n : Nat) (rs1 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe (n1 + 1) out.val →
      walk.unary_outs_loop op sts rs1 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.unary_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.unary_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    dsimp only at l1 b1 c1
    rw [index_ok sts i hlt']
    simp only [hp1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (unary_out_le op (sts.val[i.val]'hlt') b1)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' o1 i1 (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 (by rw [eo1]; exact ao.push hO)

theorem unary_outs_le (op : types.UnaryOp) (sts : alloc.vec.Vec types.In) {n1 : Nat} (rs1 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) :
    walk.unary_outs op sts rs1 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + 1) r.val ⦄ := by
  unfold walk.unary_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact unary_outs_loop_le op sts sts.val.length rs1 out0 0#usize (by simp) (by simp) h1 (by simp [h0]) a1 (by simp [h0, AllOutLe])

theorem binary_outs_loop_le (op : types.BinaryOp) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {n1 n2 : Nat} (h : n1 + n2 + 1 ≤ Usize.max) (he : envs.val.length = sts.val.length) :
    ∀ (n : Nat) (rs1 rs2 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → rs2.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe n2 rs2.val → AllOutLe (n1 + n2 + 1) out.val →
      walk.binary_outs_loop op envs sts rs1 rs2 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 rs2 out i hn hi h1 h2 ho a1 a2 ao
    rw [walk.binary_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 rs2 out i hn hi h1 h2 ho a1 a2 ao
    rw [walk.binary_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    obtain ⟨⟨r2, rs2'⟩, hp2, l2, b2, c2⟩ := spec_ok_exists (take_out_le rs2 i (by omega) a2)
    dsimp only at l1 b1 c1 l2 b2 c2
    rw [index_ok envs i (by omega)]
    rw [index_ok sts i hlt']
    simp only [hp1, hp2, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (binary_out_le op (envs.val[i.val]'(by omega)) (sts.val[i.val]'hlt') b1 b2 h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' rs2' o1 i1 (by omega) (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 c2 (by rw [eo1]; exact ao.push hO)

theorem binary_outs_le (op : types.BinaryOp) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {n1 n2 : Nat} (h : n1 + n2 + 1 ≤ Usize.max) (he : envs.val.length = sts.val.length) (rs1 rs2 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) (h2 : rs2.val.length = sts.val.length) (a2 : AllOutLe n2 rs2.val) :
    walk.binary_outs op envs sts rs1 rs2 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + n2 + 1) r.val ⦄ := by
  unfold walk.binary_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact binary_outs_loop_le op envs sts h he sts.val.length rs1 rs2 out0 0#usize (by simp) (by simp) h1 h2 (by simp [h0]) a1 a2 (by simp [h0, AllOutLe])

theorem get_attr_outs_loop_le (a : alloc.vec.Vec U8) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {n1 : Nat} (h : n1 + 1 ≤ Usize.max) (he : envs.val.length = sts.val.length) :
    ∀ (n : Nat) (rs1 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe (n1 + 1) out.val →
      walk.get_attr_outs_loop a envs sts rs1 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.get_attr_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.get_attr_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    dsimp only at l1 b1 c1
    rw [index_ok envs i (by omega)]
    rw [index_ok sts i hlt']
    simp only [hp1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (get_attr_out_le a (envs.val[i.val]'(by omega)) (sts.val[i.val]'hlt') b1 h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' o1 i1 (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 (by rw [eo1]; exact ao.push hO)

theorem get_attr_outs_le (a : alloc.vec.Vec U8) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {n1 : Nat} (h : n1 + 1 ≤ Usize.max) (he : envs.val.length = sts.val.length) (rs1 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) :
    walk.get_attr_outs a envs sts rs1 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + 1) r.val ⦄ := by
  unfold walk.get_attr_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact get_attr_outs_loop_le a envs sts h he sts.val.length rs1 out0 0#usize (by simp) (by simp) h1 (by simp [h0]) a1 (by simp [h0, AllOutLe])

theorem has_attr_outs_loop_le (a : alloc.vec.Vec U8) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {n1 : Nat} (he : envs.val.length = sts.val.length) :
    ∀ (n : Nat) (rs1 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe (n1 + 1) out.val →
      walk.has_attr_outs_loop a envs sts rs1 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.has_attr_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.has_attr_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    dsimp only at l1 b1 c1
    rw [index_ok envs i (by omega)]
    rw [index_ok sts i hlt']
    simp only [hp1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (has_attr_out_le a (envs.val[i.val]'(by omega)) (sts.val[i.val]'hlt') b1)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' o1 i1 (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 (by rw [eo1]; exact ao.push hO)

theorem has_attr_outs_le (a : alloc.vec.Vec U8) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {n1 : Nat} (he : envs.val.length = sts.val.length) (rs1 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) :
    walk.has_attr_outs a envs sts rs1 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + 1) r.val ⦄ := by
  unfold walk.has_attr_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact has_attr_outs_loop_le a envs sts he sts.val.length rs1 out0 0#usize (by simp) (by simp) h1 (by simp [h0]) a1 (by simp [h0, AllOutLe])

theorem ext_has_attr_outs_loop_le (a : alloc.vec.Vec U8) (rest : alloc.vec.Vec (alloc.vec.Vec U8)) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {I n1 : Nat} (hs : AllInCap I sts.val) (h : I + (rest.val.length + 1) ≤ Usize.max) (he : envs.val.length = sts.val.length) :
    ∀ (n : Nat) (rs1 out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length → out.val.length = i.val → AllOutLe n1 rs1.val → AllOutLe (n1 + rest.val.length + 1) out.val →
      walk.ext_has_attr_outs_loop a rest envs sts rs1 out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe (n1 + rest.val.length + 1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.ext_has_attr_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro rs1 out i hn hi h1 ho a1 ao
    rw [walk.ext_has_attr_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨⟨r1, rs1'⟩, hp1, l1, b1, c1⟩ := spec_ok_exists (take_out_le rs1 i (by omega) a1)
    dsimp only at l1 b1 c1
    rw [index_ok envs i (by omega)]
    rw [index_ok sts i hlt']
    simp only [hp1, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (ext_has_attr_out_le a rest (envs.val[i.val]'(by omega)) (sts.val[i.val]'hlt') (hs _ (List.getElem_mem _)) b1 h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih rs1' o1 i1 (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) c1 (by rw [eo1]; exact ao.push hO)

theorem ext_has_attr_outs_le (a : alloc.vec.Vec U8) (rest : alloc.vec.Vec (alloc.vec.Vec U8)) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In) {I n1 : Nat} (hs : AllInCap I sts.val) (h : I + (rest.val.length + 1) ≤ Usize.max) (he : envs.val.length = sts.val.length) (rs1 : alloc.vec.Vec types.Out)
    (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) :
    walk.ext_has_attr_outs a rest envs sts rs1 ⦃ r =>
      r.val.length = sts.val.length ∧ AllOutLe (n1 + rest.val.length + 1) r.val ⦄ := by
  unfold walk.ext_has_attr_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact ext_has_attr_outs_loop_le a rest envs sts hs h he sts.val.length rs1 out0 0#usize (by simp) (by simp) h1 (by simp [h0]) a1 (by simp [h0, AllOutLe])

/-! ## Loops that push one entry per environment, from the inputs -/

theorem lit_outs_loop_le (p : types.Prim) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In)
    (he : envs.val.length = sts.val.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → out.val.length = i.val →
      AllOutLe 0 out.val →
      walk.lit_outs_loop p envs sts out i ⦃ r => r.val.length = sts.val.length ∧ AllOutLe 0 r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [walk.lit_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [walk.lit_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    rw [index_ok sts i hlt']
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hst : sts.val[i.val]'hlt' with _ | ⟨y, c⟩
    · simp only [Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out types.Out.Dead (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (by simp [OutLe]))
    · simp only [Std.bind_ok]
      rw [index_ok envs i (by omega)]
      obtain ⟨o, hoo, hO⟩ := spec_ok_exists (lit_out_le p (envs.val[i.val]'(by omega)))
      simp only [hoo, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push hO)

theorem lit_outs_le (p : types.Prim) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In)
    (he : envs.val.length = sts.val.length) :
    walk.lit_outs p envs sts ⦃ r => r.val.length = sts.val.length ∧ AllOutLe 0 r.val ⦄ := by
  unfold walk.lit_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact lit_outs_loop_le p envs sts he sts.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0]) (by simp [h0, AllOutLe])

theorem var_outs_loop_le (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In)
    (he : envs.val.length = sts.val.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → out.val.length = i.val →
      AllOutLe 0 out.val →
      walk.var_outs_loop v envs sts out i ⦃ r => r.val.length = sts.val.length ∧ AllOutLe 0 r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [walk.var_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [walk.var_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    rw [index_ok sts i hlt']
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hst : sts.val[i.val]'hlt' with _ | ⟨y, c⟩
    · simp only [Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out types.Out.Dead (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (by simp [OutLe]))
    · simp only [Std.bind_ok]
      rw [index_ok envs i (by omega)]
      obtain ⟨o, hoo, hO⟩ := spec_ok_exists (var_out_le v (envs.val[i.val]'(by omega)))
      simp only [hoo, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push hO)

theorem var_outs_le (v : types.RequestVar) (envs : alloc.vec.Vec types.Env) (sts : alloc.vec.Vec types.In)
    (he : envs.val.length = sts.val.length) :
    walk.var_outs v envs sts ⦃ r => r.val.length = sts.val.length ∧ AllOutLe 0 r.val ⦄ := by
  unfold walk.var_outs
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact var_outs_loop_le v envs sts he sts.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0]) (by simp [h0, AllOutLe])

theorem down_loop_le (k : U8) (sts : alloc.vec.Vec types.In) {I : Nat} (hs : AllInCap I sts.val) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.In) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → out.val.length = i.val →
      AllInCap (I) out.val →
      walk.down_loop k sts out i ⦃ r => r.val.length = sts.val.length ∧ AllInCap (I) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [walk.down_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [walk.down_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [index_ok sts i hlt']
    rcases hst : sts.val[i.val]'hlt' with _ | ⟨y, c⟩
    · simp only [Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out types.In.Dead (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (by simp [InCap]))
    · have hc : InCap I (types.In.Live y c) := hs (types.In.Live y c) (by rw [← hst]; exact List.getElem_mem _)
      simp only [InCap] at hc
      simp only [Std.bind_ok]
      obtain ⟨e, he, -⟩ := spec_ok_exists (kid_spec k y)
      obtain ⟨v, hv, hveq⟩ := spec_ok_exists (clone_caps_spec c)
      subst hveq
      simp only [he, hv, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (types.In.Live e v) (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (by simp [InCap, hc]))

theorem down_le (k : U8) (sts : alloc.vec.Vec types.In) {I : Nat} (hs : AllInCap I sts.val) :
    walk.down k sts ⦃ r => r.val.length = sts.val.length ∧ AllInCap I r.val ⦄ := by
  unfold walk.down
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.In _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact down_loop_le k sts hs sts.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0]) (by simp [h0, AllInCap])

theorem elem_ins_loop_le (rec : Bool) (j : Usize) (sts : alloc.vec.Vec types.In) {I : Nat} (hs : AllInCap I sts.val) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.In) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → out.val.length = i.val →
      AllInCap (I) out.val →
      walk.elem_ins_loop rec j sts out i ⦃ r => r.val.length = sts.val.length ∧ AllInCap (I) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [walk.elem_ins_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [walk.elem_ins_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [index_ok sts i hlt']
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (elem_in_le rec j (sts.val[i.val]'hlt') (hs _ (List.getElem_mem _)))
    simp only [hoo, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
      (by rw [eo1]; exact ao.push hO)

theorem elem_ins_le (rec : Bool) (j : Usize) (sts : alloc.vec.Vec types.In) {I : Nat} (hs : AllInCap I sts.val) :
    walk.elem_ins rec j sts ⦃ r => r.val.length = sts.val.length ∧ AllInCap I r.val ⦄ := by
  unfold walk.elem_ins
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.In _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact elem_ins_loop_le rec j sts hs sts.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0]) (by simp [h0, AllInCap])

theorem ff_ins_loop_le (k : U8) (sts : alloc.vec.Vec types.In) (rs1 : alloc.vec.Vec types.Out)
    {I n1 : Nat} (hs : AllInCap I sts.val) (h : I + n1 ≤ Usize.max) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.In) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length →
      out.val.length = i.val → AllOutLe n1 rs1.val → AllInCap (I + n1) out.val →
      walk.ff_ins_loop k sts rs1 out i ⦃ r => r.val.length = sts.val.length ∧ AllInCap (I + n1) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi h1 ho a1 ao
    rw [walk.ff_ins_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi h1 ho a1 ao
    rw [walk.ff_ins_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [index_ok sts i hlt', index_ok rs1 i (by omega)]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (ff_in_le k (sts.val[i.val]'hlt') (hs _ (List.getElem_mem _)) (a1 (rs1.val[i.val]'(by omega)) (List.getElem_mem _)) h)
    simp only [hoo, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega) a1
      (by rw [eo1]; exact ao.push hO)

theorem ff_ins_le (k : U8) (sts : alloc.vec.Vec types.In) (rs1 : alloc.vec.Vec types.Out)
    {I n1 : Nat} (hs : AllInCap I sts.val) (h : I + n1 ≤ Usize.max) (h1 : rs1.val.length = sts.val.length) (a1 : AllOutLe n1 rs1.val) :
    walk.ff_ins k sts rs1 ⦃ r => r.val.length = sts.val.length ∧ AllInCap (I + n1) r.val ⦄ := by
  unfold walk.ff_ins
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.In _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact ff_ins_loop_le k sts rs1 hs h sts.val.length out0 0#usize (by simp)
    (by simp) h1 (by simp [h0]) a1 (by simp [h0, AllInCap])

theorem tt_ins_loop_le (k : U8) (sts : alloc.vec.Vec types.In) (rs1 : alloc.vec.Vec types.Out)
    {I : Nat} (hs : AllInCap I sts.val) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.In) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → rs1.val.length = sts.val.length →
      out.val.length = i.val →  AllInCap (I) out.val →
      walk.tt_ins_loop k sts rs1 out i ⦃ r => r.val.length = sts.val.length ∧ AllInCap (I) r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi h1 ho ao
    rw [walk.tt_ins_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi h1 ho ao
    rw [walk.tt_ins_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [index_ok sts i hlt', index_ok rs1 i (by omega)]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (tt_in_le k (sts.val[i.val]'hlt') (hs _ (List.getElem_mem _)) (rs1.val[i.val]'(by omega)))
    simp only [hoo, Std.bind_ok]
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by omega) (by rw [eo1]; simp; omega)
      (by rw [eo1]; exact ao.push hO)

theorem tt_ins_le (k : U8) (sts : alloc.vec.Vec types.In) (rs1 : alloc.vec.Vec types.Out)
    {I : Nat} (hs : AllInCap I sts.val) (h1 : rs1.val.length = sts.val.length)  :
    walk.tt_ins k sts rs1 ⦃ r => r.val.length = sts.val.length ∧ AllInCap (I) r.val ⦄ := by
  unfold walk.tt_ins
  dsimp only
  generalize hc : alloc.vec.Vec.with_capacity types.In _ = out0
  have h0 : out0.val = [] := by rw [← hc]; simp [alloc.vec.Vec.with_capacity]
  exact tt_ins_loop_le k sts rs1 hs sts.val.length out0 0#usize (by simp)
    (by simp) h1 (by simp [h0]) (by simp [h0, AllInCap])

/-! ## Per-entry results of sets, calls and records -/

theorem outsSz_append (a b : List types.Out) : outsSz (a ++ b) = outsSz a + outsSz b := by
  induction a with
  | nil => simp [outsSz]
  | cons x l ih => simp [outsSz, ih]; omega

def AllOptLe (N : Nat) (l : List (Option (alloc.vec.Vec types.Out))) : Prop :=
  ∀ r ∈ l, ∀ rs, r = some rs → outsSz rs.val ≤ N

def AllRecLe (N : Nat) (l : List (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out)))) : Prop :=
  ∀ r ∈ l, ∀ ars, r = some ars → outsSz (ars.val.map Prod.snd) ≤ N

theorem AllOptLe.push {N : Nat} {l : List (Option (alloc.vec.Vec types.Out))}
    {o : Option (alloc.vec.Vec types.Out)} (h : AllOptLe N l)
    (ho : ∀ rs, o = some rs → outsSz rs.val ≤ N) : AllOptLe N (l ++ [o]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · simp at hx; subst hx; exact ho

theorem AllRecLe.push {N : Nat} {l : List (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out)))}
    {o : Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out))} (h : AllRecLe N l)
    (ho : ∀ ars, o = some ars → outsSz (ars.val.map Prod.snd) ≤ N) : AllRecLe N (l ++ [o]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · simp at hx; subst hx; exact ho

theorem index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    ∃ back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i
        = ok (v.val[i.val], back) ∧ ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  rw [← alloc.vec.Vec.index_slice_index, index_ok _ _ h]
  refine ⟨v.set i, by simp, fun y => ?_⟩
  simp

theorem take_opt_outs_le (rss : alloc.vec.Vec (Option (alloc.vec.Vec types.Out))) (i : Usize)
    {N : Nat} (h : i.val < rss.val.length) (hr : AllOptLe N rss.val) :
    walk.take_opt_outs rss i ⦃ p => p.2.val.length = rss.val.length ∧
      (∀ rs, p.1 = some rs → outsSz rs.val ≤ N) ∧ AllOptLe N p.2.val ⦄ := by
  unfold walk.take_opt_outs
  obtain ⟨back, hm, hb⟩ := index_mut_ok rss i h
  rw [hm, Std.bind_ok]
  simp only [core.mem.swap]
  show WP.spec (ok (rss.val[i.val], back none)) _
  rw [WP.spec_ok]
  refine ⟨by rw [hb]; simp, fun rs hrs => hr _ (List.getElem_mem _) rs hrs, ?_⟩
  intro o ho
  rw [hb] at ho
  rcases List.mem_or_eq_of_mem_set ho with ho | rfl
  · exact hr o ho
  · intro rs hrs; cases hrs

/-! ## The `Out` columns of the elements of a set, call or record -/

/-- `cols[q]` has `L` entries, all bounded by `ns[q]`. -/
def ColsAt (L : Nat) (ns : List Nat) (cols : List (alloc.vec.Vec types.Out)) : Prop :=
  ∀ q (hq : q < cols.length), cols[q].val.length = L ∧ AllOutLe (ns.getD q 0) cols[q].val

def ColsOK (L : Nat) (ns : List Nat) (cols : List (alloc.vec.Vec types.Out)) : Prop :=
  cols.length = ns.length ∧ ColsAt L ns cols

theorem ColsAt.set {L : Nat} {ns : List Nat} {cols : List (alloc.vec.Vec types.Out)}
    (h : ColsAt L ns cols) (k : Nat) (_hk : k < cols.length) (v : alloc.vec.Vec types.Out)
    (hv : v.val.length = L) (hb : AllOutLe (ns.getD k 0) v.val) : ColsAt L ns (cols.set k v) := by
  intro q hq
  rw [List.length_set] at hq
  by_cases hqk : k = q
  · subst hqk
    rw [show (cols.set k v)[k]'(by simpa using hq) = v by simp]
    exact ⟨hv, hb⟩
  · simp only [List.getElem_set, hqk, ite_false]
    exact h q hq

theorem ColsAt.push {L : Nat} {ns : List Nat} {cols : List (alloc.vec.Vec types.Out)}
    (h : ColsAt L ns cols) (v : alloc.vec.Vec types.Out) (hv : v.val.length = L)
    (hb : AllOutLe (ns.getD cols.length 0) v.val) : ColsAt L ns (cols ++ [v]) := by
  intro q hq
  rw [List.length_append, List.length_singleton] at hq
  by_cases hqc : q < cols.length
  · simp only [List.getElem_append_left hqc]
    exact h q hqc
  · have : q = cols.length := by omega
    subst this
    rw [show (cols ++ [v])[cols.length]'(by simp) = v by simp]
    exact ⟨hv, hb⟩

theorem column_loop_le (i : Usize) (L : Nat) (ns : List Nat) (hiL : i.val < L) :
    ∀ (n : Nat) (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (out : alloc.vec.Vec types.Out)
      (k : Usize), cols.val.length - k.val = n → k.val ≤ cols.val.length →
      ColsOK L ns cols.val → out.val.length = k.val → outsSz out.val ≤ (ns.take k.val).sum →
      walk.column_loop i cols out k ⦃ r =>
        ColsOK L ns r.2.val ∧ outsSz r.1.val ≤ ns.sum ⦄ := by
  intro n
  induction n with
  | zero =>
    intro cols out k hn hk hc ho hs
    rw [walk.column_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cols := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    refine ⟨hc, ?_⟩
    have : k.val = ns.length := by rw [← hc.1]; omega
    rw [this, List.take_length] at hs
    exact hs
  | succ n ih =>
    intro cols out k hn hk hc ho hs
    rw [walk.column_loop.eq_1]
    have hlt : k < alloc.vec.Vec.len cols := by rw [usize_lt_len]; omega
    have hlt' : k.val < cols.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le cols
    obtain ⟨back, hm, hb⟩ := index_mut_ok cols k hlt'
    rw [hm]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨hl, hbd⟩ := hc.2 k.val hlt'
    obtain ⟨⟨o, v1⟩, hp, l1, b1, c1⟩ := spec_ok_exists (take_out_le (cols.val[k.val]'hlt') i (by omega) hbd)
    dsimp only at l1 b1 c1
    rw [hp]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o1, ho', hO⟩ := spec_ok_exists (res_of_le b1)
    simp only [ho', Std.bind_ok]
    obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
    obtain ⟨w, hw, ew⟩ := push_ok out o1 (by omega)
    simp only [hw, hk1, Std.bind_ok]
    have hset : ColsOK L ns (back v1).val := by
      rw [hb]
      refine ⟨by rw [List.length_set]; exact hc.1, hc.2.set k.val hlt' v1 (by omega) c1⟩
    refine ih (back v1) w k1 (by rw [hb]; simp; omega) (by rw [hb]; simp; omega) hset
      (by rw [ew]; simp; omega) ?_
    rw [ew, outsSz_append, ek1, List.take_add_one]
    have hO' : outSz o1 ≤ ns.getD k.val 0 := hO
    have : ns[k.val]? = some (ns.getD k.val 0) := by
      have : k.val < ns.length := by have := hc.1; omega
      simp [this]
    simp only [this, Option.toList, List.sum_append, List.sum_cons, List.sum_nil, outsSz]
    omega

theorem column_le (i : Usize) (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (L : Nat)
    (ns : List Nat) (hiL : i.val < L) (hc : ColsOK L ns cols.val) :
    walk.column i cols ⦃ r => ColsOK L ns r.2.val ∧ outsSz r.1.val ≤ ns.sum ⦄ := by
  unfold walk.column
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact column_loop_le i L ns hiL cols.val.length cols out0 0#usize (by simp)
    (by simp) hc (by simp [h0]) (by simp [h0, outsSz])

theorem rec_column_loop_le (i : Usize) (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (L : Nat) (ns : List Nat) (hiL : i.val < L) (haxs : axs.val.length = ns.length) :
    ∀ (n : Nat) (cols : alloc.vec.Vec (alloc.vec.Vec types.Out))
      (out : alloc.vec.Vec (alloc.vec.Vec U8 × types.Out)) (k : Usize),
      cols.val.length - k.val = n → k.val ≤ cols.val.length →
      ColsOK L ns cols.val → out.val.length = k.val →
      outsSz (out.val.map Prod.snd) ≤ (ns.take k.val).sum →
      walk.rec_column_loop i axs cols out k ⦃ r =>
        ColsOK L ns r.2.val ∧ outsSz (r.1.val.map Prod.snd) ≤ ns.sum ⦄ := by
  intro n
  induction n with
  | zero =>
    intro cols out k hn hk hc ho hs
    rw [walk.rec_column_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cols := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    refine ⟨hc, ?_⟩
    have : k.val = ns.length := by rw [← hc.1]; omega
    rw [this, List.take_length] at hs
    exact hs
  | succ n ih =>
    intro cols out k hn hk hc ho hs
    rw [walk.rec_column_loop.eq_1]
    have hlt : k < alloc.vec.Vec.len cols := by rw [usize_lt_len]; omega
    have hlt' : k.val < cols.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le cols
    have hka : k.val < axs.val.length := by have := hc.1; omega
    rw [index_ok axs k hka]
    rcases hpe : axs.val[k.val]'hka with ⟨v, e⟩
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨v1, hv1, hveq⟩ := spec_ok_exists (clone_bytes_spec v)
    rw [hv1]
    simp only [Std.bind_ok]
    obtain ⟨back, hm, hb⟩ := index_mut_ok cols k hlt'
    rw [hm]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨hl, hbd⟩ := hc.2 k.val hlt'
    obtain ⟨⟨o, v2⟩, hp, l1, b1, c1⟩ := spec_ok_exists (take_out_le (cols.val[k.val]'hlt') i (by omega) hbd)
    dsimp only at l1 b1 c1
    rw [hp]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o1, ho', hO⟩ := spec_ok_exists (res_of_le b1)
    simp only [ho', Std.bind_ok]
    obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
    obtain ⟨w, hw, ew⟩ := push_ok out (v1, o1) (by omega)
    simp only [hw, hk1, Std.bind_ok]
    have hset : ColsOK L ns (back v2).val := by
      rw [hb]
      refine ⟨by rw [List.length_set]; exact hc.1, hc.2.set k.val hlt' v2 (by omega) c1⟩
    refine ih (back v2) w k1 (by rw [hb]; simp; omega) (by rw [hb]; simp; omega) hset
      (by rw [ew]; simp; omega) ?_
    rw [ew, List.map_append, outsSz_append, ek1, List.take_add_one]
    have hO' : outSz o1 ≤ ns.getD k.val 0 := hO
    have : ns[k.val]? = some (ns.getD k.val 0) := by
      have : k.val < ns.length := by have := hc.1; omega
      simp [this]
    simp only [this, Option.toList, List.sum_append, List.sum_cons, List.sum_nil, outsSz,
      List.map_cons, List.map_nil]
    omega

theorem rec_column_le (i : Usize) (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (L : Nat) (ns : List Nat) (hiL : i.val < L)
    (haxs : axs.val.length = ns.length) (hc : ColsOK L ns cols.val) :
    walk.rec_column i axs cols ⦃ r =>
      ColsOK L ns r.2.val ∧ outsSz (r.1.val.map Prod.snd) ≤ ns.sum ⦄ := by
  unfold walk.rec_column
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity (alloc.vec.Vec U8 × types.Out) _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact rec_column_loop_le i axs L ns hiL haxs cols.val.length cols out0 0#usize
    (by simp) (by simp) hc (by simp [h0])
    (by simp [h0, outsSz])

theorem list_rss_loop_le (sts : alloc.vec.Vec types.In) (ns : List Nat) :
    ∀ (n : Nat) (cols : alloc.vec.Vec (alloc.vec.Vec types.Out))
      (out : alloc.vec.Vec (Option (alloc.vec.Vec types.Out))) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → ColsOK sts.val.length ns cols.val →
      out.val.length = i.val → AllOptLe ns.sum out.val →
      walk.list_rss_loop sts cols out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOptLe ns.sum r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro cols out i hn hi hc ho ao
    rw [walk.list_rss_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro cols out i hn hi hc ho ao
    rw [walk.list_rss_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    rw [index_ok sts i hlt']
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hst : sts.val[i.val]'hlt' with _ | ⟨y, c⟩
    · simp only [Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out none (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih cols o1 i1 (by omega) (by omega) hc (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (by simp))
    · simp only [Std.bind_ok]
      obtain ⟨⟨v, cols2⟩, hcol, hc2, hv⟩ := spec_ok_exists (column_le i cols sts.val.length ns hlt' hc)
      dsimp only at hc2 hv
      simp only [hcol, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (some v) (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih cols2 o1 i1 (by omega) (by omega) hc2 (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (fun rs h => by cases h; exact hv))

theorem list_rss_le (sts : alloc.vec.Vec types.In) (cols : alloc.vec.Vec (alloc.vec.Vec types.Out))
    (ns : List Nat) (hc : ColsOK sts.val.length ns cols.val) :
    walk.list_rss sts cols ⦃ r => r.val.length = sts.val.length ∧ AllOptLe ns.sum r.val ⦄ := by
  unfold walk.list_rss
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec types.Out)) _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact list_rss_loop_le sts ns sts.val.length cols out0 0#usize (by simp)
    (by simp) hc (by simp [h0]) (by simp [h0, AllOptLe])

theorem rec_rss_loop_le (sts : alloc.vec.Vec types.In)
    (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr)) (ns : List Nat)
    (haxs : axs.val.length = ns.length) :
    ∀ (n : Nat) (cols : alloc.vec.Vec (alloc.vec.Vec types.Out))
      (out : alloc.vec.Vec (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out)))) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → ColsOK sts.val.length ns cols.val →
      out.val.length = i.val → AllRecLe ns.sum out.val →
      walk.rec_rss_loop sts axs cols out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllRecLe ns.sum r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro cols out i hn hi hc ho ao
    rw [walk.rec_rss_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro cols out i hn hi hc ho ao
    rw [walk.rec_rss_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    rw [index_ok sts i hlt']
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rcases hst : sts.val[i.val]'hlt' with _ | ⟨y, c⟩
    · simp only [Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out none (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih cols o1 i1 (by omega) (by omega) hc (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (by simp))
    · simp only [Std.bind_ok]
      obtain ⟨⟨v, cols2⟩, hcol, hc2, hv⟩ :=
        spec_ok_exists (rec_column_le i axs cols sts.val.length ns hlt' haxs hc)
      dsimp only at hc2 hv
      simp only [hcol, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out (some v) (by omega)
      simp only [ho1, hi1, Std.bind_ok]
      exact ih cols2 o1 i1 (by omega) (by omega) hc2 (by rw [eo1]; simp; omega)
        (by rw [eo1]; exact ao.push (fun rs h => by cases h; exact hv))

theorem rec_rss_le (sts : alloc.vec.Vec types.In) (axs : alloc.vec.Vec (alloc.vec.Vec U8 × types.Expr))
    (cols : alloc.vec.Vec (alloc.vec.Vec types.Out)) (ns : List Nat)
    (haxs : axs.val.length = ns.length) (hc : ColsOK sts.val.length ns cols.val) :
    walk.rec_rss sts axs cols ⦃ r => r.val.length = sts.val.length ∧ AllRecLe ns.sum r.val ⦄ := by
  unfold walk.rec_rss
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity
    (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out))) _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact rec_rss_loop_le sts axs ns haxs sts.val.length cols out0 0#usize (by simp)
    (by simp) hc (by simp [h0]) (by simp [h0, AllRecLe])

/-! ## `anns_of`, `call_outs`, `set_outs`, `record_outs` -/

theorem anns_of_loop_le (rs : alloc.vec.Vec types.Out) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Ann) (i : Usize),
      rs.val.length - i.val = n → i.val ≤ rs.val.length → out.val.length = i.val →
      walk.anns_of_loop rs out i ⦃ r => r.val.length = rs.val.length ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho
    rw [walk.anns_of_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    omega
  | succ n ih =>
    intro out i hn hi ho
    rw [walk.anns_of_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len rs := by rw [usize_lt_len]; omega
    have hlt' : i.val < rs.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le rs
    rw [index_ok rs i hlt']
    obtain ⟨a, ha, -⟩ := spec_ok_exists (slim_ann_spec (rs.val[i.val]'hlt'))
    simp only [ha, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out a (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)

theorem anns_of_le (rs : alloc.vec.Vec types.Out) :
    walk.anns_of rs ⦃ r => r.val.length = rs.val.length ⦄ := by
  unfold walk.anns_of
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity types.Ann _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact anns_of_loop_le rs rs.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0])

theorem call_outs_loop_le (f : types.ExtFun) (sts : alloc.vec.Vec types.In)
    (rss : alloc.vec.Vec (Option (alloc.vec.Vec types.Out))) {N : Nat}
    (hr : rss.val.length = sts.val.length) (ar : AllOptLe N rss.val) (hN : N ≤ Usize.max) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Out) (i : Usize),
      sts.val.length - i.val = n → i.val ≤ sts.val.length → out.val.length = i.val →
      AllOutLe N out.val →
      walk.call_outs_loop f sts rss out i ⦃ r =>
        r.val.length = sts.val.length ∧ AllOutLe N r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [walk.call_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [walk.call_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len sts := by rw [usize_lt_len]; omega
    have hlt' : i.val < sts.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le sts
    rw [index_ok sts i hlt', index_ok rss i (by omega)]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists
      (call_out_le f (sts.val[i.val]'hlt') (rss.val[i.val]'(by omega))
        (fun rs h => ar _ (List.getElem_mem _) rs h) hN)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
      (by rw [eo1]; exact ao.push hO)

theorem call_outs_le (f : types.ExtFun) (sts : alloc.vec.Vec types.In)
    (rss : alloc.vec.Vec (Option (alloc.vec.Vec types.Out))) {N : Nat}
    (hr : rss.val.length = sts.val.length) (ar : AllOptLe N rss.val) (hN : N ≤ Usize.max) :
    walk.call_outs f sts rss ⦃ r => r.val.length = sts.val.length ∧ AllOutLe N r.val ⦄ := by
  unfold walk.call_outs
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact call_outs_loop_le f sts rss hr ar hN sts.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0]) (by simp [h0, AllOutLe])

theorem record_outs_loop_le (rss : alloc.vec.Vec (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out))))
    {N : Nat} (ar : AllRecLe N rss.val) (hN : N ≤ Usize.max) :
    ∀ (n : Nat) (out : alloc.vec.Vec types.Out) (i : Usize),
      rss.val.length - i.val = n → i.val ≤ rss.val.length → out.val.length = i.val →
      AllOutLe N out.val →
      walk.record_outs_loop rss out i ⦃ r =>
        r.val.length = rss.val.length ∧ AllOutLe N r.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro out i hn hi ho ao
    rw [walk.record_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rss := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, ao⟩
  | succ n ih =>
    intro out i hn hi ho ao
    rw [walk.record_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len rss := by rw [usize_lt_len]; omega
    have hlt' : i.val < rss.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le rss
    rw [index_ok rss i hlt']
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists
      (record_out_le (rss.val[i.val]'hlt') (fun ars h => ar _ (List.getElem_mem _) ars h) hN)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact ih o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega)
      (by rw [eo1]; exact ao.push hO)

theorem record_outs_le (rss : alloc.vec.Vec (Option (alloc.vec.Vec (alloc.vec.Vec U8 × types.Out))))
    {N : Nat} (ar : AllRecLe N rss.val) (hN : N ≤ Usize.max) :
    walk.record_outs rss ⦃ r => r.val.length = rss.val.length ∧ AllOutLe N r.val ⦄ := by
  unfold walk.record_outs
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact record_outs_loop_le rss ar hN rss.val.length out0 0#usize (by simp)
    (by simp) (by simp [h0]) (by simp [h0, AllOutLe])

theorem set_outs_loop_le {N : Nat} (hN : N ≤ Usize.max) :
    ∀ (n : Nat) (rss : alloc.vec.Vec (Option (alloc.vec.Vec types.Out)))
      (out : alloc.vec.Vec types.Out) (i : Usize),
      rss.val.length - i.val = n → i.val ≤ rss.val.length → out.val.length = i.val →
      AllOptLe N rss.val → AllOutLe N out.val →
      walk.set_outs_loop rss out i ⦃ r => AllOutLe N r.val ∧ r.val.length = rss.val.length ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rss out i hn hi ho ar ao
    rw [walk.set_outs_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rss := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨ao, by omega⟩
  | succ n ih =>
    intro rss out i hn hi ho ar ao
    rw [walk.set_outs_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len rss := by rw [usize_lt_len]; omega
    have hlt' : i.val < rss.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    have := vec_len_le rss
    obtain ⟨⟨r, rss1⟩, hp, l1, b1, c1⟩ := spec_ok_exists (take_opt_outs_le rss i hlt' ar)
    dsimp only at l1 b1 c1
    rw [hp]
    simp only [Std.bind_ok, uncurry_apply_pair]
    obtain ⟨o, hoo, hO⟩ := spec_ok_exists (set_out_le r b1 hN)
    simp only [hoo, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out o (by omega)
    simp only [ho1, hi1, Std.bind_ok]
    exact WP.spec_mono
      (ih rss1 o1 i1 (by omega) (by omega) (by rw [eo1]; simp; omega) c1
        (by rw [eo1]; exact ao.push hO))
      (fun r hr => ⟨hr.1, by omega⟩)

theorem set_outs_le {N : Nat} (hN : N ≤ Usize.max)
    (rss : alloc.vec.Vec (Option (alloc.vec.Vec types.Out))) (ar : AllOptLe N rss.val) :
    walk.set_outs rss ⦃ r => r.val.length = rss.val.length ∧ AllOutLe N r.val ⦄ := by
  unfold walk.set_outs
  dsimp only
  generalize hw : alloc.vec.Vec.with_capacity types.Out _ = out0
  have h0 : out0.val = [] := by rw [← hw]; simp [alloc.vec.Vec.with_capacity]
  exact WP.spec_mono
    (set_outs_loop_le hN rss.val.length rss out0 0#usize (by simp)
      (by simp) (by simp [h0]) ar (by simp [h0, AllOutLe]))
    (fun r hr => ⟨hr.2, hr.1⟩)

end CedarcProofs
