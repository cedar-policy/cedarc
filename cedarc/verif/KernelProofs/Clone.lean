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

import KernelProofs.Loops

/-!
# The clones are identities

`clone_x x = ok r → r = x` for every clone function of the kernel.
-/

open Aeneas Aeneas.Std Result
open cedarc_kernel.caps cedarc_kernel.clone cedarc_kernel.comb cedarc_kernel.eq cedarc_kernel.lookup cedarc_kernel.lub cedarc_kernel.types cedarc_kernel.walk
open Aeneas.Data.ListN

namespace KernelProofs

/-- A loop `out.push (g a[i])` for `i` from `0`, with `g` an identity on the elements of `a`. -/
theorem clone_loop {α : Type} (a : alloc.vec.Vec α) (g : α → Result α)
    (hg : ∀ j (h : j < a.val.length) y, g a.val[j] = ok y → y = a.val[j])
    (L : alloc.vec.Vec α → Usize → Result (alloc.vec.Vec α))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← g x
        let out1 ← alloc.vec.Vec.push out y
        let i1 ← i + 1#usize
        L out1 i1) else ok out) :
    ∀ r, L (alloc.vec.Vec.new α) 0#usize = ok r → r = a := by
  intro r h
  have := map_loop a.val.length (fun j y => ∃ h : j < a.val.length, y = a.val[j]) L (by
    intro out i r h
    rw [hL] at h
    split at h
    · obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      obtain ⟨hlt, rfl⟩ := index_eq_ok hx
      exact Or.inl ⟨hlt, y, out1, i1, (show ∃ h : i.val < a.val.length, y = a.val[i.val] from ⟨hlt, hg _ hlt y hy⟩),
        push_eq_ok ho, add1_eq_ok hi1, h4⟩
    · rename_i hi
      simp only [Result.ok.injEq] at h
      refine Or.inr ⟨?_, h.symm⟩
      simp at hi; scalar_tac) _ _ r h
  obtain ⟨ys, hr, hf⟩ := this
  have h2 : List.Forall₂ Eq ys a.val :=
    map_loop_forall₂ (Q := fun j y => ∃ h : j < a.val.length, y = a.val[j]) (R := Eq) (l := a.val)
      (by simpa using hf) (fun j hj y hq => by obtain ⟨_, hy⟩ := hq; exact hy)
  rw [List.forall₂_eq_eq_eq] at h2
  apply alloc.vec.Vec.ext
  simpa [h2] using hr

theorem clone_bytes_ok (a : alloc.vec.Vec Std.U8) (r) (h : clone_bytes a = ok r) : r = a := by
  unfold clone_bytes alloc.vec.Vec.extend_from_slice at h
  dsimp only at h
  split at h
  · obtain ⟨s', hs, h1⟩ := bind_eq_ok h
    have hsp := List.clone_spec (clone := core.clone.CloneU8.clone) (l := (alloc.vec.Vec.deref a).val)
      (fun _ _ => rfl)
    rw [hs, Std.WP.spec_ok] at hsp
    simp only [Result.ok.injEq] at h1; subst h1
    apply alloc.vec.Vec.ext
    simp [hsp.1, alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref]
  · simp at h

theorem clone_path_ok (a : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (r) (h : clone_path a = ok r) :
    r = a :=
  clone_loop a clone_bytes (fun _ _ y h => clone_bytes_ok _ y h) (clone_path_loop a)
    (fun out i => by rw [clone_path_loop.eq_1]) r h

theorem clone_name_ok (n : Name) (r) (h : clone_name n = ok r) : r = n := by
  unfold clone_name at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]

theorem clone_uid_ok (u : Uid) (r) (h : clone_uid u = ok r) : r = u := by
  unfold clone_uid at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_name_ok _ _ hv, clone_bytes_ok _ _ hv1]

theorem clone_prim_ok (p : Prim) (r) (h : clone_prim p = ok r) : r = p := by
  unfold clone_prim at h
  cases p with
  | Bool b => simpa using h.symm
  | Int i => simpa using h.symm
  | Str s =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_bytes_ok _ _ hv]
  | Uid u =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_uid_ok _ _ hv]

theorem clone_var_ok (v : Var) (r) (h : clone_var v = ok r) : r = v := by
  unfold clone_var at h; cases v <;> simpa using h.symm

theorem clone_pat_elem_ok (p : PatElem) (r) (h : clone_pat_elem p = ok r) : r = p := by
  unfold clone_pat_elem at h; cases p <;> simpa using h.symm

theorem clone_pattern_ok (a : alloc.vec.Vec PatElem) (r) (h : clone_pattern a = ok r) : r = a :=
  clone_loop a clone_pat_elem (fun _ _ y h => clone_pat_elem_ok _ y h) (clone_pattern_loop a)
    (fun out i => by rw [clone_pattern_loop.eq_1]) r h

theorem clone_unary_op_ok (o : UnaryOp) (r) (h : clone_unary_op o = ok r) : r = o := by
  unfold clone_unary_op at h
  cases o with
  | Like p =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_pattern_ok _ _ hv]
  | Is n =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_name_ok _ _ hv]
  | _ => simpa using h.symm

theorem clone_binary_op_ok (o : BinaryOp) (r) (h : clone_binary_op o = ok r) : r = o := by
  unfold clone_binary_op at h; cases o <;> simpa using h.symm

theorem clone_ext_fun_ok (f : ExtFun) (r) (h : clone_ext_fun f = ok r) : r = f := by
  unfold clone_ext_fun at h; cases f <;> simpa using h.symm

/-! A size of a Rust `Expr`, for the recursion through `Vec Expr` and `Vec (Vec U8 × Expr)`. -/

mutual
def esz : Expr → Nat
  | .Lit _ | .Var _ => 0
  | .Ite a b c => esz a + esz b + esz c + 1
  | .And a b | .Or a b | .BinaryApp _ a b => esz a + esz b + 1
  | .UnaryApp _ a | .GetAttr a _ | .HasAttr a _ | .ExtHasAttr a _ _ => esz a + 1
  | .Set xs | .Call _ xs => evsz xs + 1
  | .Record axs => avsz axs + 1
def evsz : alloc.vec.Vec Expr → Nat
  | ⟨s⟩ => essz s
def essz : Slice Expr → Nat
  | ⟨_, l, _⟩ => elsz l
def elsz : {n : Nat} → Aeneas.Data.ListN.ListN Expr n → Nat
  | _, .nil => 0
  | _, .cons x l => esz x + elsz l + 1
def avsz : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Expr) → Nat
  | ⟨s⟩ => assz s
def assz : Slice (alloc.vec.Vec Std.U8 × Expr) → Nat
  | ⟨_, l, _⟩ => alsz l
def alsz : {n : Nat} → Aeneas.Data.ListN.ListN (alloc.vec.Vec Std.U8 × Expr) n → Nat
  | _, .nil => 0
  | _, .cons (_, x) l => esz x + alsz l + 1
end

theorem elsz_get : ∀ {n} (l : Aeneas.Data.ListN.ListN Expr n) (j : Nat) (h : j < l.toList.length),
    esz l.toList[j] < elsz l
  | _, .nil, _, h => by simp [Aeneas.Data.ListN.ListN.toList] at h
  | _, .cons x l, 0, _ => by simp [Aeneas.Data.ListN.ListN.toList, elsz]
  | _, .cons x l, j + 1, h => by
    have := elsz_get l j (by simpa [Aeneas.Data.ListN.ListN.toList] using h)
    simp [Aeneas.Data.ListN.ListN.toList, elsz]; omega

theorem alsz_get : ∀ {n} (l : Aeneas.Data.ListN.ListN (alloc.vec.Vec Std.U8 × Expr) n) (j : Nat)
    (h : j < l.toList.length), esz l.toList[j].2 < alsz l
  | _, .nil, _, h => by simp [Aeneas.Data.ListN.ListN.toList] at h
  | _, .cons (_, x) l, 0, _ => by simp [Aeneas.Data.ListN.ListN.toList, alsz]
  | _, .cons p l, j + 1, h => by
    have := alsz_get l j (by simpa [Aeneas.Data.ListN.ListN.toList] using h)
    obtain ⟨_, _⟩ := p
    simp [Aeneas.Data.ListN.ListN.toList, alsz]; omega

theorem evsz_get (xs : alloc.vec.Vec Expr) (j : Nat) (h : j < xs.val.length) :
    esz xs.val[j] < evsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact elsz_get l j h

theorem avsz_get (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Expr)) (j : Nat) (h : j < xs.val.length) :
    esz xs.val[j].2 < avsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact alsz_get l j h

theorem clone_expr_ok_n : ∀ (n : Nat) (x : Expr), esz x < n → ∀ r, clone_expr x = ok r → r = x
  | 0, _, h, _, _ => by omega
  | n + 1, x, hn, r, h => by
    rw [clone_expr.eq_def] at h
    cases x with
    | Lit p =>
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1; rw [clone_prim_ok _ _ hv]
    | Var v =>
      obtain ⟨w, hw, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1; rw [clone_var_ok _ _ hw]
    | Ite a b c =>
      simp only [rc_clone_bind, Result.ok.injEq] at h; exact h.symm
    | And a b =>
      simp only [rc_clone_bind, Result.ok.injEq] at h; exact h.symm
    | Or a b =>
      simp only [rc_clone_bind, Result.ok.injEq] at h; exact h.symm
    | UnaryApp o a =>
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      simp only [rc_clone_bind, Result.ok.injEq] at h1; subst h1
      rw [clone_unary_op_ok _ _ ho]
    | BinaryApp o a b =>
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      simp only [rc_clone_bind] at h1
      simp only [Result.ok.injEq] at h1; subst h1
      rw [clone_binary_op_ok _ _ ho]
    | GetAttr a s =>
      simp only [rc_clone_bind] at h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv]
    | HasAttr a s =>
      simp only [rc_clone_bind] at h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv]
    | ExtHasAttr a s l =>
      simp only [rc_clone_bind] at h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]
    | Set xs =>
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      rw [clone_exprs.eq_1] at hv
      rw [clone_loop xs clone_expr
        (fun j hj y hy => clone_expr_ok_n n _ (by have := evsz_get xs j hj; simp only [esz] at hn; omega) _ hy)
        (clone_exprs_loop xs) (fun out i => by rw [clone_exprs_loop.eq_1]) v hv]
    | Record axs =>
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      rw [clone_attr_exprs.eq_1] at hv
      rw [clone_loop axs
        (fun p => do
          let v1 ← clone_bytes p.1
          let e1 ← clone_expr p.2
          ok (v1, e1))
        (fun j hj y hy => by
          obtain ⟨v, hv, h1⟩ := bind_eq_ok hy
          obtain ⟨e, he, h2⟩ := bind_eq_ok h1
          simp only [Result.ok.injEq] at h2; subst h2
          have := avsz_get axs j hj
          simp only [esz] at hn
          rw [clone_bytes_ok _ _ hv, clone_expr_ok_n n _ (by omega) _ he])
        (clone_attr_exprs_loop axs)
        (fun out i => by
          rw [clone_attr_exprs_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) v hv]
    | Call f xs =>
      obtain ⟨f1, hf, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_exprs.eq_1] at hv
      rw [clone_ext_fun_ok _ _ hf, clone_loop xs clone_expr
        (fun j hj y hy => clone_expr_ok_n n _ (by have := evsz_get xs j hj; simp only [esz] at hn; omega) _ hy)
        (clone_exprs_loop xs) (fun out i => by rw [clone_exprs_loop.eq_1]) v hv]

theorem clone_expr_ok (x : Expr) (r) (h : clone_expr x = ok r) : r = x :=
  clone_expr_ok_n (esz x + 1) x (by omega) r h

theorem clone_bt_ok (b : BoolType) (r) (h : clone_bt b = ok r) : r = b := by
  unfold clone_bt at h; cases b <;> simpa using h.symm

theorem clone_ext_ok (b : ExtType) (r) (h : clone_ext b = ok r) : r = b := by
  unfold clone_ext at h; cases b <;> simpa using h.symm

/-! A size of a Rust `CedarType`, for the recursion through `Vec Field`. -/

mutual
def tsz : CedarType → Nat
  | .Set t => tsz t + 1
  | .Record fs => vsz fs + 1
  | _ => 0
def fdsz : Field → Nat
  | .mk _ _ t => tsz t + 1
def vsz : alloc.vec.Vec Field → Nat
  | ⟨s⟩ => ssz s
def ssz : Slice Field → Nat
  | ⟨_, l, _⟩ => lsz l
def lsz : {n : Nat} → Aeneas.Data.ListN.ListN Field n → Nat
  | _, .nil => 0
  | _, .cons f l => fdsz f + lsz l + 1
end

theorem lsz_get : ∀ {n} (l : Aeneas.Data.ListN.ListN Field n) (j : Nat) (h : j < l.toList.length),
    tsz l.toList[j].ty < lsz l
  | _, .nil, _, h => by simp [Aeneas.Data.ListN.ListN.toList] at h
  | _, .cons (.mk _ _ t) l, 0, _ => by
    simp [Aeneas.Data.ListN.ListN.toList, lsz, fdsz]; omega
  | _, .cons f l, j + 1, h => by
    have := lsz_get l j (by simpa [Aeneas.Data.ListN.ListN.toList] using h)
    simp [Aeneas.Data.ListN.ListN.toList, lsz]; omega

theorem tsz_get (fs : alloc.vec.Vec Field) (j : Nat) (h : j < fs.val.length) :
    tsz fs.val[j].ty < tsz (.Record fs) := by
  obtain ⟨⟨n, l, b⟩⟩ := fs
  have := lsz_get l j h
  simp only [tsz, vsz, ssz]
  exact Nat.lt_succ_of_lt this

theorem clone_cty_ok : ∀ (n : Nat) (t : CedarType), tsz t < n → ∀ r, clone_cty t = ok r → r = t
  | 0, _, h, _, _ => by omega
  | n + 1, t, hn, r, h => by
    cases t with
    | Bool b =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1; rw [clone_bt_ok _ _ hv]
    | Int =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      simpa using h.symm
    | Str =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      simpa using h.symm
    | Entity nm =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1; rw [clone_name_ok _ _ hv]
    | Set s =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      rw [clone_cty_ok n s (by simp only [tsz] at hn; omega) _ hv]
    | Record fs =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      simp only [rc_clone_bind, Result.ok.injEq] at h; exact h.symm
    | Ext e =>
      rw [clone_cty.eq_def] at h; dsimp only at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1; rw [clone_ext_ok _ _ hv]

theorem clone_cty_ok' (t : CedarType) (r) (h : clone_cty t = ok r) : r = t :=
  clone_cty_ok (tsz t + 1) t (by omega) r h

theorem clone_fields_ok (fs : alloc.vec.Vec cedarc_kernel.types.Field) (r) (h : clone_fields fs = ok r) : r = fs := by
  rw [clone_fields.eq_1] at h
  exact clone_loop fs
    (fun f => do
      let v ← clone_bytes f.attr
      let ct ← clone_cty f.ty
      ok (cedarc_kernel.types.Field.mk v f.required ct))
    (fun j _ y hy => by
      obtain ⟨v, hv, h1⟩ := bind_eq_ok hy
      obtain ⟨ct, hct, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv, clone_cty_ok' _ _ hct]
      cases fs.val[j]; rfl)
    (clone_fields_loop fs)
    (fun out i => by rw [clone_fields_loop.eq_1]; simp) r h

theorem clone_key_ok (k : Key) (r) (h : clone_key k = ok r) : r = k := by
  unfold clone_key at h
  cases k with
  | Attr a =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_bytes_ok _ _ hv]
  | Tag x =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_expr_ok _ _ hv]

theorem clone_cap_ok (c : Cap) (r) (h : clone_cap c = ok r) : r = c := by
  unfold clone_cap at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_expr_ok _ _ hv, clone_key_ok _ _ hv1]

theorem clone_caps_ok (a : alloc.vec.Vec Cap) (r) (h : clone_caps a = ok r) : r = a :=
  clone_loop a clone_cap (fun _ _ y h => clone_cap_ok _ y h) (clone_caps_loop a)
    (fun out i => by rw [clone_caps_loop.eq_1]) r h

theorem clone_read_ok (c : Read) (r) (h : clone_read c = ok r) : r = c := by
  unfold clone_read at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  rw [clone_expr_ok _ _ hv, clone_bytes_ok _ _ hv1]

theorem clone_reads_ok (a : alloc.vec.Vec Read) (r) (h : clone_reads a = ok r) : r = a :=
  clone_loop a clone_read (fun _ _ y h => clone_read_ok _ y h) (clone_reads_loop a)
    (fun out i => by rw [clone_reads_loop.eq_1]) r h

theorem clone_reads_opt_ok (a : Option (alloc.vec.Vec Read)) (r) (h : clone_reads_opt a = ok r) :
    r = a := by
  unfold clone_reads_opt at h
  cases a with
  | none => simpa using h.symm
  | some rs =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_reads_ok _ _ hv]

theorem clone_slim_ok (s : Slim) (r) (h : clone_slim s = ok r) : r = s := by
  unfold clone_slim at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
  simp only [Result.ok.injEq] at h3; subst h3
  rw [clone_cty_ok' _ _ hv, clone_reads_opt_ok _ _ hv1, clone_reads_ok _ _ hv2]

end KernelProofs
