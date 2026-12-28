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
import CedarcProofs.Complete.Encoder.AsmBasic

/-!
# Totality of the helpers of the expression compiler

The functions of `compiler.rs` that the mutual recursion `compile_at_acc`, `cond_at`,
`bind_then_acc`, `compile_node_acc` calls and that return with no size bound: the
annotations (`dead_everywhere`, `fold_b`, `is_true`, `is_false`), the equality of merged
expressions (`mexpr_eq`), the count of occurrences (`occ_c`, which saturates at 2), the
leftmost path (`left_child`, `left_at`) and the comparison of an expression with a merged
expression (`expr_mexpr_eq`). Each is proved by induction on `msz` (or `esz`) and on the index
of its loops.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-- A loop on an index `i < len`, whose step returns or continues at `i + 1`, returns. -/
theorem wloop {α β : Type} (len : Nat) (loop : α → Usize → Result β) (P : α → Usize → Prop)
    (hbase : ∀ a i, P a i → len ≤ i.val → loop a i ⦃ _ => True ⦄)
    (hstep : ∀ a i, P a i → i.val < len →
      (∀ a' (j : Usize), P a' j → j.val = i.val + 1 → loop a' j ⦃ _ => True ⦄) →
      loop a i ⦃ _ => True ⦄) :
    ∀ a i, P a i → loop a i ⦃ _ => True ⦄ := by
  have : ∀ m a (i : Usize), len - i.val = m → P a i → loop a i ⦃ _ => True ⦄ := by
    intro m
    induction m with
    | zero => intro a i hm hp; exact hbase a i hp (by omega)
    | succ m ih =>
      intro a i hm hp
      exact hstep a i hp (by omega) (fun a' j hp' hj => ih a' j (by omega) hp')
  exact fun a i hp => this _ a i rfl hp

theorem tot_bind {α β : Type} {f : Result α} {g : α → Result β} (h1 : f ⦃ _ => True ⦄)
    (h2 : ∀ x, g x ⦃ _ => True ⦄) : (f >>= g) ⦃ _ => True ⦄ := by
  obtain ⟨x, hx, -⟩ := spec_ok_exists h1
  rw [hx]; simpa using h2 x

@[step] theorem anns_spec (m : types.MTypedExpr) : compiler.anns m ⦃ _ => True ⦄ := by
  unfold compiler.anns; cases m <;> simp

theorem dead_everywhere_loop_tot (xs : alloc.vec.Vec types.Ann) (i : Usize) :
    compiler.dead_everywhere_loop xs i ⦃ _ => True ⦄ := by
  loop_tot xs i compiler.dead_everywhere_loop.eq_1

@[step] theorem dead_everywhere_spec (m : types.MTypedExpr) :
    compiler.dead_everywhere m ⦃ _ => True ⦄ := by
  unfold compiler.dead_everywhere
  obtain ⟨xs, hxs, -⟩ := spec_ok_exists (anns_spec m)
  rw [hxs, Std.bind_ok]; exact dead_everywhere_loop_tot xs 0#usize

@[step] theorem ann_is_spec (b : Bool) (a : types.Ann) : compiler.ann_is b a ⦃ _ => True ⦄ := by
  unfold compiler.ann_is; cases a <;> tot2

theorem all_ann_is_loop_tot (b : Bool) (xs : alloc.vec.Vec types.Ann) (i : Usize) :
    compiler.all_ann_is_loop b xs i ⦃ _ => True ⦄ := by
  loop_tot xs i compiler.all_ann_is_loop.eq_1

@[step] theorem all_ann_is_spec (b : Bool) (xs : alloc.vec.Vec types.Ann) :
    compiler.all_ann_is b xs ⦃ _ => True ⦄ := by
  unfold compiler.all_ann_is; exact all_ann_is_loop_tot b xs 0#usize

@[step] theorem fold_b_spec (m : types.MTypedExpr) : compiler.fold_b m ⦃ _ => True ⦄ := by
  unfold compiler.fold_b; tot2

@[step] theorem fold_b_is_spec (m : types.MTypedExpr) (b : Bool) :
    compiler.fold_b_is m b ⦃ _ => True ⦄ := by
  unfold compiler.fold_b_is; tot2

@[step] theorem is_true_spec (m : types.MTypedExpr) : compiler.is_true m ⦃ _ => True ⦄ := by
  unfold compiler.is_true; cases m <;> tot2

@[step] theorem is_false_spec (m : types.MTypedExpr) : compiler.is_false m ⦃ _ => True ⦄ := by
  unfold compiler.is_false; cases m <;> tot2

@[step] theorem worth_spec (m : types.MTypedExpr) : compiler.worth m ⦃ _ => True ⦄ := by
  unfold compiler.worth; cases m <;> simp

@[step] theorem sat_inc_spec (k : Usize) : compiler.sat_inc k ⦃ _ => True ⦄ := by
  unfold compiler.sat_inc; tot2

theorem left_child_spec (m : types.MTypedExpr) :
    compiler.left_child m ⦃ r => ∀ a, r = some a → msz a < msz m ⦄ := by
  unfold compiler.left_child
  cases m
  case Set xs anns =>
    simp only
    by_cases h : alloc.vec.Vec.len xs > 0#usize
    · have h' : 0 < xs.val.length := by
        simp only [gt_iff_lt, UScalar.lt_equiv] at h; simpa [alloc.vec.Vec.len] using h
      simp only [h, ↓reduceIte, index_ok xs 0#usize h', Std.bind_ok, WP.spec_ok]
      intro a ha; cases ha
      have := mvsz_get xs 0 h'; simp only [msz]; simpa using (by omega : msz xs.val[0] < mvsz xs + 1)
    · simp [h]
  case Call f xs anns =>
    simp only
    by_cases h : alloc.vec.Vec.len xs > 0#usize
    · have h' : 0 < xs.val.length := by
        simp only [gt_iff_lt, UScalar.lt_equiv] at h; simpa [alloc.vec.Vec.len] using h
      simp only [h, ↓reduceIte, index_ok xs 0#usize h', Std.bind_ok, WP.spec_ok]
      intro a ha; cases ha
      have := mvsz_get xs 0 h'; simp only [msz]; simpa using (by omega : msz xs.val[0] < mvsz xs + 1)
    · simp [h]
  case Record axs anns =>
    simp only
    by_cases h : alloc.vec.Vec.len axs > 0#usize
    · have h' : 0 < axs.val.length := by
        simp only [gt_iff_lt, UScalar.lt_equiv] at h; simpa [alloc.vec.Vec.len] using h
      simp only [h, ↓reduceIte, index_ok axs 0#usize h', Std.bind_ok]
      have := mavsz_get axs 0 h'
      obtain ⟨⟨k, me⟩, hx⟩ : ∃ p, axs.val[(0#usize : Usize).val]'(by simpa using h') = p := ⟨_, rfl⟩
      simp only [hx, Std.uncurry_apply_pair, WP.spec_ok]
      intro a ha; cases ha
      have hx0 : axs.val[0] = (k, me) := by simpa using hx
      rw [hx0] at this
      simp only [msz]
      simp at this
      omega
    · simp [h]
  all_goals simp only [WP.spec_ok]
  all_goals (intro a ha; cases ha)
  all_goals simp [msz]
  omega

/-- A loop comparing two vectors pointwise returns when the comparison returns. -/
theorem vec_eq_tot {α α' : Type} (a : alloc.vec.Vec α) (b : alloc.vec.Vec α')
    (t : α → α' → Result Bool)
    (ht : ∀ j (hj : j < a.val.length) (hj' : j < b.val.length), t a.val[j] b.val[j] ⦃ _ => True ⦄)
    (L : Usize → Result Bool)
    (hL : ∀ i, L i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α') b i
        let c ← t x y
        if c then (do let i1 ← i + 1#usize; L i1) else ok false) else ok true) :
    (if (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true then ok false else L 0#usize) ⦃ _ => True ⦄ := by
  split
  · simp
  rename_i hne
  have hl : a.val.length = b.val.length := by simpa [alloc.vec.Vec.len] using hne
  have := vec_len_le a
  refine wloop a.val.length (fun (_ : Unit) i => L i) (fun _ _ => True) (fun _ i _ hi => ?_)
    (fun _ i _ hi ih => ?_) () 0#usize trivial
  · rw [hL]
    have : ¬ i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp [this]
  · rw [hL]
    have hi1 : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp only [hi1, ↓reduceIte, index_ok _ _ hi, Std.bind_ok, index_ok b i (by omega)]
    obtain ⟨c, hc, -⟩ := spec_ok_exists (ht i.val hi (by omega))
    rw [hc, Std.bind_ok]
    cases c
    · simp
    · simp only [↓reduceIte]
      obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
      rw [hi1', Std.bind_ok]
      exact ih () i1 trivial ei1

theorem mexpr_eq_tot (n : Nat) : ∀ a b : types.MTypedExpr, msz a < n →
    compiler.mexpr_eq a b ⦃ _ => True ⦄ := by
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b hn
    have hl : ∀ xs ys : alloc.vec.Vec types.MTypedExpr, mvsz xs < n + 1 →
        compiler.mexprs_eq xs ys ⦃ _ => True ⦄ := by
      intro xs ys hs
      rw [compiler.mexprs_eq.eq_1]
      exact vec_eq_tot xs ys compiler.mexpr_eq (fun j hj hj' => ih _ _ (by
        have := mvsz_get xs j hj; omega)) _ (fun i => by rw [compiler.mexprs_eq_loop.eq_1])
    have hr : ∀ xs ys : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.MTypedExpr), mavsz xs < n + 1 →
        compiler.attr_mexprs_eq xs ys ⦃ _ => True ⦄ := by
      intro xs ys hs
      rw [compiler.attr_mexprs_eq.eq_1]
      refine vec_eq_tot xs ys compiler.attr_mexpr_eq (fun j hj hj' => ?_) _
        (fun i => by rw [compiler.attr_mexprs_eq_loop.eq_1])
      have := mavsz_get xs j hj
      generalize xs.val[j] = p at this ⊢
      generalize ys.val[j] = q
      obtain ⟨pv, pe⟩ := p
      obtain ⟨qv, qe⟩ := q
      rw [compiler.attr_mexpr_eq.eq_1]
      simp only [Std.uncurry_apply_pair]
      obtain ⟨c, hc, -⟩ := spec_ok_exists (bytes_eq_spec pv qv)
      simp only [hc, Std.bind_ok]
      cases c
      · simp
      · simp only [↓reduceIte]; exact ih pe qe (by simp at this; omega)
    rw [compiler.mexpr_eq.eq_def]
    cases a <;> cases b <;> dsimp only <;> (try simp only [WP.spec_ok])
    all_goals simp only [msz] at hn
    all_goals first
      | exact hl _ _ (by omega)
      | exact hr _ _ (by omega)
      | tot2

@[step] theorem mexpr_eq_spec (a b : types.MTypedExpr) : compiler.mexpr_eq a b ⦃ _ => True ⦄ :=
  mexpr_eq_tot (msz a + 1) a b (by omega)

theorem untyped_tot (n : Nat) : ∀ m : types.MTypedExpr, msz m < n →
    compiler.untyped m ⦃ _ => True ⦄ := by
  induction n with
  | zero => intro m h; omega
  | succ n ih =>
    intro m hn
    have hl : ∀ xs : alloc.vec.Vec types.MTypedExpr, mvsz xs < n + 1 →
        compiler.untyped_list xs ⦃ _ => True ⦄ := by
      intro xs hs
      rw [compiler.untyped_list.eq_1]
      have := vec_len_le xs
      refine wloop xs.val.length (fun out i => compiler.untyped_list_loop xs out i)
        (fun out i => out.val.length ≤ i.val) (fun out i _ hi => ?_) (fun out i ho hi ihl => ?_)
        _ 0#usize (by simp)
      · rw [compiler.untyped_list_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp [this]
      · rw [compiler.untyped_list_loop.eq_1]
        have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp only [hi1, ↓reduceIte, index_ok _ _ hi, Std.bind_ok]
        refine tot_bind (ih _ (by have := mvsz_get xs i.val hi; omega)) (fun e => ?_)
        obtain ⟨o1, ho1, eo1⟩ := push_ok out e (by omega)
        rw [ho1, Std.bind_ok]
        obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
        rw [hi1', Std.bind_ok]
        exact ihl o1 i1 (by rw [eo1]; simp; omega) ei1
    have hr : ∀ xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.MTypedExpr), mavsz xs < n + 1 →
        compiler.untyped_rec xs ⦃ _ => True ⦄ := by
      intro xs hs
      rw [compiler.untyped_rec.eq_1]
      have := vec_len_le xs
      refine wloop xs.val.length (fun out i => compiler.untyped_rec_loop xs out i)
        (fun out i => out.val.length ≤ i.val) (fun out i _ hi => ?_) (fun out i ho hi ihl => ?_)
        _ 0#usize (by simp)
      · rw [compiler.untyped_rec_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp [this]
      · rw [compiler.untyped_rec_loop.eq_1]
        have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp only [hi1, ↓reduceIte]
        have hidx := index_ok xs i hi
        have hsz := mavsz_get xs i.val hi
        generalize hq : (xs.val[i.val]'hi) = q at hidx hsz
        obtain ⟨v, me⟩ := q
        rw [hidx, Std.bind_ok]
        simp only [Std.uncurry_apply_pair, clone_bytes_total, Std.bind_ok]
        refine tot_bind (ih me (by simp at hsz; omega)) (fun e => ?_)
        obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, e) (by omega)
        rw [ho1, Std.bind_ok]
        obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
        rw [hi1', Std.bind_ok]
        exact ihl o1 i1 (by rw [eo1]; simp; omega) ei1
    rw [compiler.untyped.eq_def]
    cases m <;> simp only [msz] at hn
    all_goals tot2

@[step] theorem untyped_spec (m : types.MTypedExpr) : compiler.untyped m ⦃ _ => True ⦄ :=
  untyped_tot (msz m + 1) m (by omega)

theorem occ_c_tot (s : types.MTypedExpr) (n : Nat) : ∀ (k : Usize) (x : types.MTypedExpr), msz x < n →
    compiler.occ_c s k x ⦃ _ => True ⦄ := by
  induction n with
  | zero => intro k x h; omega
  | succ n ih =>
    intro k x hn
    have hl : ∀ (k : Usize) (xs : alloc.vec.Vec types.MTypedExpr), mvsz xs < n + 1 →
        compiler.occ_c_list s k xs ⦃ _ => True ⦄ := by
      intro k xs hs
      rw [compiler.occ_c_list.eq_1]
      have := vec_len_le xs
      refine wloop xs.val.length (fun k i => compiler.occ_c_list_loop s xs k i)
        (fun _ _ => True) (fun k i _ hi => ?_) (fun k i _ hi ihl => ?_) _ 0#usize trivial
      · rw [compiler.occ_c_list_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp [this]
      · rw [compiler.occ_c_list_loop.eq_1]
        have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp only [hi1, ↓reduceIte, index_ok _ _ hi, Std.bind_ok]
        refine tot_bind (ih k _ (by have := mvsz_get xs i.val hi; omega)) (fun e => ?_)
        obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
        rw [hi1', Std.bind_ok]
        exact ihl e i1 trivial ei1
    have hr : ∀ (k : Usize) (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.MTypedExpr)),
        mavsz xs < n + 1 → compiler.occ_c_rec s k xs ⦃ _ => True ⦄ := by
      intro k xs hs
      rw [compiler.occ_c_rec.eq_1]
      have := vec_len_le xs
      refine wloop xs.val.length (fun k i => compiler.occ_c_rec_loop s xs k i)
        (fun _ _ => True) (fun k i _ hi => ?_) (fun k i _ hi ihl => ?_) _ 0#usize trivial
      · rw [compiler.occ_c_rec_loop.eq_1]
        have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp [this]
      · rw [compiler.occ_c_rec_loop.eq_1]
        have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
        simp only [hi1, ↓reduceIte]
        have hidx := index_ok xs i hi
        have hsz := mavsz_get xs i.val hi
        generalize hq : (xs.val[i.val]'hi) = q at hidx hsz
        obtain ⟨v, me⟩ := q
        rw [hidx, Std.bind_ok]
        simp only [Std.uncurry_apply_pair]
        refine tot_bind (ih k me (by simp at hsz; omega)) (fun e => ?_)
        obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
        rw [hi1', Std.bind_ok]
        exact ihl e i1 trivial ei1
    rw [compiler.occ_c.eq_def]
    split
    · simp
    obtain ⟨b, hb, -⟩ := spec_ok_exists (mexpr_eq_spec x s)
    rw [hb, Std.bind_ok]
    have hn' : ∃ k', (if b = true then compiler.sat_inc k else ok k) = ok k' := by
      split
      · obtain ⟨k', hk', -⟩ := spec_ok_exists (sat_inc_spec k); exact ⟨k', hk'⟩
      · exact ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := hn'
    rw [hk', Std.bind_ok]
    cases x <;> simp only [msz] at hn
    all_goals first
      | exact hl _ _ (by omega)
      | exact hr _ _ (by omega)
      | exact ih _ _ (by omega)
      | exact tot_bind (ih _ _ (by omega)) (fun _ => ih _ _ (by omega))
      | exact tot_bind (ih _ _ (by omega)) (fun _ => tot_bind (ih _ _ (by omega))
          (fun _ => ih _ _ (by omega)))
      | simp

@[step] theorem occ_c_spec (s : types.MTypedExpr) (k : Usize) (x : types.MTypedExpr) :
    compiler.occ_c s k x ⦃ _ => True ⦄ :=
  occ_c_tot s (msz x + 1) k x (by omega)

@[step] theorem occ_ge2_spec (s m : types.MTypedExpr) : compiler.occ_ge2 s m ⦃ _ => True ⦄ := by
  unfold compiler.occ_ge2; tot2

theorem expr_mexpr_eq_tot (n : Nat) : ∀ (e : types.Expr) (m : types.MTypedExpr), msz m < n →
    compiler.expr_mexpr_eq e m ⦃ _ => True ⦄ := by
  induction n with
  | zero => intro e m h; omega
  | succ n ih =>
    intro e m hn
    have hl : ∀ (xs : alloc.vec.Vec types.Expr) (ys : alloc.vec.Vec types.MTypedExpr), mvsz ys < n + 1 →
        compiler.exprs_mexprs_eq xs ys ⦃ _ => True ⦄ := by
      intro xs ys hs
      rw [compiler.exprs_mexprs_eq.eq_1]
      exact vec_eq_tot xs ys compiler.expr_mexpr_eq (fun j hj hj' => ih _ _ (by
        have := mvsz_get ys j hj'; omega)) _ (fun i => by rw [compiler.exprs_mexprs_eq_loop.eq_1])
    have hr : ∀ (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Expr))
        (ys : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.MTypedExpr)), mavsz ys < n + 1 →
        compiler.attr_exprs_mexprs_eq xs ys ⦃ _ => True ⦄ := by
      intro xs ys hs
      rw [compiler.attr_exprs_mexprs_eq.eq_1]
      refine vec_eq_tot xs ys compiler.attr_expr_mexpr_eq (fun j hj hj' => ?_) _
        (fun i => by rw [compiler.attr_exprs_mexprs_eq_loop.eq_1])
      have := mavsz_get ys j hj'
      generalize xs.val[j] = p
      generalize ys.val[j] = q at this ⊢
      obtain ⟨pv, pe⟩ := p
      obtain ⟨qv, qe⟩ := q
      rw [compiler.attr_expr_mexpr_eq.eq_1]
      simp only [Std.uncurry_apply_pair]
      obtain ⟨c, hc, -⟩ := spec_ok_exists (bytes_eq_spec pv qv)
      simp only [hc, Std.bind_ok]
      cases c
      · simp
      · simp only [↓reduceIte]; exact ih pe qe (by simp at this; omega)
    rw [compiler.expr_mexpr_eq.eq_def]
    cases e <;> cases m <;> dsimp only <;> (try simp only [WP.spec_ok])
    all_goals simp only [msz] at hn
    all_goals first
      | exact hl _ _ (by omega)
      | exact hr _ _ (by omega)
      | tot2

@[step] theorem expr_mexpr_eq_spec (e : types.Expr) (m : types.MTypedExpr) :
    compiler.expr_mexpr_eq e m ⦃ _ => True ⦄ :=
  expr_mexpr_eq_tot (msz m + 1) e m (by omega)

theorem lookup_s_m_loop_tot (ctx : alloc.vec.Vec compiler.Shared) (m : types.MTypedExpr) (i : Usize) :
    compiler.lookup_s_m_loop ctx m i ⦃ _ => True ⦄ := by
  loop_tot ctx i compiler.lookup_s_m_loop.eq_1

@[step] theorem lookup_s_m_spec (ctx : alloc.vec.Vec compiler.Shared) (m : types.MTypedExpr) :
    compiler.lookup_s_m ctx m ⦃ _ => True ⦄ := by
  unfold compiler.lookup_s_m; exact lookup_s_m_loop_tot ctx m 0#usize

@[step] theorem lookup_m_spec (ctx : alloc.vec.Vec compiler.Shared) (m : types.MTypedExpr) :
    compiler.lookup_m ctx m ⦃ _ => True ⦄ := by
  unfold compiler.lookup_m
  dsimp only
  split
  · simp
  · exact lookup_s_m_spec ctx m

theorem left_at_tot (n : Nat) : ∀ (m : types.MTypedExpr) (k : Usize), msz m < n →
    compiler.left_at m k ⦃ _ => True ⦄ := by
  induction n with
  | zero => intro m k h; omega
  | succ n ih =>
    intro m k hn
    rw [compiler.left_at.eq_1]
    obtain ⟨o, ho, hlt⟩ := spec_ok_exists (left_child_spec m)
    rw [ho, Std.bind_ok]
    cases o with
    | none => simp
    | some a =>
      have := hlt a rfl
      dsimp only
      split
      · simp
      · rename_i hk
        have hk' : 0 < k.val := by
          rcases Nat.eq_zero_or_pos k.val with h | h
          · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hk
          · exact h
        obtain ⟨k1, hk1, -⟩ := spec_ok_exists (UScalar.sub_spec (x := k) (y := 1#usize) (by simp; omega))
        rw [hk1, Std.bind_ok]
        exact ih a k1 (by omega)

@[step] theorem left_at_spec (m : types.MTypedExpr) (k : Usize) : compiler.left_at m k ⦃ _ => True ⦄ :=
  left_at_tot (msz m + 1) m k (by omega)

theorem unshared_len_loop_tot (ctx : alloc.vec.Vec compiler.Shared) (m : types.MTypedExpr) (n : Usize) :
    ∀ i, compiler.unshared_len_loop ctx m n i ⦃ _ => True ⦄ := by
  intro i
  refine wloop n.val (fun (_ : Unit) i => compiler.unshared_len_loop ctx m n i) (fun _ _ => True)
    (fun _ i _ hi => ?_) (fun _ i _ hi ihl => ?_) () i trivial
  · rw [compiler.unshared_len_loop.eq_1]
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp [this]
  · rw [compiler.unshared_len_loop.eq_1]
    have hi1 : i < n := by rw [UScalar.lt_equiv]; omega
    simp only [hi1, ↓reduceIte]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (left_at_spec m i)
    rw [ho, Std.bind_ok]
    obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by have := n.hBounds; scalar_tac)
    cases o with
    | none => simp only [hi1', Std.bind_ok]; exact ihl () i1 trivial ei1
    | some s =>
      obtain ⟨o1, ho1, -⟩ := spec_ok_exists (lookup_s_m_spec ctx s)
      simp only [ho1, Std.bind_ok]
      cases o1 with
      | none => simp only [hi1', Std.bind_ok]; exact ihl () i1 trivial ei1
      | some _ => simp

@[step] theorem unshared_len_spec (ctx : alloc.vec.Vec compiler.Shared) (m : types.MTypedExpr) (n : Usize) :
    compiler.unshared_len ctx m n ⦃ _ => True ⦄ := by
  unfold compiler.unshared_len
  dsimp only
  split
  · simp
  · exact unshared_len_loop_tot ctx m n 0#usize

@[step] theorem rev_idx_spec (xs : alloc.vec.Vec Usize) : compiler.rev_idx xs ⦃ _ => True ⦄ := by
  unfold compiler.rev_idx
  have hx := vec_len_le xs
  have : ∀ m (out : alloc.vec.Vec Usize) (j : Usize), j.val = m → j.val ≤ xs.val.length →
      out.val.length + j.val = xs.val.length → compiler.rev_idx_loop xs out j ⦃ _ => True ⦄ := by
    intro m
    induction m with
    | zero =>
      intro out j hm hj ho
      rw [compiler.rev_idx_loop.eq_1]
      have : ¬ j > 0#usize := by simp [UScalar.lt_equiv]; omega
      simp [this]
    | succ m ih =>
      intro out j hm hj ho
      rw [compiler.rev_idx_loop.eq_1]
      have : j > 0#usize := by simp [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte]
      obtain ⟨j1, hj1, ej1⟩ := spec_ok_exists (UScalar.sub_spec (x := j) (y := 1#usize) (by simp; omega))
      rw [hj1, Std.bind_ok]
      simp at ej1
      rw [index_ok _ _ (by omega), Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out _ (by omega)
      rw [ho1, Std.bind_ok]
      exact ih o1 j1 (by omega) (by omega) (by rw [eo1]; simp; omega)
  exact this _ _ _ rfl (by simp [alloc.vec.Vec.len]) (by simp [alloc.vec.Vec.len])

end CedarcProofs
