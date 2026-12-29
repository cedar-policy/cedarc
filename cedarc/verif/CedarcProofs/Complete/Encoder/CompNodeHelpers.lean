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
import CedarcProofs.Complete.Encoder.CompBounded

/-!
# Completeness of the expression compiler: the helpers of the nodes and two Lean facts

The helpers of the nodes (`intern_lit`, `attr_hint`, `unary_instr`, `binary_instr`,
`ext_op_of`, the slots of the jumping code, `ctor_arg`, `fold_ctor`), and two facts about the
Lean compiler: the leftmost path of `m` has fewer nodes than the depth `mdepth m` of `m`, and
`compileAt` returns at least one instruction.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR

namespace CedarcProofs

theorem intern_lit_fwd {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    (hs : c'.lits.size < Usize.max) (l : cedarc_kernel.bytecode.Lit) :
    ∃ r, cedarc_kernel.compiler.intern_lit c l = ok r := by
  obtain ⟨r, hr⟩ := intern_lit_a_fwd (lits := c.lits) (lits' := c'.lits) hc hs l
  unfold cedarc_kernel.compiler.intern_lit_a at hr
  obtain ⟨p, hp, -⟩ := bind_eq_ok hr
  exact ⟨p, hp⟩

theorem compiler_find_field_loop_tot (fs : alloc.vec.Vec cedarc_kernel.types.Field)
    (a : alloc.vec.Vec Std.U8) (i : Usize) :
    cedarc_kernel.compiler.find_field_loop fs a i ⦃ _ => True ⦄ := by
  loop_tot fs i cedarc_kernel.compiler.find_field_loop.eq_1

@[step] theorem compiler_find_field_spec (fs : alloc.vec.Vec cedarc_kernel.types.Field)
    (a : alloc.vec.Vec Std.U8) : cedarc_kernel.compiler.find_field fs a ⦃ _ => True ⦄ := by
  unfold cedarc_kernel.compiler.find_field; exact compiler_find_field_loop_tot fs a 0#usize

theorem attr_hint_ex (e : cedarc_kernel.types.MTypedExpr) (a : alloc.vec.Vec Std.U8) :
    ∃ r, cedarc_kernel.compiler.attr_hint e a = ok r := by
  have h : cedarc_kernel.compiler.attr_hint e a ⦃ _ => True ⦄ := by
    unfold cedarc_kernel.compiler.attr_hint
    obtain ⟨xs, hxs, -⟩ := spec_ok_exists (anns_spec e)
    rw [hxs, Std.bind_ok]
    have hht : ∀ ty, cedarc_kernel.compiler.hint_of_type a ty ⦃ _ => True ⦄ := by
      intro ty; unfold cedarc_kernel.compiler.hint_of_type; cases ty <;> tot2
    have := vec_len_le xs
    refine wloop xs.val.length (fun (_ : Unit) i => cedarc_kernel.compiler.attr_hint_loop a xs i)
      (fun _ _ => True) (fun _ i _ hi => ?_) (fun _ i _ hi ih => ?_) () 0#usize trivial
    · rw [cedarc_kernel.compiler.attr_hint_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp [this]
    · rw [cedarc_kernel.compiler.attr_hint_loop.eq_1]
      have hi1 : i < alloc.vec.Vec.len xs := by rw [usize_lt_len]; omega
      simp only [hi1, ↓reduceIte]
      have hidx := index_ok xs i hi
      generalize (xs.val[i.val]'hi) = x at hidx
      rw [hidx, Std.bind_ok]
      obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by omega)
      cases x with
      | Dead => simp only [hi1', Std.bind_ok]; exact ih () i1 trivial ei1
      | Error => simp only [hi1', Std.bind_ok]; exact ih () i1 trivial ei1
      | Typed s => simp only [deref_bind]; exact hht _
  obtain ⟨r, hr, -⟩ := spec_ok_exists h
  exact ⟨r, hr⟩

theorem unary_instr_ex (op : cedarc_kernel.types.UnaryOp) :
    ∃ r, cedarc_kernel.compiler.unary_instr op = ok r := by
  unfold cedarc_kernel.compiler.unary_instr
  cases op <;> simp [clone_pattern_total, clone_name_total]

theorem binary_instr_ex (op : cedarc_kernel.types.BinaryOp) :
    ∃ r, cedarc_kernel.compiler.binary_instr op = ok r := by
  unfold cedarc_kernel.compiler.binary_instr
  cases op <;> simp

theorem one_ex (i : cedarc_kernel.bytecode.Instr) : ∃ r, cedarc_kernel.compiler.one i = ok r := by
  unfold cedarc_kernel.compiler.one
  obtain ⟨r, hr, -⟩ := push_ok (alloc.vec.Vec.new cedarc_kernel.bytecode.Instr) i (by
    simp; exact usize_max_gt_zero)
  exact ⟨r, hr⟩

theorem ext_op_of_ex (f : cedarc_kernel.types.ExtFun) (n : Usize) :
    ∃ r, cedarc_kernel.compiler.ext_op_of f n = ok r := by
  unfold cedarc_kernel.compiler.ext_op_of
  cases f <;> simp only
  all_goals first
    | exact ⟨_, rfl⟩
    | (obtain ⟨v, hv⟩ := one_ex (cedarc_kernel.bytecode.Instr.Ext _)
       exact ⟨_, by rw [hv, Std.bind_ok]⟩)

theorem jump_slot_ex (on : Bool) : ∃ r, cedarc_kernel.compiler.jump_slot on = ok r := by
  unfold cedarc_kernel.compiler.jump_slot; cases on <;> simp

theorem ins_slots_len {xs : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (h : cedarc_kernel.compiler.ins_slots xs = ok r) : r.val.length = xs.val.length := by
  rw [ins_slots_ok h]; simp

theorem value_slots_fwd (mi : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (on : Bool)
    (h : mi.val.length < Usize.max) : ∃ r, cedarc_kernel.compiler.value_slots mi on = ok r := by
  unfold cedarc_kernel.compiler.value_slots
  obtain ⟨o, ho⟩ := ins_slots_fwd mi
  obtain ⟨s, hs⟩ := jump_slot_ex on
  have hl := ins_slots_len ho
  obtain ⟨r, hr, -⟩ := push_ok o s (by omega)
  exact ⟨r, by simp only [ho, hs, Std.bind_ok, hr]⟩

theorem fill_len {l : Usize} {xs : alloc.vec.Vec cedarc_kernel.compiler.Slot} {r}
    (h : cedarc_kernel.compiler.fill l xs = ok r) : r.val.length = xs.val.length := by
  unfold cedarc_kernel.compiler.fill at h
  have : ∀ q (o : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (i : Usize) r, xs.val.length - i.val = q →
      i.val ≤ xs.val.length →
      cedarc_kernel.compiler.fill_loop l xs o i = ok r → r.val.length = o.val.length + (xs.val.length - i.val) := by
    intro q
    induction q with
    | zero =>
      intro o i r hq hi h
      rw [cedarc_kernel.compiler.fill_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk; omega
      · simp only [Result.ok.injEq] at h; subst h; omega
    | succ q ih =>
      intro o i r hq hi h
      rw [cedarc_kernel.compiler.fill_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨s, hs, h1⟩ := bind_eq_ok h
        obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        have ei1 := add1_eq_ok hi1
        have eo1 : o1.val.length = o.val.length + 1 := by
          cases s with
          | Ins x =>
            obtain ⟨x1, hx1, h4⟩ := bind_eq_ok ho1
            rw [push_eq_ok h4]; simp
          | Jf => rw [push_eq_ok ho1]; simp
          | Jt => rw [push_eq_ok ho1]; simp
        rw [ih o1 i1 r (by omega) (by omega) h3]; omega
      · rename_i hk; rw [usize_lt_len] at hk; omega
  have := this _ _ 0#usize r rfl (by simp) h
  simpa using this

theorem and_slots_fwd (on : Bool) (l : Usize) (ai bi : alloc.vec.Vec cedarc_kernel.compiler.Slot)
    (h : ai.val.length + bi.val.length ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.and_slots on l ai bi = ok r := by
  unfold cedarc_kernel.compiler.and_slots
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact push_slots_fwd ai bi h
  · simp only [↓reduceIte]
    obtain ⟨v, hv⟩ := fill_fwd l ai
    obtain ⟨v1, hv1⟩ := ins_slots_fwd v
    have e1 := fill_len hv
    have e2 := ins_slots_len hv1
    obtain ⟨r, hr⟩ := push_slots_fwd v1 bi (by omega)
    exact ⟨r, by simp only [hv, hv1, Std.bind_ok, hr]⟩

theorem or_slots_fwd (on : Bool) (l : Usize) (ai bi : alloc.vec.Vec cedarc_kernel.compiler.Slot)
    (h : ai.val.length + bi.val.length ≤ Usize.max) :
    ∃ r, cedarc_kernel.compiler.or_slots on l ai bi = ok r := by
  unfold cedarc_kernel.compiler.or_slots
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨v, hv⟩ := fill_fwd l ai
    obtain ⟨v1, hv1⟩ := ins_slots_fwd v
    have e1 := fill_len hv
    have e2 := ins_slots_len hv1
    obtain ⟨r, hr⟩ := push_slots_fwd v1 bi (by omega)
    exact ⟨r, by simp only [hv, hv1, Std.bind_ok, hr]⟩
  · simp only [↓reduceIte]; exact push_slots_fwd ai bi h

/-- `ctor_arg args` returns the string of the argument list `[.lit (.string s) _]`. -/
theorem ctor_arg_fwd {args : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {args' : List Merged.MTypedExpr}
    (ha : List.Forall₂ RMExpr args.val args') {s' : String} {a'}
    (he : args' = [.lit (.string s') a']) :
    ∃ s, cedarc_kernel.compiler.ctor_arg args = ok (some s) ∧ RStr s s' := by
  subst he
  obtain ⟨x, hx, hn⟩ : ∃ x, args.val = [x] ∧ RMExpr x (.lit (.string s') a') := by
    match hv : args.val, ha with
    | [x], .cons hxx .nil => exact ⟨x, rfl, hxx⟩
  unfold cedarc_kernel.compiler.ctor_arg
  have h1 : alloc.vec.Vec.len args = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hx]
  simp only [h1, ↓reduceIte]
  rw [index_ok args 0#usize (by simp [hx]), Std.bind_ok]
  have e0 : args.val[(0#usize : Usize).val]'(by simp [hx]) = x := by simp [hx]
  rw [e0]
  cases x <;> simp only [RMExpr] at hn
  rename_i p a
  cases p <;> simp only [RPrim, false_and] at hn
  simp only [deref_bind]
  exact ⟨_, rfl, hn.1⟩

/-- `fold_ctor c f s` returns `Ok` when the Lean `ctorL` returns on the related arguments and the
    literal table has room for one more literal. -/
theorem fold_ctor_fwd {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    (hsz : c'.lits.size < Usize.max) (f : cedarc_kernel.types.ExtFun)
    {s : alloc.vec.Vec Std.U8} {s' : String} (hs : RStr s s')
    (hL : ∃ q, ctorL c' (absExtFun f) s' = .ok q) :
    ∃ r, cedarc_kernel.compiler.fold_ctor c f s = ok (.Ok r) := by
  obtain ⟨q, hq⟩ := hL
  have hv := rstr_entry hs
  have ho : (0#usize : Usize).val ≤ (alloc.vec.Vec.len s).val := by simp
  have hle : (alloc.vec.Vec.len s).val ≤ (alloc.vec.Vec.deref s).val.length := by
    simp [alloc.vec.Vec.len, alloc.vec.Vec.deref, Slice.from_val]
  unfold cedarc_kernel.compiler.fold_ctor
  cases f <;> simp only [absExtFun, ctorL] at hq <;> try (simp at hq; done)
  · cases hd : Ext.Decimal.parse s' with
    | none => rw [hd] at hq; simp [Compiler.foldParsed] at hq
    | some d =>
      obtain ⟨w, hw, -⟩ := decimal_parse_complete hv ho hle hd
      simp only [hw, Std.bind_ok, cedarc_kernel.compiler.fold_parsed]
      obtain ⟨v, hv1⟩ := one_ex (cedarc_kernel.bytecode.Instr.PushNum .Decimal w)
      rw [hv1, Std.bind_ok]; exact ⟨_, rfl⟩
  · cases hd : Ext.IPAddr.ip s' with
    | none => rw [hd] at hq; simp [Compiler.foldParsedIp] at hq
    | some d =>
      obtain ⟨w, hw, -⟩ := ip_complete hv ho hle hd
      simp only [hw, Std.bind_ok, cedarc_kernel.compiler.fold_parsed_ip]
      obtain ⟨⟨c1, k⟩, hk⟩ := intern_lit_fwd hc hsz (.Ip w)
      rw [hk, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      obtain ⟨v, hv1⟩ := one_ex (cedarc_kernel.bytecode.Instr.PushIp k)
      rw [hv1, Std.bind_ok]; exact ⟨_, rfl⟩
  · cases hd : Ext.Datetime.parse s' with
    | none => rw [hd] at hq; simp [Compiler.foldParsedDt] at hq
    | some d =>
      obtain ⟨w, hw, -⟩ := datetime_parse_complete hv ho hle hd
      simp only [hw, Std.bind_ok, cedarc_kernel.compiler.fold_parsed_dt]
      obtain ⟨v, hv1⟩ := one_ex (cedarc_kernel.bytecode.Instr.PushNum .Datetime w)
      rw [hv1, Std.bind_ok]; exact ⟨_, rfl⟩
  · cases hd : Ext.Datetime.Duration.parse s' with
    | none => rw [hd] at hq; simp [Compiler.foldParsedDur] at hq
    | some d =>
      obtain ⟨w, hw, -⟩ := duration_parse_complete hv ho hle hd
      simp only [hw, Std.bind_ok, cedarc_kernel.compiler.fold_parsed_dur]
      obtain ⟨v, hv1⟩ := one_ex (cedarc_kernel.bytecode.Instr.PushNum .Duration w)
      rw [hv1, Std.bind_ok]; exact ⟨_, rfl⟩

mutual
/-- Returns the depth of the merged expression `m`: `1` for a literal or a variable, and one more
    than the largest depth of a child for the other nodes. The annotations do not count. -/
def mdepth : Merged.MTypedExpr → Nat
  | .lit _ _ => 1
  | .var _ _ => 1
  | .ite a b c _ => 1 + max (mdepth a) (max (mdepth b) (mdepth c))
  | .and a b _ => 1 + max (mdepth a) (mdepth b)
  | .or a b _ => 1 + max (mdepth a) (mdepth b)
  | .binaryApp _ a b _ => 1 + max (mdepth a) (mdepth b)
  | .unaryApp _ a _ => 1 + mdepth a
  | .getAttr a _ _ => 1 + mdepth a
  | .hasAttr a _ _ => 1 + mdepth a
  | .extHasAttr a _ _ _ => 1 + mdepth a
  | .set ls _ => 1 + mdepthL ls
  | .call _ ls _ => 1 + mdepthL ls
  | .record ls _ => 1 + mdepthR ls

/-- Returns the largest depth of the expressions of `l`, `0` if `l` is empty. -/
def mdepthL : List Merged.MTypedExpr → Nat
  | [] => 0
  | a :: l => max (mdepth a) (mdepthL l)

/-- Returns the largest depth of the expressions of the fields `l`, `0` if `l` is empty. -/
def mdepthR : List (Attr × Merged.MTypedExpr) → Nat
  | [] => 0
  | (_, a) :: l => max (mdepth a) (mdepthR l)
end

theorem mdepthL_mem : ∀ {l : List Merged.MTypedExpr} {x : Merged.MTypedExpr}, x ∈ l → mdepth x ≤ mdepthL l
  | _ :: _, _, .head _ => by simp only [mdepthL]; omega
  | _ :: _, _, .tail _ h => by have := mdepthL_mem h; simp only [mdepthL]; omega

theorem mdepthR_mem : ∀ {l : List (Attr × Merged.MTypedExpr)} {x : Attr × Merged.MTypedExpr}, x ∈ l →
    mdepth x.2 ≤ mdepthR l
  | (_, _) :: _, _, .head _ => by simp only [mdepthR]; omega
  | (_, _) :: _, _, .tail _ h => by have := mdepthR_mem h; simp only [mdepthR]; omega

/-- Every node of the leftmost path of `m` is less deep than `m`. -/
theorem leftPath_mdepth : ∀ {m s : Merged.MTypedExpr}, s ∈ Compiler.leftPath m → mdepth s < mdepth m
  | .ite a _ _ _, s, h | .and a _ _, s, h | .or a _ _, s, h | .unaryApp _ a _, s, h
  | .binaryApp _ a _ _, s, h | .getAttr a _ _, s, h | .hasAttr a _ _, s, h
  | .extHasAttr a _ _ _, s, h => by
    simp only [Compiler.leftPath, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [mdepth]; omega
    · have := leftPath_mdepth h; simp only [mdepth]; omega
  | .set (a :: l) _, s, h | .call _ (a :: l) _, s, h => by
    simp only [Compiler.leftPath, List.mem_cons] at h
    have ha : mdepth a ≤ mdepthL (a :: l) := mdepthL_mem (List.mem_cons_self)
    rcases h with rfl | h
    · simp only [mdepth]; omega
    · have := leftPath_mdepth h; simp only [mdepth]; omega
  | .record ((k, a) :: l) _, s, h => by
    simp only [Compiler.leftPath, List.mem_cons] at h
    have ha : mdepth a ≤ mdepthR ((k, a) :: l) := mdepthR_mem (x := (k, a)) (List.mem_cons_self)
    rcases h with rfl | h
    · simp only [mdepth]; omega
    · have := leftPath_mdepth h; simp only [mdepth]; omega
  | .lit _ _, s, h | .var _ _, s, h | .set [] _, s, h | .call _ [] _, s, h | .record [] _, s, h => by
    simp [Compiler.leftPath] at h

/-- The leftmost path of `m` has fewer nodes than the depth of `m`. -/
theorem leftPath_len_le_mdepth : ∀ (n : Nat) (m : Merged.MTypedExpr), mdepth m = n →
    (Compiler.leftPath m).length < mdepth m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn
    have key : ∀ a, (Compiler.leftPath m) = a :: Compiler.leftPath a → (Compiler.leftPath m).length < mdepth m := by
      intro a ha
      have hlt : mdepth a < mdepth m := leftPath_mdepth (by rw [ha]; exact List.mem_cons_self)
      have := ih (mdepth a) (by omega) a rfl
      rw [ha, List.length_cons]; omega
    cases m with
    | set xs _ => cases xs with
      | nil => simp [Compiler.leftPath, mdepth]
      | cons a _ => exact key a (by simp [Compiler.leftPath])
    | call f xs _ => cases xs with
      | nil => simp [Compiler.leftPath, mdepth]
      | cons a _ => exact key a (by simp [Compiler.leftPath])
    | record axs _ => cases axs with
      | nil => simp [Compiler.leftPath, mdepth]
      | cons p _ => obtain ⟨_, a⟩ := p; exact key a (by simp [Compiler.leftPath])
    | lit _ _ => simp [Compiler.leftPath, mdepth]
    | var _ _ => simp [Compiler.leftPath, mdepth]
    | _ => exact key _ (by simp only [Compiler.leftPath]; rfl)

end CedarcProofs
