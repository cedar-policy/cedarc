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

import KernelProofs.SliceAbs
import KernelProofs.Fuse
import KernelProofs.JmpAct
import KernelProofs.Authz

/-!
# Slicing: what the kernel's passes return

Design `docs/SLICING_DESIGN.md` §7.3, `SliceRust`. The statements are about a run
of `slice::slice_program` that returned `Ok`: they are partial-correctness facts (`PS`), derived
from the extracted code, not from the Verus postconditions (which Lean does not see).

* `PS x P`: if `x` returns, its value satisfies `P`.
* `marks s n`: the marked positions below `n` of the Boolean vector `s`, in order; `cnt s k` the
  number of them below `k`. `prefix_counts` returns `cnt`, `keep_policies` returns `marks`.
* `RwAt`: instruction `i` after pass 1 is the instruction of the input, or the rewrite of a window,
  of an `in` window (`InWinOK`, only with `pin.hier`), or of a table jump on a fixed variable.
* `PinOK`: what `check_pin` checked of the pinned addresses of a variable: each is a UID of the
  request segment, and `uid_eq` finds no two equal.
* `retR`: the instruction with its jump targets mapped through `newpc` and its slot through `rank`,
  as `retarget` writes it.
* `SliceFacts`: what `slice_program` returned, in these terms.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs.SliceRust

open KernelProofs

/-! ### Partial correctness -/

/-- If `x` returns a value, the value satisfies `P`. -/
def PS {α : Type} (x : Std.Result α) (P : α → Prop) : Prop := ∀ y, x = ok y → P y

theorem PS.ok' {α : Type} {y : α} {P : α → Prop} (h : P y) : PS (ok y) P := by
  intro z hz; cases ok_inj hz; exact h

theorem PS.bind {α β : Type} {x : Std.Result α} {f : α → Std.Result β} {Q : β → Prop}
    (h : ∀ y, x = ok y → PS (f y) Q) : PS (Std.bind x f) Q := by
  intro z hz
  obtain ⟨a, ha, hf⟩ := bind_eq_ok.1 hz
  exact h a ha z hf

theorem PS.of_spec {α : Type} {x : Std.Result α} {P : α → Prop} (h : x ⦃ P ⦄) : PS x P :=
  fun _ hy => ok_of_spec h hy

theorem PS.mono {α : Type} {x : Std.Result α} {P Q : α → Prop} (h : PS x P) (hq : ∀ y, P y → Q y) :
    PS x Q := fun y hy => hq y (h y hy)

theorem PS.fail' {α : Type} {e : Std.Error} {P : α → Prop} : PS (fail e : Std.Result α) P := by
  intro y hy; simp at hy

theorem ps_index {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) :
    PS (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i)
      (fun x => i.val < v.length ∧ x = v.val[i.val]!) := by
  intro y hy
  rw [alloc.vec.Vec.index_slice_index] at hy
  simp only [alloc.vec.Vec.index_usize] at hy
  split at hy
  · simp at hy
  · rename_i x hx
    cases ok_inj hy
    have hlt : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hx).1
    refine ⟨hlt, ?_⟩
    rw [getElem!_pos v.val i.val hlt]
    exact ((List.getElem?_eq_some_iff.mp hx).2).symm

theorem ps_index_mut {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) :
    PS (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i)
      (fun r => i.val < v.length ∧ r.1 = v.val[i.val]! ∧ r.2 = v.set i) := by
  intro y hy
  rw [alloc.vec.Vec.index_mut_slice_index] at hy
  simp only [alloc.vec.Vec.index_mut_usize] at hy
  obtain ⟨x, hx, h2⟩ := bind_eq_ok.1 hy
  cases ok_inj h2
  have h := ps_index v i
  rw [alloc.vec.Vec.index_slice_index] at h
  obtain ⟨h1, h3⟩ := h x hx
  exact ⟨h1, h3, rfl⟩

theorem ps_push {α : Type} (v : alloc.vec.Vec α) (x : α) :
    PS (alloc.vec.Vec.push v x) (fun v1 => v1.val = v.val ++ [x]) := by
  intro y hy
  unfold alloc.vec.Vec.push at hy
  simp only at hy
  split at hy
  · cases ok_inj hy; simp
  · simp at hy

theorem ps_add {ty} (a b : UScalar ty) : PS (a + b) (fun c => c.val = a.val + b.val) :=
  fun _ h => add_ok h

theorem ps_sub {ty} (a b : UScalar ty) : PS (a - b) (fun c => c.val = a.val - b.val ∧ b.val ≤ a.val) :=
  fun _ h => sub_ok h

/-! ### Pass 1: the rewrite -/

instance : Inhabited prog.Op := ⟨.Halt⟩

/-- `fixed_var`. -/
def fixedB (fx : slice.SliceFix) : prog.Var → Bool
  | .Principal => fx.principal
  | .Action => fx.action
  | .Resource => fx.resource
  | .Context => false

/-- `var_addr`. -/
def varAddr (vars : exec.Vars) : prog.Var → Std.U32
  | .Principal => vars.principal
  | .Action => vars.action
  | .Resource => vars.resource
  | .Context => vars.context

theorem fixed_var_eq (fx : slice.SliceFix) (v : prog.Var) : slice.fixed_var fx v = ok (fixedB fx v) := by
  cases v <;> rfl

theorem var_addr_eq (vars : exec.Vars) (v : prog.Var) : slice.var_addr vars v = ok (varAddr vars v) := by
  cases v <;> rfl

/-- The window `a; b; c; d` that `window_at` rewrites to a jump to `t`. -/
def WindowOK (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars) (fx : slice.SliceFix)
    (a b c d : prog.Op) (t : Std.U32) : Prop :=
  ∃ v r, a = .LoadVar v ∧ fixedB fx v = true ∧ b = .PushRef mem.TAG_UID r ∧ c = .Eq ∧
    d = .JmpFalse t ∧ ∃ c1 c2, exec.cref mem.TAG_UID (varAddr vars0 v) = ok c1 ∧
      exec.cref mem.TAG_UID r = ok c2 ∧
      exec.cell_eq (alloc.vec.Vec.new Std.U8) rq0 lits (alloc.vec.Vec.new Std.U8) c1 c2 = ok false

theorem window_at_ps (a b c d : prog.Op) (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars)
    (fx : slice.SliceFix) :
    PS (slice.window_at a b c d lits rq0 vars0 fx)
      (fun w => ∀ t, w = some t → WindowOK lits rq0 vars0 fx a b c d t) := by
  intro w hw t ht
  subst ht
  unfold slice.window_at at hw
  split at hw
  all_goals try (simp at hw; done)
  rename_i v
  split at hw
  all_goals try (simp at hw; done)
  rename_i tag r
  split at hw
  all_goals try (simp at hw; done)
  split at hw
  all_goals try (simp at hw; done)
  rename_i t'
  rw [fixed_var_eq] at hw
  simp only [bind_ok] at hw
  split at hw
  · rename_i hfx
    split at hw
    · rename_i htag
      rw [var_addr_eq] at hw
      simp only [bind_ok] at hw
      obtain ⟨c1, h1, hw⟩ := bind_eq_ok.1 hw
      obtain ⟨c2, h2, hw⟩ := bind_eq_ok.1 hw
      obtain ⟨sm, h3, hw⟩ := bind_eq_ok.1 hw
      cases sm
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
        have := ok_inj hw
        cases this
        exact ⟨v, r, rfl, hfx, by rw [htag], rfl, rfl, c1, c2, h1, h2, h3⟩
      · simp at hw
    · simp at hw
  · simp at hw

/-- The jump target that `table_target` returns for the table jump `op`. -/
def TableOK (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars) (fx : slice.SliceFix)
    (op : prog.Op) (t : Std.U32) : Prop :=
  (∃ tbl d, op = .JmpAct tbl d ∧ fx.action = true ∧
    exec.jmp_act (alloc.vec.Vec.new Std.U8) rq0 lits (alloc.vec.Vec.new Std.U8) vars0.action tbl d
      = ok t) ∨
  (∃ v tbl d, op = .JmpUid v tbl d ∧ fixedB fx v = true ∧
    exec.jmp_uid (alloc.vec.Vec.new Std.U8) rq0 lits (alloc.vec.Vec.new Std.U8) vars0 v tbl d = ok t)

theorem table_target_ps (op : prog.Op) (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars)
    (fx : slice.SliceFix) :
    PS (slice.table_target op lits rq0 vars0 fx)
      (fun w => ∀ t, w = some t → TableOK lits rq0 vars0 fx op t) := by
  intro w hw t ht
  subst ht
  unfold slice.table_target at hw
  split at hw
  all_goals try (simp at hw; done)
  · rename_i tbl d
    split at hw
    · rename_i ha
      obtain ⟨i, h1, hw⟩ := bind_eq_ok.1 hw
      cases ok_inj hw
      exact .inl ⟨tbl, d, rfl, ha, h1⟩
    · simp at hw
  · rename_i v tbl d
    rw [fixed_var_eq] at hw
    simp only [bind_ok] at hw
    split at hw
    · rename_i hv
      obtain ⟨i, h1, hw⟩ := bind_eq_ok.1 hw
      cases ok_inj hw
      exact .inr ⟨v, tbl, d, rfl, hv, h1⟩
    · simp at hw

/-! ### The `in` windows -/

/-- `pin_of`. -/
def pinL (pin : slice.Pin) : prog.Var → alloc.vec.Vec Std.U32
  | .Principal => pin.principal
  | .Action => pin.action
  | .Resource => pin.resource
  | .Context => pin.principal

theorem pin_of_eq (pin : slice.Pin) (v : prog.Var) : slice.pin_of pin v = ok (pinL pin v) := by
  cases v <;> rfl

/-- `cell_eq` found the UID at `x` of `rq0` and the UID at `g` (of `lits`) different. -/
def CellNe (lits rq0 : alloc.vec.Vec Std.U8) (x g : Std.U32) : Prop :=
  ∃ c1 c2, exec.cref mem.TAG_UID x = ok c1 ∧ exec.cref mem.TAG_UID g = ok c2 ∧
    exec.cell_eq (alloc.vec.Vec.new Std.U8) rq0 lits (alloc.vec.Vec.new Std.U8) c1 c2 = ok false

/-- `may_hold` returned false: the UID at `g` is not the one at `u`, nor one at the addresses
    `pins`. -/
def NotHeld (lits rq0 : alloc.vec.Vec Std.U8) (u : Std.U32) (pins : alloc.vec.Vec Std.U32)
    (g : Std.U32) : Prop :=
  CellNe lits rq0 u g ∧ ∀ k < pins.length, CellNe lits rq0 pins.val[k]! g

theorem may_hold_loop_ps (rq0 lits : alloc.vec.Vec Std.U8) (pins : alloc.vec.Vec Std.U32)
    (g : Std.U32) :
    ∀ i r, slice.may_hold_loop rq0 lits pins g (alloc.vec.Vec.new Std.U8) i = ok r → r = false →
      ∀ k, i.val ≤ k → k < pins.length → CellNe lits rq0 pins.val[k]! g := by
  refine slice.may_hold_loop.fixpoint_induct rq0 lits pins g (alloc.vec.Vec.new Std.U8)
    (fun f => ∀ i r, f i = ok r → r = false →
      ∀ k, i.val ≤ k → k < pins.length → CellNe lits rq0 pins.val[k]! g)
    (adm_fun _) ?_
  intro f ih i r hr hrf k hik hk
  beta_reduce at hr
  try dsimp only at hr
  split at hr
  case isFalse hge => exfalso; scalar_tac
  obtain ⟨x, hx, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨c1, hc1, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨c2, hc2, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨-, rfl⟩ := ps_index _ _ x hx
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨i1, hi1, hr⟩ := bind_eq_ok.1 hr
    have e1 := add_ok hi1
    rcases Nat.eq_or_lt_of_le hik with h | h
    · subst h; exact ⟨c1, c2, hc1, hc2, hb⟩
    · exact ih i1 r hr hrf k (by simp at e1; omega) hk
  · simp only [↓reduceIte] at hr; cases ok_inj hr; simp at hrf

theorem may_hold_ps (rq0 lits : alloc.vec.Vec Std.U8) (u : Std.U32) (pins : alloc.vec.Vec Std.U32)
    (g : Std.U32) :
    PS (slice.may_hold rq0 lits u pins g) (fun b => b = false → NotHeld lits rq0 u pins g) := by
  intro r hr hrf
  unfold slice.may_hold at hr
  obtain ⟨c1, hc1, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨c2, hc2, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr
    exact ⟨⟨c1, c2, hc1, hc2, hb⟩, fun k hk => may_hold_loop_ps rq0 lits pins g _ r hr hrf k
      (by simp) hk⟩
  · simp only [↓reduceIte] at hr; cases ok_inj hr; simp at hrf

/-- The facts `ref_run` keeps about the first `j` instructions from `s`. -/
def RunPre (lits rq0 : alloc.vec.Vec Std.U8) (u : Std.U32) (pins : alloc.vec.Vec Std.U32)
    (ops : alloc.vec.Vec prog.Op) (s : Std.Usize) (j : Std.Usize) (out : Bool) : Prop :=
  s.val + j.val ≤ ops.length ∧ ∀ k < j.val, ∃ g, ops.val[s.val + k]! = .PushRef mem.TAG_UID g ∧
    (out = true → NotHeld lits rq0 u pins g)

theorem ref_run_loop_ps (ops : alloc.vec.Vec prog.Op) (s : Std.Usize) (lits rq0 : alloc.vec.Vec Std.U8)
    (u : Std.U32) (pins : alloc.vec.Vec Std.U32) (n : Std.Usize) (hn : n.val = ops.length) :
    ∀ j out go r, slice.ref_run_loop ops s lits rq0 u pins n j out go = ok r →
      RunPre lits rq0 u pins ops s j out → RunPre lits rq0 u pins ops s r.1 r.2 := by
  refine slice.ref_run_loop.fixpoint_induct ops s lits rq0 u pins n
    (fun f => ∀ j out go r, f j out go = ok r →
      RunPre lits rq0 u pins ops s j out → RunPre lits rq0 u pins ops s r.1 r.2)
    (adm3 _) ?_
  intro f ih j out go r hr hpre
  beta_reduce at hr
  split at hr
  case isFalse => cases ok_inj hr; exact hpre
  obtain ⟨i, hi, hr⟩ := bind_eq_ok.1 hr
  have ei := add_ok hi
  split at hr
  case isFalse => cases ok_inj hr; exact hpre
  rename_i hlt
  obtain ⟨o, ho, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨-, rfl⟩ := ps_index _ _ o ho
  split at hr
  all_goals try (exact ih _ _ _ _ hr hpre)
  rename_i tag g hop
  split at hr
  case isFalse => exact ih _ _ _ _ hr hpre
  rename_i htag
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨out1, hout1, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨j1, hj1, hr⟩ := bind_eq_ok.1 hr
  have ej1 := add_ok hj1
  have hmh := may_hold_ps rq0 lits u pins g b hb
  have hlt' : i.val < ops.val.length := by have := hn; scalar_tac
  refine ih _ _ _ _ hr ⟨by simp only [alloc.vec.Vec.length]; simp at ej1; omega, fun k hk => ?_⟩
  have hk' : k < j.val ∨ k = j.val := by simp at ej1; omega
  have hout : out1 = true → out = true ∧ b = false := by
    intro h1; cases b <;> simp_all
  rcases hk' with hk' | rfl
  · obtain ⟨g', h1, h2⟩ := hpre.2 k hk'
    exact ⟨g', h1, fun h => h2 (hout h).1⟩
  · refine ⟨g, ?_, fun h => hmh (hout h).2⟩
    rename_i hop'
    subst htag
    first
      | (rw [← ei]; exact hop)
      | (rw [← ei]; exact hop')
      | (rw [← ei]; exact hop.symm)
      | (rw [← ei]; exact hop'.symm)

theorem ref_run_ps (ops : alloc.vec.Vec prog.Op) (s : Std.Usize) (lits rq0 : alloc.vec.Vec Std.U8)
    (u : Std.U32) (pins : alloc.vec.Vec Std.U32) (hs : s.val ≤ ops.length) :
    PS (slice.ref_run ops s lits rq0 u pins) (fun r => RunPre lits rq0 u pins ops s r.1 r.2) := by
  intro r hr
  unfold slice.ref_run at hr
  exact ref_run_loop_ps ops s lits rq0 u pins _ (by simp) _ _ _ r hr ⟨by simpa using hs, by simp⟩

/-- The `in` window at `i` that `in_window_at` rewrites to a jump to `t`: `ldvar_ v` with `v`
    fixed, `n ≥ 1` pushes of UIDs none of which `may_hold` finds held, then `in; jmpfal t` (with
    `n = 1`) or `mkset n; in; jmpfal t`, with the hierarchy pinned. -/
def InWinOK (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars) (pin : slice.Pin)
    (fx : slice.SliceFix) (ops : List prog.Op) (i : Nat) (t : Std.U32) : Prop :=
  pin.hier = true ∧ ∃ v n, ops[i]! = .LoadVar v ∧ fixedB fx v = true ∧ 1 ≤ n ∧
    (∀ k < n, ∃ g, ops[i + 1 + k]! = .PushRef mem.TAG_UID g ∧
      NotHeld lits rq0 (varAddr vars0 v) (pinL pin v) g) ∧
    ((n = 1 ∧ i + 3 < ops.length ∧ ops[i + 2]! = .In ∧ ops[i + 3]! = .JmpFalse t) ∨
     (i + n + 3 < ops.length ∧ (∃ m : Std.U32, ops[i + n + 1]! = .MkSet m ∧ m.val = n) ∧
      ops[i + n + 2]! = .In ∧ ops[i + n + 3]! = .JmpFalse t))

theorem usize_gt2 {a : Std.Usize} (h : a > 2#usize) : 2 < a.val := by scalar_tac

set_option maxHeartbeats 1000000 in
theorem in_window_at_ps (ops : alloc.vec.Vec prog.Op) (pc : Std.Usize) (lits rq0 : alloc.vec.Vec Std.U8)
    (vars0 : exec.Vars) (pin : slice.Pin) (fx : slice.SliceFix) :
    PS (slice.in_window_at ops pc lits rq0 vars0 pin fx)
      (fun w => ∀ t, w = some t → InWinOK lits rq0 vars0 pin fx ops.val pc.val t) := by
  intro w hw t ht
  subst ht
  unfold slice.in_window_at at hw
  split at hw
  case isFalse => simp at hw
  rename_i hhier
  obtain ⟨o, ho, hw⟩ := bind_eq_ok.1 hw
  obtain ⟨hpc, rfl⟩ := ps_index _ _ o ho
  split at hw
  all_goals try (simp at hw; done)
  rename_i v hv
  rw [fixed_var_eq] at hw
  simp only [bind_ok] at hw
  split at hw
  case isFalse => simp at hw
  rename_i hfx
  rw [var_addr_eq, pin_of_eq] at hw
  simp only [bind_ok] at hw
  obtain ⟨i, hi, hw⟩ := bind_eq_ok.1 hw
  have ei : i.val = pc.val + 1 := by have := add_ok hi; simpa using this
  have hpcL : pc.val < ops.val.length := hpc
  obtain ⟨jo, hr, hw⟩ := bind_eq_ok.1 hw
  have hrun := ref_run_ps ops i lits rq0 (varAddr vars0 v) (pinL pin v)
    (by show i.val ≤ ops.val.length; omega) _ hr
  obtain ⟨j, out⟩ := jo
  simp only at hrun
  change (if out = true then _ else _) = _ at hw
  split at hw
  case isFalse => simp at hw
  rename_i hout
  split at hw
  case isTrue => simp at hw
  rename_i hj0
  have hj1 : 1 ≤ j.val := by
    have : j.val ≠ 0 := fun h => hj0 (UScalar.eq_of_val_eq (by simp [h]))
    omega
  obtain ⟨p, hp, hw⟩ := bind_eq_ok.1 hw
  have ep : p.val = pc.val + 1 + j.val := by have := add_ok hp; omega
  obtain ⟨i1, hi1, hw⟩ := bind_eq_ok.1 hw
  obtain ⟨ei1, hle⟩ := sub_ok hi1
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ei1 hle
  split at hw
  case isTrue => simp at hw
  rename_i h2
  have h2' : 2 ≤ i1.val := by
    have : ¬ i1.val < 2 := fun h => h2 (by scalar_tac)
    omega
  have hpush : ∀ k < j.val, ∃ g, ops.val[pc.val + 1 + k]! = .PushRef mem.TAG_UID g ∧
      NotHeld lits rq0 (varAddr vars0 v) (pinL pin v) g := by
    intro k hk
    obtain ⟨g, h1, h3⟩ := hrun.2 k hk
    exact ⟨g, by rw [← h1, ei], h3 hout⟩
  obtain ⟨o1, ho1, hw⟩ := bind_eq_ok.1 hw
  obtain ⟨-, rfl⟩ := ps_index _ _ o1 ho1
  split at hw
  all_goals try (simp at hw; done)
  · -- `in`
    rename_i hin
    split at hw
    case isFalse => simp at hw
    rename_i hj
    have hj' : j.val = 1 := by rw [hj]; rfl
    obtain ⟨i2, hi2, hw⟩ := bind_eq_ok.1 hw
    have ei2 : i2.val = p.val + 1 := by have := add_ok hi2; simpa using this
    obtain ⟨o2, ho2, hw⟩ := bind_eq_ok.1 hw
    obtain ⟨-, rfl⟩ := ps_index _ _ o2 ho2
    split at hw
    all_goals try (simp at hw; done)
    rename_i t' hjf
    cases ok_inj hw
    refine ⟨hhier, v, j.val, hv, hfx, hj1, hpush, .inl ⟨hj', by omega, ?_, ?_⟩⟩
    · rw [show pc.val + 2 = p.val by omega]; exact hin
    · rw [show pc.val + 3 = i2.val by omega]; exact hjf
  · -- `mkset m`
    rename_i m hmk
    obtain ⟨i2, hi2, hw⟩ := bind_eq_ok.1 hw
    have ei2 : i2.val = m.val := by rw [(ok_inj hi2).symm]; simp
    split at hw
    case isFalse => simp at hw
    rename_i hmj
    split at hw
    case isFalse => simp at hw
    rename_i h3
    have h3' : 2 < i1.val := usize_gt2 h3
    obtain ⟨i3, hi3, hw⟩ := bind_eq_ok.1 hw
    have ei3 : i3.val = p.val + 1 := by have := add_ok hi3; simpa using this
    obtain ⟨o2, ho2, hw⟩ := bind_eq_ok.1 hw
    obtain ⟨-, rfl⟩ := ps_index _ _ o2 ho2
    split at hw
    all_goals try (simp at hw; done)
    rename_i hin
    obtain ⟨i4, hi4, hw⟩ := bind_eq_ok.1 hw
    have ei4 : i4.val = p.val + 2 := by have := add_ok hi4; simpa using this
    obtain ⟨o3, ho3, hw⟩ := bind_eq_ok.1 hw
    obtain ⟨-, rfl⟩ := ps_index _ _ o3 ho3
    split at hw
    all_goals try (simp at hw; done)
    rename_i t' hjf
    cases ok_inj hw
    have hmj' : m.val = j.val := by rw [← ei2, hmj]
    refine ⟨hhier, v, j.val, hv, hfx, hj1, hpush, .inr ⟨by omega, ⟨m, ?_, hmj'⟩, ?_, ?_⟩⟩
    · rw [show pc.val + j.val + 1 = p.val by omega]; exact hmk
    · rw [show pc.val + j.val + 2 = i3.val by omega]; exact hin
    · rw [show pc.val + j.val + 3 = i4.val by omega]; exact hjf

/-- `InWinOK` reads the instructions from `i` on only. -/
theorem InWinOK.congr {lits rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {pin : slice.Pin}
    {fx : slice.SliceFix} {ops ops0 : List prog.Op} {i : Nat} {t : Std.U32}
    (h : InWinOK lits rq0 vars0 pin fx ops i t) (hl : ops.length = ops0.length)
    (hg : ∀ k, i ≤ k → ops[k]! = ops0[k]!) : InWinOK lits rq0 vars0 pin fx ops0 i t := by
  obtain ⟨hh, v, n, h0, hfx, hn, hp, hs⟩ := h
  refine ⟨hh, v, n, by rw [← hg i (le_refl _)]; exact h0, hfx, hn, fun k hk => ?_, ?_⟩
  · obtain ⟨g, h1, h2⟩ := hp k hk
    exact ⟨g, by rw [← hg _ (by omega)]; exact h1, h2⟩
  · rcases hs with ⟨a, b, c, d⟩ | ⟨a, ⟨m, b, b'⟩, c, d⟩
    · exact .inl ⟨a, by rw [← hl]; exact b, by rw [← hg _ (by omega)]; exact c,
        by rw [← hg _ (by omega)]; exact d⟩
    · exact .inr ⟨by rw [← hl]; exact a, ⟨m, by rw [← hg _ (by omega)]; exact b, b'⟩,
        by rw [← hg _ (by omega)]; exact c, by rw [← hg _ (by omega)]; exact d⟩

theorem skip_pair_ps (pc : Std.Usize) :
    PS (slice.skip_pair pc) (fun r => ∀ u, r = some u → u.val = pc.val + 2) := by
  unfold slice.skip_pair
  apply PS.bind; intro i hi
  have hiv : i.val = 2^32 - 1 := by
    simp only [lift] at hi
    rw [← ok_inj hi, U32.cast_Usize_val_eq]; rfl
  apply PS.bind; intro i1 hi1
  obtain ⟨h1, h2⟩ := ps_sub _ _ i1 hi1
  split
  · rename_i hle
    apply PS.bind; intro i2 hi2
    have e2 := add_ok hi2
    apply PS.bind; intro i3 hi3
    apply PS.ok'
    intro u hu
    cases hu
    simp only [lift] at hi3
    rw [← ok_inj hi3, Authz.cast_u32_eq i2 (by scalar_tac)]
    simp only [UScalar.val, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by scalar_tac)).trans (by simpa using e2)
  · exact PS.ok' (fun u h => by cases h)

/-- The pair `ops0[i]; ops0[i + 1]` is `pshbool c; jmpfal t'` or `pshbool c; jmptru t'`, and `t` is
    where it goes on: `t'` if the branch is taken for `c`, otherwise `i + 2`. -/
def FoldOK (ops0 : List prog.Op) (i : Nat) (t : Std.U32) : Prop :=
  i + 1 < ops0.length ∧ ∃ c, ops0[i]! = .PushBool c ∧
    ((∃ t', ops0[i + 1]! = .JmpFalse t' ∧ t.val = if c then i + 2 else t'.val) ∨
     (∃ t', ops0[i + 1]! = .JmpTrue t' ∧ t.val = if c then t'.val else i + 2))

theorem fold_at_ps (a b : prog.Op) (pc : Std.Usize) :
    PS (slice.fold_at a b pc) (fun r => ∀ u, r = some u → ∃ c, a = .PushBool c ∧
      ((∃ t', b = .JmpFalse t' ∧ u.val = if c then pc.val + 2 else t'.val) ∨
       (∃ t', b = .JmpTrue t' ∧ u.val = if c then t'.val else pc.val + 2))) := by
  unfold slice.fold_at
  cases a <;> (try exact PS.ok' (fun u h => by cases h))
  rename_i c
  cases b <;> (try exact PS.ok' (fun u h => by cases h))
  · rename_i t
    cases c
    · exact PS.ok' (fun u h => by cases h; exact ⟨false, rfl, .inl ⟨t, rfl, rfl⟩⟩)
    · exact PS.mono (skip_pair_ps pc) (fun r h u hu => ⟨true, rfl, .inl ⟨t, rfl, by simp [h u hu]⟩⟩)
  · rename_i t
    cases c
    · exact PS.mono (skip_pair_ps pc) (fun r h u hu => ⟨false, rfl, .inr ⟨t, rfl, by simp [h u hu]⟩⟩)
    · exact PS.ok' (fun u h => by cases h; exact ⟨true, rfl, .inr ⟨t, rfl, rfl⟩⟩)

/-- Instruction `i` of `ops1` is instruction `i` of `ops0`, or the jump that replaces a window,
    a table jump on a fixed variable, an `in` window, or a constant branch. -/
def RwAt (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars) (pin : slice.Pin) (fx : slice.SliceFix)
    (ops0 ops1 : List prog.Op) (i : Nat) : Prop :=
  ops1[i]? = ops0[i]? ∨ ∃ t, ops1[i]? = some (.Jmp t) ∧
    ((i + 3 < ops0.length ∧ WindowOK lits rq0 vars0 fx ops0[i]! ops0[i + 1]! ops0[i + 2]! ops0[i + 3]! t) ∨
     (i < ops0.length ∧ TableOK lits rq0 vars0 fx ops0[i]! t) ∨
     InWinOK lits rq0 vars0 pin fx ops0 i t ∨
     FoldOK ops0 i t)

theorem rewrite_at_ps (ops : alloc.vec.Vec prog.Op) (pc : Std.Usize) (lits rq0 : alloc.vec.Vec Std.U8)
    (vars0 : exec.Vars) (pin : slice.Pin) (fx : slice.SliceFix) :
    PS (slice.rewrite_at ops pc lits rq0 vars0 pin fx) (fun ops' => ops'.length = ops.length ∧
      (∀ q, q ≠ pc.val → ops'.val[q]? = ops.val[q]?) ∧
      RwAt lits rq0 vars0 pin fx ops.val ops'.val pc.val) := by
  unfold slice.rewrite_at
  apply PS.bind; intro i hi
  obtain ⟨hi1, hi2⟩ := ps_sub _ _ i hi
  simp only [alloc.vec.Vec.len_val] at hi1 hi2
  have hjmp : ∀ t, PS (do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice prog.Op) ops pc
        ok (index_mut_back (prog.Op.Jmp t)))
      (fun ops' => ops'.length = ops.length ∧ (∀ q, q ≠ pc.val → ops'.val[q]? = ops.val[q]?) ∧
        ops'.val[pc.val]? = some (.Jmp t) ∧ pc.val < ops.length) := by
    intro t
    apply PS.bind; intro r hr
    obtain ⟨h1, -, h3⟩ := ps_index_mut ops pc r hr
    obtain ⟨x, back⟩ := r
    simp only at h3
    subst h3
    apply PS.ok'
    refine ⟨by simp, fun q hq => ?_, ?_, h1⟩
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hq)]
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self h1]
  have hnone : PS (do
      let o ← slice.in_window_at ops pc lits rq0 vars0 pin fx
      match o with
      | none =>
        let o1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Op) ops pc
        let t ← slice.table_target o1 lits rq0 vars0 fx
        match t with
        | none =>
          let i1 ← pc + 1#usize
          if i1 < alloc.vec.Vec.len ops then
            do
            let o2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Op) ops i1
            let o3 ← slice.fold_at o1 o2 pc
            match o3 with
            | none => ok ops
            | some u =>
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice prog.Op) ops pc
              ok (index_mut_back (prog.Op.Jmp u))
          else ok ops
        | some t1 =>
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice prog.Op) ops pc
          ok (index_mut_back (prog.Op.Jmp t1))
      | some t =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice prog.Op) ops pc
        ok (index_mut_back (prog.Op.Jmp t)))
      (fun ops' => ops'.length = ops.length ∧ (∀ q, q ≠ pc.val → ops'.val[q]? = ops.val[q]?) ∧
        RwAt lits rq0 vars0 pin fx ops.val ops'.val pc.val) := by
    apply PS.bind; intro iw hiw
    have hinw := in_window_at_ps ops pc lits rq0 vars0 pin fx iw hiw
    cases iw with
    | some t =>
      simp only
      exact PS.mono (hjmp t) (fun ops' ⟨a, b, c, _⟩ => ⟨a, b, .inr ⟨t, c, .inr (.inr (.inl (hinw t rfl)))⟩⟩)
    | none =>
      simp only
      apply PS.bind; intro o ho
      obtain ⟨hpc, rfl⟩ := ps_index _ _ o ho
      apply PS.bind; intro tt htt
      have htab := table_target_ps _ lits rq0 vars0 fx tt htt
      cases tt with
      | none =>
        simp only
        apply PS.bind; intro i1 hi1
        have e1 := add_ok hi1
        split
        · rename_i hlt
          apply PS.bind; intro o2 ho2
          obtain ⟨-, rfl⟩ := ps_index _ _ o2 ho2
          apply PS.bind; intro o3 ho3
          have hf := fold_at_ps _ _ _ o3 ho3
          cases o3 with
          | none => exact PS.ok' ⟨rfl, fun _ _ => rfl, .inl rfl⟩
          | some u =>
            simp only
            refine PS.mono (hjmp u) (fun ops' ⟨a, b, c, _⟩ => ⟨a, b, .inr ⟨u, c, .inr (.inr (.inr ?_))⟩⟩)
            obtain ⟨cc, h1, h2⟩ := hf u rfl
            refine ⟨by scalar_tac, cc, h1, ?_⟩
            have e : i1.val = pc.val + 1 := by simpa using e1
            rcases h2 with ⟨t', h3, h4⟩ | ⟨t', h3, h4⟩
            · exact .inl ⟨t', by rw [← e]; exact h3, h4⟩
            · exact .inr ⟨t', by rw [← e]; exact h3, h4⟩
        · exact PS.ok' ⟨rfl, fun _ _ => rfl, .inl rfl⟩
      | some t =>
        simp only
        exact PS.mono (hjmp t) (fun ops' ⟨a, b, c, d⟩ => ⟨a, b, .inr ⟨t, c, .inr (.inl ⟨d, htab t rfl⟩)⟩⟩)
  apply PS.bind; intro w hw
  split at hw
  · rename_i hgt
    obtain ⟨o, ho, hw⟩ := bind_eq_ok.1 hw
    obtain ⟨i1, hi1', hw⟩ := bind_eq_ok.1 hw
    obtain ⟨o1, ho1, hw⟩ := bind_eq_ok.1 hw
    obtain ⟨i2, hi2', hw⟩ := bind_eq_ok.1 hw
    obtain ⟨o2, ho2, hw⟩ := bind_eq_ok.1 hw
    obtain ⟨i3, hi3', hw⟩ := bind_eq_ok.1 hw
    obtain ⟨o3, ho3, hw⟩ := bind_eq_ok.1 hw
    have e1 := add_ok hi1'
    have e2 := add_ok hi2'
    have e3 := add_ok hi3'
    obtain ⟨-, rfl⟩ := ps_index _ _ o ho
    obtain ⟨-, rfl⟩ := ps_index _ _ o1 ho1
    obtain ⟨-, rfl⟩ := ps_index _ _ o2 ho2
    obtain ⟨-, rfl⟩ := ps_index _ _ o3 ho3
    have hwin := window_at_ps _ _ _ _ lits rq0 vars0 fx w hw
    have hlen : pc.val + 3 < ops.length := by scalar_tac
    cases w with
    | some t =>
      simp only
      refine PS.mono (hjmp t) (fun ops' ⟨a, b, c, _⟩ => ⟨a, b, .inr ⟨t, c, .inl ⟨hlen, ?_⟩⟩⟩)
      have := hwin t rfl
      rw [e1, e2, e3] at this
      exact this
    | none =>
      simp only
      exact hnone
  · cases ok_inj hw
    simp only
    exact hnone

/-! ### Pass 1: the marking keeps the lengths -/

@[step]
theorem mark_idx_spec (reach : alloc.vec.Vec Bool) (t : Std.Usize) :
    slice.mark_idx reach t ⦃ r => r.length = reach.length ⦄ := by
  unfold slice.mark_idx
  simp only
  split
  · step as ⟨x, hx⟩
    simp_all
  · simp

theorem mark_table_loop_spec (reach : alloc.vec.Vec Bool) (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32))
    (i : Std.Usize) : slice.mark_table_loop reach tbl i ⦃ r => r.length = reach.length ⦄ := by
  rw [slice.mark_table_loop.eq_1]
  split
  · step*
  · simp
termination_by tbl.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem mark_table_spec (reach : alloc.vec.Vec Bool) (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32))
    (d : Std.U32) : slice.mark_table reach tbl d ⦃ r => r.length = reach.length ⦄ := by
  unfold slice.mark_table
  step with mark_table_loop_spec reach tbl 0#usize as ⟨r1, hr1⟩
  step*

set_option maxHeartbeats 4000000 in
theorem mark_op_spec (reach used : alloc.vec.Vec Bool) (op : prog.Op) (pc : Std.Usize) :
    slice.mark_op reach used op pc ⦃ r => r.2.1.length = reach.length ∧ r.2.2.length = used.length ⦄ := by
  unfold slice.mark_op
  cases op <;> simp only
  all_goals (repeat (first | (simp only [Std.bind_ok, WP.spec_ok]) | step | split | simp_all))

/-! ### Pass 1 -/

theorem from_residual_err {T E : Type} (r : core.result.Result Never E) {x : core.result.Result T E}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) r = ok x) : ∃ e, x = .Err e := by
  cases r with
  | Ok v => cases v
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨v, -, h2⟩ := bind_eq_ok.1 h
    exact ⟨v, (ok_inj h2).symm⟩

/-- What pass 1 returns: the rewritten instructions, and the lengths of the two marks. -/
def Pass1Post (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars) (pin : slice.Pin)
    (fx : slice.SliceFix) (ops0 : List prog.Op) (L1 L2 : Nat) :
    (core.result.Result Unit slice.SliceError) × alloc.vec.Vec prog.Op × alloc.vec.Vec Bool ×
      alloc.vec.Vec Bool → Prop
  | (r, ops1, reach1, used1) => r = .Ok () → ops1.length = ops0.length ∧
      (∀ q, RwAt lits rq0 vars0 pin fx ops0 ops1.val q) ∧ reach1.length = L1 ∧ used1.length = L2

theorem rwAt_congr {lits rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {pin : slice.Pin}
    {fx : slice.SliceFix}
    {ops0 ops ops1 : List prog.Op} {q : Nat} (h : RwAt lits rq0 vars0 pin fx ops ops1 q)
    (hl : ops.length = ops0.length)
    (he : ∀ k, q ≤ k → ops[k]? = ops0[k]?) : RwAt lits rq0 vars0 pin fx ops0 ops1 q := by
  have hg : ∀ k, q ≤ k → ops[k]! = ops0[k]! := fun k hk => by
    simp only [getElem!_def, he k hk]
  rcases h with h | ⟨t, h1, h2 | h3 | h4 | h5⟩
  · exact .inl (h.trans (he q (le_refl _)))
  · refine .inr ⟨t, h1, .inl ?_⟩
    rw [← hl, ← hg q (le_refl _), ← hg (q + 1) (by omega), ← hg (q + 2) (by omega),
      ← hg (q + 3) (by omega)]
    exact h2
  · refine .inr ⟨t, h1, .inr (.inl ?_)⟩
    rw [← hl, ← hg q (le_refl _)]
    exact h3
  · exact .inr ⟨t, h1, .inr (.inr (.inl (h4.congr hl hg)))⟩
  · obtain ⟨hlt, c, hc, hj⟩ := h5
    refine .inr ⟨t, h1, .inr (.inr (.inr ⟨by rw [← hl]; exact hlt, c, by rw [← hg q (le_refl _)]; exact hc, ?_⟩))⟩
    rw [← hg (q + 1) (by omega)]
    exact hj

theorem pass1_loop_ps (lits rq0 : alloc.vec.Vec Std.U8) (vars0 : exec.Vars) (pin : slice.Pin)
    (fx : slice.SliceFix)
    (ops0 : List prog.Op) (n : Std.Usize) (hn : n.val = ops0.length) (L1 L2 : Nat)
    (ops : alloc.vec.Vec prog.Op) (reach used : alloc.vec.Vec Bool) (pc : Std.Usize)
    (hlen : ops.length = ops0.length) (hr : reach.length = L1) (hu : used.length = L2)
    (hhi : ∀ q, pc.val ≤ q → ops.val[q]? = ops0[q]?)
    (hlo : ∀ q, q < pc.val → RwAt lits rq0 vars0 pin fx ops0 ops.val q) :
    PS (slice.pass1_loop ops lits rq0 vars0 pin fx reach used n pc)
      (Pass1Post lits rq0 vars0 pin fx ops0 L1 L2) := by
  rw [slice.pass1_loop.eq_1]
  split
  · rename_i hpc
    apply PS.bind; intro b hb
    obtain ⟨-, rfl⟩ := ps_index _ _ b hb
    split
    · apply PS.bind; intro ops1 hops1
      obtain ⟨hl1, hne, hrw⟩ := rewrite_at_ps _ _ _ _ _ _ _ ops1 hops1
      apply PS.bind; intro o _
      apply PS.bind; intro x hx
      obtain ⟨r, reach1, used1⟩ := x
      obtain ⟨hr1, hu1⟩ := ok_of_spec (mark_op_spec reach used o pc) hx
      simp only at hr1 hu1
      apply PS.bind; intro cf hcf
      cases r with
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        cases ok_inj hcf
        simp only
        apply PS.bind; intro pc1 hpc1
        have e1 : pc1.val = pc.val + 1 := by have := add_ok hpc1; simpa using this
        refine pass1_loop_ps lits rq0 vars0 pin fx ops0 n hn L1 L2 ops1 reach1 used1 pc1 (hl1.trans hlen)
          (hr1.trans hr) (hu1.trans hu) (fun q hq => ?_) (fun q hq => ?_)
        · rw [hne q (by omega)]; exact hhi q (by omega)
        · rcases Nat.lt_or_ge q pc.val with h | h
          · rcases hlo q h with h' | ⟨t, h1, h2⟩
            · exact .inl ((hne q (by omega)).trans h')
            · exact .inr ⟨t, (hne q (by omega)).trans h1, h2⟩
          · have hq : q = pc.val := by omega
            subst hq
            exact rwAt_congr hrw (by omega) hhi
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        cases ok_inj hcf
        simp only
        apply PS.bind; intro r1 hr1'
        obtain ⟨e', rfl⟩ := from_residual_err _ hr1'
        exact PS.ok' (fun h => by cases h)
    · apply PS.bind; intro pc1 hpc1
      have e1 : pc1.val = pc.val + 1 := by have := add_ok hpc1; simpa using this
      refine pass1_loop_ps lits rq0 vars0 pin fx ops0 n hn L1 L2 ops reach used pc1 hlen hr hu
        (fun q hq => hhi q (by omega)) (fun q hq => ?_)
      rcases Nat.lt_or_ge q pc.val with h | h
      · exact hlo q h
      · exact .inl (hhi q (by omega))
  · apply PS.ok'
    intro _
    refine ⟨hlen, fun q => ?_, hr, hu⟩
    rcases Nat.lt_or_ge q pc.val with h | h
    · exact hlo q h
    · exact .inl (hhi q h)
termination_by n.val - pc.val
decreasing_by all_goals scalar_decr_tac

/-! ### Marks and counts -/

/-- The marked positions of `s` below `k`, in order. -/
def marks (s : List Bool) (k : Nat) : List Nat := (List.range k).filter (fun i => s[i]!)

/-- The number of marked positions of `s` below `k`. -/
def cnt (s : List Bool) (k : Nat) : Nat := (marks s k).length

theorem marks_succ (s : List Bool) (k : Nat) :
    marks s (k + 1) = marks s k ++ (if s[k]! then [k] else []) := by
  simp only [marks, List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter]
  split <;> (try simp_all)

theorem cnt_succ (s : List Bool) (k : Nat) : cnt s (k + 1) = cnt s k + (if s[k]! then 1 else 0) := by
  simp only [cnt, marks_succ, List.length_append]
  split <;> (try simp_all)

theorem marks_prefix (s : List Bool) {k n : Nat} (h : k ≤ n) : marks s k <+: marks s n := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · rw [marks_succ]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · rw [show k = n + 1 by omega]

theorem cnt_mono (s : List Bool) {k n : Nat} (h : k ≤ n) : cnt s k ≤ cnt s n :=
  (marks_prefix s h).length_le

theorem cnt_le (s : List Bool) (k : Nat) : cnt s k ≤ k := by
  induction k with
  | zero => simp [cnt, marks]
  | succ k ih => rw [cnt_succ]; split <;> omega

theorem cnt_lt {s : List Bool} {k t : Nat} (hk : s[k]! = true) (h : k < t) : cnt s k < cnt s t := by
  have := cnt_mono s (show k + 1 ≤ t by omega)
  rw [cnt_succ, if_pos hk] at this
  omega

theorem cnt_next {s : List Bool} {k : Nat} (hk : s[k]! = true) : cnt s (k + 1) = cnt s k + 1 := by
  rw [cnt_succ, if_pos hk]

theorem mem_marks {s : List Bool} {n x : Nat} : x ∈ marks s n ↔ x < n ∧ s[x]! = true := by
  simp [marks]

theorem marks_get {s : List Bool} {k n : Nat} (hk : s[k]! = true) (hn : k < n) :
    (marks s n)[cnt s k]? = some k := by
  have hp := marks_prefix s (show k + 1 ≤ n by omega)
  rw [marks_succ, if_pos hk] at hp
  obtain ⟨l, hl⟩ := hp
  rw [← hl, cnt]
  simp

theorem marks_sorted (s : List Bool) (n : Nat) : (marks s n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem marks_nodup (s : List Bool) (n : Nat) : (marks s n).Nodup :=
  (marks_sorted s n).imp (fun h => Nat.ne_of_lt h)

theorem cnt_marks_lt {s : List Bool} {k n : Nat} (hk : s[k]! = true) (hn : k < n) :
    cnt s k < cnt s n := by
  have := cnt_mono s (show k + 1 ≤ n by omega)
  rw [cnt_next hk] at this; omega

/-- The marked position at index `j` of `marks s n`: its count is `j`. -/
theorem cnt_of_marks {s : List Bool} {n j : Nat} (hj : j < (marks s n).length) :
    cnt s (marks s n)[j] = j ∧ s[(marks s n)[j]]! = true ∧ (marks s n)[j] < n := by
  have hm := List.getElem_mem hj
  obtain ⟨hx, hs⟩ := mem_marks.1 hm
  refine ⟨?_, hs, hx⟩
  have hg := marks_get hs hx
  have hlt : cnt s (marks s n)[j] < (marks s n).length := cnt_marks_lt hs hx
  rw [List.getElem?_eq_getElem hlt] at hg
  exact (List.Nodup.getElem_inj_iff (marks_nodup s n)).1 (Option.some.inj hg)

/-! ### `prefix_counts`, `keep_policies` -/

theorem prefix_counts_loop_ps (s : alloc.vec.Vec Bool) (n : Std.Usize) (hn : n.val = s.length)
    (out : alloc.vec.Vec Std.U32) (c : Std.U32) (i : Std.Usize)
    (ho : out.val.map (·.val) = (List.range i.val).map (cnt s.val)) (hc : c.val = cnt s.val i.val)
    (hi : i.val ≤ n.val) :
    PS (slice.prefix_counts_loop s n out c i) (fun r =>
      r.1.val.map (·.val) = (List.range n.val).map (cnt s.val) ∧ r.2.val = cnt s.val n.val) := by
  rw [slice.prefix_counts_loop.eq_1]
  split
  · rename_i hlt
    apply PS.bind; intro out1 hout1
    have e1 := ps_push _ _ out1 hout1
    apply PS.bind; intro b hb
    obtain ⟨hbl, rfl⟩ := ps_index _ _ b hb
    apply PS.bind; intro c1 hc1
    have ec : c1.val = cnt s.val (i.val + 1) := by
      rw [cnt_succ]
      split at hc1
      · rename_i hbt; rw [add_ok hc1, hc, if_pos hbt]; rfl
      · rename_i hbf; rw [← ok_inj hc1, hc, if_neg hbf]; rfl
    apply PS.bind; intro i1 hi1
    have e2 : i1.val = i.val + 1 := by have := add_ok hi1; simpa using this
    refine prefix_counts_loop_ps s n hn out1 c1 i1 ?_ (by rw [ec, e2]) (by scalar_tac)
    rw [e1, e2, List.map_append, ho, List.range_succ, List.map_append]
    simp [hc]
  · apply PS.ok'
    rename_i hge
    have : i.val = n.val := by scalar_tac
    rw [← this]; exact ⟨ho, hc⟩
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem prefix_counts_ps (s : alloc.vec.Vec Bool) :
    PS (slice.prefix_counts s) (fun r =>
      r.1.val.map (·.val) = (List.range s.length).map (cnt s.val) ∧ r.2.val = cnt s.val s.length) := by
  unfold slice.prefix_counts
  exact prefix_counts_loop_ps s _ (by simp) _ 0#u32 0#usize (by simp) (by simp [cnt, marks])
    (by simp)

theorem keep_loop_ps (used : alloc.vec.Vec Bool) (effects : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hn : n.val = used.length) (hmax : n.val < 2^32)
    (keep : alloc.vec.Vec Std.U32) (eff : alloc.vec.Vec Std.U8) (k : Std.Usize)
    (hk : keep.val.map (·.val) = marks used.val k.val)
    (he : eff.val = keep.val.map (fun x => effects.val[x.val]!)) (hkn : k.val ≤ n.val) :
    PS (slice.keep_policies_loop used effects n keep eff k) (fun r =>
      r.1.val.map (·.val) = marks used.val n.val ∧
      r.2.val = r.1.val.map (fun x => effects.val[x.val]!)) := by
  rw [slice.keep_policies_loop.eq_1]
  split
  · rename_i hlt
    apply PS.bind; intro b hb
    obtain ⟨hbl, rfl⟩ := ps_index _ _ b hb
    apply PS.bind; intro x hx
    obtain ⟨keep1, eff1⟩ := x
    have hx' : keep1.val.map (·.val) = marks used.val (k.val + 1) ∧
        eff1.val = keep1.val.map (fun x => effects.val[x.val]!) := by
      rw [marks_succ]
      split at hx
      · rename_i hbt
        obtain ⟨i, hi, hx⟩ := bind_eq_ok.1 hx
        have hiv : i.val = k.val := by
          simp only [lift] at hi
          rw [← ok_inj hi, Authz.cast_u32_eq k (by scalar_tac)]
          simp only [UScalar.val, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by scalar_tac)
        obtain ⟨keep2, hk2, hx⟩ := bind_eq_ok.1 hx
        obtain ⟨i1, hi1, hx⟩ := bind_eq_ok.1 hx
        obtain ⟨eff2, he2, hx⟩ := bind_eq_ok.1 hx
        have h1 := ps_push _ _ keep2 hk2
        have h2 := ps_push _ _ eff2 he2
        cases ok_inj hx
        obtain ⟨-, rfl⟩ := ps_index _ _ i1 hi1
        rw [h1, h2, if_pos hbt]
        simp only [List.map_append, hk, he, List.map_cons, List.map_nil, hiv]
        simp
      · rename_i hbf
        cases ok_inj hx
        rw [if_neg hbf]
        simp [hk, he]
    apply PS.bind; intro k1 hk1
    have e2 : k1.val = k.val + 1 := by have := add_ok hk1; simpa using this
    exact keep_loop_ps used effects n hn hmax keep1 eff1 k1 (by rw [e2]; exact hx'.1) hx'.2
      (by scalar_tac)
  · apply PS.ok'
    have : k.val = n.val := by scalar_tac
    rw [← this]; exact ⟨hk, he⟩
termination_by n.val - k.val
decreasing_by all_goals scalar_decr_tac

theorem keep_policies_ps (used : alloc.vec.Vec Bool) (effects : alloc.vec.Vec Std.U8)
    (hmax : used.length < 2^32) :
    PS (slice.keep_policies used effects) (fun r =>
      r.1.val.map (·.val) = marks used.val used.length ∧
      r.2.val = r.1.val.map (fun x => effects.val[x.val]!)) := by
  unfold slice.keep_policies
  exact keep_loop_ps used effects _ (by simp) (by simpa using hmax) _ _ 0#usize (by simp [marks])
    (by simp) (by simp)

/-! ### Pass 3: the checks -/

/-- A superinstruction. -/
def isSuperB : prog.Op → Bool
  | .VarAttr _ _ _ _ | .EqLit _ _ _ | .LtInt _ _ | .LeInt _ _ | .SetResLit _ _ _
  | .VarEqLit _ _ _ _ => true
  | _ => false

theorem is_super_op_eq (op : prog.Op) : slice.is_super_op op = ok (isSuperB op) := by
  cases op <;> rfl

/-- Every successor of `op` at `pc` is marked in `reach`. -/
def RClosed (reach : List Bool) (op : prog.Op) (pc : Nat) : Prop :=
  ∀ t, Heights.SuccOf op pc t → t < reach.length ∧ reach[t]! = true

/-- The slot that `op` writes is a used one. -/
def RSlot (used : List Bool) (op : prog.Op) : Prop :=
  ∀ k, (op = .SetRes k ∨ op = .SetErr k) → k.val < used.length ∧ used[k.val]! = true

theorem cast_usize_val (t : Std.U32) : (UScalar.cast .Usize t : Std.Usize).val = t.val :=
  U32.cast_Usize_val_eq t

theorem ps_fall (reach : alloc.vec.Vec Bool) (pc : Std.Usize) :
    PS (do
      let i ← pc + 1#usize
      if i < alloc.vec.Vec.len reach then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) reach i
      else ok false)
      (fun b => b = true → pc.val + 1 < reach.length ∧ reach.val[pc.val + 1]! = true) := by
  apply PS.bind; intro i hi
  have e : i.val = pc.val + 1 := by have := add_ok hi; simpa using this
  split
  · intro b hb hbt
    obtain ⟨h1, rfl⟩ := ps_index _ _ b hb
    rw [← e]; exact ⟨h1, hbt⟩
  · intro b hb hbt; cases ok_inj hb; cases hbt

theorem ps_jump1 (reach : alloc.vec.Vec Bool) (t : Std.U32) :
    PS (do
      let i ← lift (UScalar.cast .Usize t)
      if i < alloc.vec.Vec.len reach then do
        let i1 ← lift (UScalar.cast .Usize t)
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) reach i1
      else ok false)
      (fun b => b = true → t.val < reach.length ∧ reach.val[t.val]! = true) := by
  simp only [lift, bind_ok]
  split
  · intro b hb hbt
    obtain ⟨h1, rfl⟩ := ps_index _ _ b hb
    rw [cast_usize_val] at h1 hbt; exact ⟨h1, hbt⟩
  · intro b hb hbt; cases ok_inj hb; cases hbt

theorem ps_jump2 (reach : alloc.vec.Vec Bool) (t : Std.U32) (pc : Std.Usize) :
    PS (do
      let i ← lift (UScalar.cast .Usize t)
      if i < alloc.vec.Vec.len reach then do
        let i1 ← lift (UScalar.cast .Usize t)
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) reach i1
        if b = true then do
          let i2 ← pc + 1#usize
          if i2 < alloc.vec.Vec.len reach then
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) reach i2
          else ok false
        else ok false
      else ok false)
      (fun b => b = true → (t.val < reach.length ∧ reach.val[t.val]! = true) ∧
        pc.val + 1 < reach.length ∧ reach.val[pc.val + 1]! = true) := by
  simp only [lift, bind_ok]
  split
  · apply PS.bind; intro b hb
    obtain ⟨h1, rfl⟩ := ps_index _ _ b hb
    rw [cast_usize_val] at h1
    split
    · rename_i hbt
      rw [cast_usize_val] at hbt
      exact PS.mono (ps_fall reach pc) (fun b' h hb' => ⟨⟨h1, hbt⟩, h hb'⟩)
    · intro b hb hbt; cases ok_inj hb; cases hbt
  · intro b hb hbt; cases ok_inj hb; cases hbt

theorem closed_table_loop_ps (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d : Std.U32)
    (reach : alloc.vec.Vec Bool) (n : Std.Usize) (hn : n.val = reach.length) (i : Std.Usize)
    (hi : ∀ j (hj : j < tbl.length), j < i.val → tbl.val[j].2.1.val < reach.length ∧
      reach.val[tbl.val[j].2.1.val]! = true) :
    PS (slice.closed_table_loop tbl d reach n i) (fun b => b = true →
      (∀ j (hj : j < tbl.length), tbl.val[j].2.1.val < reach.length ∧
        reach.val[tbl.val[j].2.1.val]! = true) ∧
      d.val < reach.length ∧ reach.val[d.val]! = true) := by
  rw [slice.closed_table_loop.eq_1]
  split
  · rename_i hlt
    apply PS.bind; intro x hx
    obtain ⟨hxl, hxe⟩ := ps_index _ _ x hx
    intro b hb hbt
    rcases x with ⟨a, t, f⟩
    change Std.bind _ _ = _ at hb
    simp only [lift, bind_ok] at hb
    split at hb
    · cases ok_inj hb; cases hbt
    · rename_i hge
      obtain ⟨b1, hb1, hb⟩ := bind_eq_ok.1 hb
      obtain ⟨h1, rfl⟩ := ps_index _ _ b1 hb1
      split at hb
      · rename_i hbt1
        obtain ⟨i4, hi4, hb⟩ := bind_eq_ok.1 hb
        have e : i4.val = i.val + 1 := by have := add_ok hi4; simpa using this
        refine closed_table_loop_ps tbl d reach n hn i4 (fun j hj hji => ?_) b hb hbt
        rcases Nat.lt_or_ge j i.val with h | h
        · exact hi j hj h
        · have hj' : j = i.val := by omega
          subst hj'
          have ht : tbl.val[i.val].2.1 = t := by
            rw [getElem!_pos tbl.val i.val hj] at hxe; rw [← hxe]
          rw [ht]
          rw [cast_usize_val] at h1 hbt1
          exact ⟨h1, hbt1⟩
      · cases ok_inj hb; cases hbt
  · rename_i hge
    simp only [lift, bind_ok]
    split
    · intro b hb hbt
      obtain ⟨h1, rfl⟩ := ps_index _ _ b hb
      rw [cast_usize_val] at h1 hbt
      refine ⟨fun j hj => hi j hj (by scalar_tac), h1, hbt⟩
    · intro b hb hbt; cases ok_inj hb; cases hbt
termination_by tbl.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem closed_table_ps (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d : Std.U32)
    (reach : alloc.vec.Vec Bool) :
    PS (slice.closed_table tbl d reach) (fun b => b = true →
      (∀ e ∈ tbl.val, e.2.1.val < reach.length ∧ reach.val[e.2.1.val]! = true) ∧
      d.val < reach.length ∧ reach.val[d.val]! = true) := by
  unfold slice.closed_table
  refine PS.mono (closed_table_loop_ps tbl d reach _ (by simp) 0#usize (fun j _ h => by simp at h))
    (fun b h hb => ?_)
  obtain ⟨h1, h2⟩ := h hb
  refine ⟨fun e he => ?_, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact h1 j hj

set_option maxHeartbeats 4000000 in
theorem closed_at_ps (op : prog.Op) (pc : Std.Usize) (reach : alloc.vec.Vec Bool) :
    PS (slice.closed_at op pc reach) (fun b => b = true → RClosed reach.val op pc.val) := by
  unfold slice.closed_at
  have fall : PS (do
      let i ← pc + 1#usize
      if i < alloc.vec.Vec.len reach then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) reach i
      else ok false) (fun b => b = true → ∀ op, (Heights.succN op).1 = false → (Heights.succN op).2.2 = true →
        Heights.TblTarget op = (fun _ => False) → RClosed reach.val op pc.val) := by
    refine PS.mono (ps_fall reach pc) (fun b h hb op h1 h2 h3 t ht => ?_)
    rcases ht with ⟨h, _⟩ | ⟨_, rfl⟩ | h
    · rw [h1] at h; cases h
    · exact h hb
    · rw [h3] at h; exact h.elim
  cases op <;> simp only
  case Jmp t =>
    refine PS.mono (ps_jump1 reach t) (fun b h hb t' ht => ?_)
    rcases ht with ⟨_, rfl⟩ | ⟨h', _⟩ | h'
    · exact h hb
    · simp [Heights.succN] at h'
    · simp [Heights.TblTarget] at h'
  case JmpFalse t =>
    refine PS.mono (ps_jump2 reach t pc) (fun b h hb t' ht => ?_)
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h'
    · exact (h hb).1
    · exact (h hb).2
    · simp [Heights.TblTarget] at h'
  case JmpTrue t =>
    refine PS.mono (ps_jump2 reach t pc) (fun b h hb t' ht => ?_)
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h'
    · exact (h hb).1
    · exact (h hb).2
    · simp [Heights.TblTarget] at h'
  case TryBeg t =>
    refine PS.mono (ps_jump2 reach t pc) (fun b h hb t' ht => ?_)
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h'
    · exact (h hb).1
    · exact (h hb).2
    · simp [Heights.TblTarget] at h'
  case JmpAct tbl d =>
    refine PS.mono (closed_table_ps tbl d reach) (fun b h hb t' ht => ?_)
    rcases ht with ⟨h', _⟩ | ⟨h', _⟩ | h'
    · simp [Heights.succN] at h'
    · simp [Heights.succN] at h'
    · rcases h' with rfl | ⟨e, he, rfl⟩
      · exact (h hb).2
      · exact (h hb).1 e he
  case JmpUid v tbl d =>
    refine PS.mono (closed_table_ps tbl d reach) (fun b h hb t' ht => ?_)
    rcases ht with ⟨h', _⟩ | ⟨h', _⟩ | h'
    · simp [Heights.succN] at h'
    · simp [Heights.succN] at h'
    · rcases h' with rfl | ⟨e, he, rfl⟩
      · exact (h hb).2
      · exact (h hb).1 e he
  all_goals first
    | (intro b hb hbt t ht
       rcases ht with ⟨h', _⟩ | ⟨h', _⟩ | h' <;> simp [Heights.succN, Heights.TblTarget] at h'; done)
    | (intro b hb hbt; cases ok_inj hb; cases hbt)
    | (exact PS.mono fall (fun b h hb => h hb _ (by simp [Heights.succN]) (by simp [Heights.succN])
        (by funext x; simp [Heights.TblTarget])))

theorem slot_ok_ps (op : prog.Op) (used : alloc.vec.Vec Bool) :
    PS (slice.slot_ok op used) (fun b => b = true → RSlot used.val op) := by
  unfold slice.slot_ok
  cases op <;> simp only
  case SetRes k =>
    simp only [lift, bind_ok]
    split
    · intro b hb hbt k' hk'
      obtain ⟨h1, rfl⟩ := ps_index _ _ b hb
      rcases hk' with h | h <;> cases h
      rw [cast_usize_val] at h1 hbt; exact ⟨h1, hbt⟩
    · intro b hb hbt; cases ok_inj hb; cases hbt
  case SetErr k =>
    simp only [lift, bind_ok]
    split
    · intro b hb hbt k' hk'
      obtain ⟨h1, rfl⟩ := ps_index _ _ b hb
      rcases hk' with h | h <;> cases h
      rw [cast_usize_val] at h1 hbt; exact ⟨h1, hbt⟩
    · intro b hb hbt; cases ok_inj hb; cases hbt
  all_goals (intro b _ _ k hk; rcases hk with h | h <;> cases h)

/-! ### Pass 3: the renaming -/

/-- A table entry with its target mapped through `newpc`. -/
def retE (newpc : List Std.U32) (e : Std.U32 × Std.U32 × Std.U32) : Std.U32 × Std.U32 × Std.U32 :=
  (e.1, newpc[e.2.1.val]!, e.2.2)

/-- A table with its targets mapped through `newpc`. -/
def retT (newpc : List Std.U32) (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) :
    alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32) :=
  alloc.vec.Vec.from (tbl.val.map (retE newpc)) (by have := tbl.property; simpa using this)

/-- `retarget`. -/
def retR (newpc rank : List Std.U32) : prog.Op → prog.Op
  | .Jmp t => .Jmp newpc[t.val]!
  | .JmpFalse t => .JmpFalse newpc[t.val]!
  | .JmpTrue t => .JmpTrue newpc[t.val]!
  | .TryBeg t => .TryBeg newpc[t.val]!
  | .SetRes k => .SetRes rank[k.val]!
  | .SetErr k => .SetErr rank[k.val]!
  | .JmpAct tbl d => .JmpAct (retT newpc tbl) newpc[d.val]!
  | .JmpUid v tbl d => .JmpUid v (retT newpc tbl) newpc[d.val]!
  | op => op

theorem retarget_table_loop_ps (newpc : alloc.vec.Vec Std.U32)
    (tbl0 tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (i : Std.Usize)
    (hl : tbl.length = tbl0.length) (hi : i.val ≤ tbl0.length)
    (ht : tbl.val = (tbl0.val.take i.val).map (retE newpc.val) ++ tbl0.val.drop i.val) :
    PS (slice.retarget_table_loop newpc tbl i) (fun r => r = retT newpc.val tbl0) := by
  rw [slice.retarget_table_loop.eq_1]
  split
  · rename_i hlt
    apply PS.bind; intro x hx
    obtain ⟨hxl, hxe⟩ := ps_index _ _ x hx
    intro r hr
    rcases x with ⟨a, t, f⟩
    change Std.bind _ _ = _ at hr
    simp only [lift, bind_ok] at hr
    obtain ⟨i3, hi3, hr⟩ := bind_eq_ok.1 hr
    obtain ⟨h1, rfl⟩ := ps_index _ _ i3 hi3
    obtain ⟨y, hy, hr⟩ := bind_eq_ok.1 hr
    obtain ⟨hyl, -, hyb⟩ := ps_index_mut _ _ y hy
    obtain ⟨y1, back⟩ := y
    simp only at hyb
    subst hyb
    obtain ⟨i4, hi4, hr⟩ := bind_eq_ok.1 hr
    have e : i4.val = i.val + 1 := by have := add_ok hi4; simpa using this
    have hil : i.val < tbl0.length := by scalar_tac
    have hmin : min i.val tbl0.val.length = i.val := Nat.min_eq_left (by scalar_tac)
    have hti : tbl.val[i.val]! = tbl0.val[i.val]! := by
      rw [ht]; simp only [getElem!_def]
      rw [List.getElem?_append_right (by simp [hmin])]
      simp [hmin]
    refine retarget_table_loop_ps newpc tbl0 _ i4 (by simp [hl]) (by omega) ?_ r hr
    rw [alloc.vec.Vec.set_val_eq, e, ht]
    rw [cast_usize_val] at h1 ⊢
    have hx0 : tbl0.val[i.val]! = (a, t, f) := by rw [← hti, ← hxe]
    rw [List.take_succ, List.getElem?_eq_getElem hil]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    have hL : ((tbl0.val.take i.val).map (retE newpc.val)).length = i.val := by simp; omega
    rw [List.set_append_right _ _ (by omega), hL, Nat.sub_self]
    rw [List.drop_eq_getElem_cons hil]
    simp only [List.set_cons_zero, List.cons_append, List.nil_append]
    rw [getElem!_pos _ i.val hil] at hx0
    rw [hx0]
    simp [retE]
  · apply PS.ok'
    have : i.val = tbl0.length := by scalar_tac
    apply alloc.vec.Vec.ext
    simp only [retT, alloc.vec.Vec.from_val]
    rw [ht, this, List.take_length, List.drop_length, List.append_nil]
termination_by tbl.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem retarget_table_ps (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32))
    (newpc : alloc.vec.Vec Std.U32) :
    PS (slice.retarget_table tbl newpc) (fun r => r = retT newpc.val tbl) := by
  unfold slice.retarget_table
  exact retarget_table_loop_ps newpc tbl tbl 0#usize rfl (by simp) (by simp)

theorem ps_idx_cast (newpc : alloc.vec.Vec Std.U32) (t : Std.U32) {β : Type} (f : Std.U32 → β) :
    PS (do
      let i ← lift (UScalar.cast .Usize t)
      let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) newpc i
      ok (f i1)) (fun r => r = f newpc.val[t.val]!) := by
  simp only [lift, bind_ok]
  apply PS.bind; intro x hx
  obtain ⟨-, rfl⟩ := ps_index _ _ x hx
  rw [cast_usize_val]
  exact PS.ok' rfl

set_option maxHeartbeats 2000000 in
theorem retarget_ps (op : prog.Op) (newpc rank : alloc.vec.Vec Std.U32) :
    PS (slice.retarget op newpc rank) (fun y => y = retR newpc.val rank.val op) := by
  unfold slice.retarget
  cases op <;> simp only
  case Jmp t => exact ps_idx_cast newpc t _
  case JmpFalse t => exact ps_idx_cast newpc t _
  case JmpTrue t => exact ps_idx_cast newpc t _
  case TryBeg t => exact ps_idx_cast newpc t _
  case SetRes k => exact ps_idx_cast rank k _
  case SetErr k => exact ps_idx_cast rank k _
  case JmpAct tbl d =>
    apply PS.bind; intro v hv
    rw [retarget_table_ps tbl newpc v hv]
    exact ps_idx_cast newpc d _
  case JmpUid w tbl d =>
    apply PS.bind; intro v hv
    rw [retarget_table_ps tbl newpc v hv]
    exact ps_idx_cast newpc d _
  all_goals exact PS.ok' rfl

/-! ### Pass 3 -/

/-- What `emit_one` checks of the instruction it moves. -/
def EmitOK (reach used : List Bool) (op : prog.Op) (pc : Nat) : Prop :=
  isSuperB op = false ∧ RClosed reach op pc ∧ RSlot used op

theorem emit_one_ps (ops : alloc.vec.Vec prog.Op) (pc : Std.Usize) (heights : alloc.vec.Vec Std.U32)
    (reach : alloc.vec.Vec Bool) (newpc rank : alloc.vec.Vec Std.U32) (used : alloc.vec.Vec Bool)
    (out_ops : alloc.vec.Vec prog.Op) (out_hs : alloc.vec.Vec Std.U32) :
    PS (slice.emit_one ops pc heights reach newpc rank used out_ops out_hs) (fun r =>
      r.1 = .Ok () → r.2.1.length = ops.length ∧ (∀ q, q ≠ pc.val → r.2.1.val[q]? = ops.val[q]?) ∧
        r.2.2.1.val = out_ops.val ++ [retR newpc.val rank.val ops.val[pc.val]!] ∧
        r.2.2.2.val = out_hs.val ++ [heights.val[pc.val]!] ∧
        EmitOK reach.val used.val ops.val[pc.val]! pc.val) := by
  unfold slice.emit_one
  apply PS.bind; intro o ho
  obtain ⟨hpc, rfl⟩ := ps_index _ _ o ho
  rw [is_super_op_eq]
  simp only [bind_ok]
  split
  · exact PS.ok' (fun h => by cases h)
  · rename_i hsup
    apply PS.bind; intro b1 hb1
    have hcl := closed_at_ps _ _ _ b1 hb1
    split
    · rename_i hb1t
      apply PS.bind; intro b2 hb2
      have hsl := slot_ok_ps _ _ b2 hb2
      split
      · rename_i hb2t
        apply PS.bind; intro z hz
        obtain ⟨-, hz1, hz2⟩ := ps_index_mut _ _ z hz
        obtain ⟨o1, back⟩ := z
        simp only at hz1 hz2
        subst hz1 hz2
        simp only [core.mem.swap]
        apply PS.bind; intro y hy
        have hyv := retarget_ps _ _ _ y hy
        apply PS.bind; intro oo hoo
        have e1 := ps_push _ _ oo hoo
        apply PS.bind; intro hh hhh
        obtain ⟨-, rfl⟩ := ps_index _ _ hh hhh
        apply PS.bind; intro hs1 hhs1
        have e2 := ps_push _ _ hs1 hhs1
        refine PS.ok' (fun _ => ⟨by simp, fun q hq => ?_, by rw [e1, hyv], e2, ?_, hcl hb1t, hsl hb2t⟩)
        · simp only
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hq)]
        · simpa using hsup
      · exact PS.ok' (fun h => by cases h)
    · exact PS.ok' (fun h => by cases h)

/-- What `elided_ok` checked of a marked instruction that is not copied: a `jmp t` to a later marked
    `t` with the same image as `pc`, whose image is below the number `m` of copied instructions. -/
def ElideOK (reach : List Bool) (newpc : List Std.U32) (m : Nat) (op : prog.Op) (pc : Nat) : Prop :=
  ∃ t : Std.U32, op = .Jmp t ∧ pc < t.val ∧ t.val < reach.length ∧ reach[t.val]! = true ∧
    newpc[t.val]! = newpc[pc]! ∧ (newpc[pc]!).val < m

theorem elided_ok_ps (op : prog.Op) (pc : Std.Usize) (reach : alloc.vec.Vec Bool)
    (newpc : alloc.vec.Vec Std.U32) (m : Std.Usize) :
    PS (slice.elided_ok op pc reach newpc m)
      (fun b => b = true → ElideOK reach.val newpc.val m.val op pc.val) := by
  unfold slice.elided_ok
  cases op <;> (try exact PS.ok' (fun h => by simp at h))
  rename_i t
  apply PS.bind; intro t1 ht1
  have hv : t1.val = t.val := by
    simp only [lift] at ht1; rw [← ok_inj ht1, cast_usize_val]
  split
  · rename_i hgt
    dsimp only
    split
    · rename_i hlt
      apply PS.bind; intro b hb
      obtain ⟨-, rfl⟩ := ps_index _ _ b hb
      split
      · rename_i hbt
        apply PS.bind; intro i1 hi1
        obtain ⟨hl1, rfl⟩ := ps_index _ _ i1 hi1
        apply PS.bind; intro i2 hi2
        obtain ⟨hl2, rfl⟩ := ps_index _ _ i2 hi2
        split
        · rename_i heq
          apply PS.bind; intro i3 hi3
          apply PS.ok'
          intro hlt3
          have hi3v : i3.val = (newpc.val[pc.val]!).val := by
            simp only [lift] at hi3; rw [← ok_inj hi3, cast_usize_val]
          have hlt3' : i3.val < m.val := by simpa using hlt3
          refine ⟨t, rfl, by scalar_tac, by scalar_tac, by rw [← hv]; exact hbt, ?_, by rw [← hi3v]; exact hlt3'⟩
          rw [← hv]; exact heq
        · exact PS.ok' (fun h => by simp at h)
      · exact PS.ok' (fun h => by simp at h)
    · exact PS.ok' (fun h => by simp at h)
  · exact PS.ok' (fun h => by simp at h)

theorem emit_loop_ps (ops1 : List prog.Op) (heights : alloc.vec.Vec Std.U32)
    (reach kept : alloc.vec.Vec Bool)
    (newpc rank : alloc.vec.Vec Std.U32) (used : alloc.vec.Vec Bool) (m n : Std.Usize)
    (hn : n.val = ops1.length)
    (ops : alloc.vec.Vec prog.Op) (out_ops : alloc.vec.Vec prog.Op) (out_hs : alloc.vec.Vec Std.U32)
    (pc : Std.Usize) (hpc : pc.val ≤ n.val) (hlen : ops.length = ops1.length)
    (hhi : ∀ q, pc.val ≤ q → ops.val[q]? = ops1[q]?)
    (ho : out_ops.val = (marks kept.val pc.val).map (fun k => retR newpc.val rank.val ops1[k]!))
    (hh : out_hs.val = (marks kept.val pc.val).map (fun k => heights.val[k]!))
    (hsub : ∀ k, k < pc.val → kept.val[k]! = true → reach.val[k]! = true)
    (hok : ∀ k, k < pc.val → reach.val[k]! = true →
      (kept.val[k]! = true → EmitOK reach.val used.val ops1[k]! k) ∧
      (kept.val[k]! = false → ElideOK reach.val newpc.val m.val ops1[k]! k)) :
    PS (slice.emit_loop ops heights reach kept newpc rank used m n out_ops out_hs pc) (fun r =>
      ∀ oo hh', r.1 = .Ok (oo, hh') →
        oo.val = (marks kept.val n.val).map (fun k => retR newpc.val rank.val ops1[k]!) ∧
        hh'.val = (marks kept.val n.val).map (fun k => heights.val[k]!) ∧
        (∀ k, k < n.val → kept.val[k]! = true → reach.val[k]! = true) ∧
        ∀ k, k < n.val → reach.val[k]! = true →
          (kept.val[k]! = true → EmitOK reach.val used.val ops1[k]! k) ∧
          (kept.val[k]! = false → ElideOK reach.val newpc.val m.val ops1[k]! k)) := by
  rw [slice.emit_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : pc.val < n.val := by scalar_tac
    have hg : ops.val[pc.val]! = ops1[pc.val]! := by
      simp only [getElem!_def, hhi pc.val (le_refl _)]
    apply PS.bind; intro b hb
    obtain ⟨-, rfl⟩ := ps_index _ _ b hb
    split
    · rename_i hbt
      apply PS.bind; intro b1 hb1
      obtain ⟨-, rfl⟩ := ps_index _ _ b1 hb1
      split
      · rename_i hkt
        apply PS.bind; intro x hx
        have hx' := emit_one_ps _ _ _ _ _ _ _ _ _ x hx
        obtain ⟨r, ops2, oo2, hh2⟩ := x
        apply PS.bind; intro cf hcf
        cases r with
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          cases ok_inj hcf
          obtain ⟨h1, h2, h3, h4, h5⟩ := hx' rfl
          simp only
          apply PS.bind; intro pc1 hpc1
          have e : pc1.val = pc.val + 1 := by have := add_ok hpc1; simpa using this
          refine emit_loop_ps ops1 heights reach kept newpc rank used m n hn ops2 oo2 hh2 pc1 (by omega)
            (h1.trans hlen) (fun q hq => ?_) ?_ ?_ (fun k hk hkk => ?_) (fun k hk hkr => ?_)
          · rw [h2 q (by omega)]; exact hhi q (by omega)
          · rw [h3, ho, e, marks_succ, if_pos hkt, hg]; simp
          · rw [h4, hh, e, marks_succ, if_pos hkt]; simp
          · rcases Nat.lt_or_ge k pc.val with h | h
            · exact hsub k h hkk
            · have : k = pc.val := by omega
              subst this; exact hbt
          · rcases Nat.lt_or_ge k pc.val with h | h
            · exact hok k h hkr
            · have : k = pc.val := by omega
              subst this
              exact ⟨fun _ => by rw [← hg]; exact h5, fun hf => by rw [hkt] at hf; cases hf⟩
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          cases ok_inj hcf
          simp only
          apply PS.bind; intro r1 hr1
          obtain ⟨e', rfl⟩ := from_residual_err _ hr1
          exact PS.ok' (fun _ _ h => by cases h)
      · rename_i hkf
        apply PS.bind; intro o ho'
        obtain ⟨-, rfl⟩ := ps_index _ _ o ho'
        apply PS.bind; intro b2 hb2
        have hel := elided_ok_ps _ _ _ _ _ b2 hb2
        split
        · rename_i hb2t
          apply PS.bind; intro pc1 hpc1
          have e : pc1.val = pc.val + 1 := by have := add_ok hpc1; simpa using this
          have hkf' : kept.val[pc.val]! = false := by simpa using hkf
          refine emit_loop_ps ops1 heights reach kept newpc rank used m n hn ops out_ops out_hs pc1
            (by omega) hlen (fun q hq => hhi q (by omega)) ?_ ?_ (fun k hk hkk => ?_) (fun k hk hkr => ?_)
          · rw [ho, e, marks_succ, if_neg (by simpa using hkf)]; simp
          · rw [hh, e, marks_succ, if_neg (by simpa using hkf)]; simp
          · rcases Nat.lt_or_ge k pc.val with h | h
            · exact hsub k h hkk
            · have : k = pc.val := by omega
              subst this; rw [hkf'] at hkk; cases hkk
          · rcases Nat.lt_or_ge k pc.val with h | h
            · exact hok k h hkr
            · have : k = pc.val := by omega
              subst this
              exact ⟨(fun hk' => by rw [hkf'] at hk'; cases hk'),
                (fun _ => by rw [← hg]; exact hel hb2t)⟩
        · exact PS.ok' (fun _ _ h => by cases h)
    · rename_i hbf
      apply PS.bind; intro b1 hb1
      obtain ⟨-, rfl⟩ := ps_index _ _ b1 hb1
      split
      · exact PS.ok' (fun _ _ h => by cases h)
      · rename_i hkf
        apply PS.bind; intro pc1 hpc1
        have e : pc1.val = pc.val + 1 := by have := add_ok hpc1; simpa using this
        have hkf' : kept.val[pc.val]! = false := by simpa using hkf
        refine emit_loop_ps ops1 heights reach kept newpc rank used m n hn ops out_ops out_hs pc1
          (by omega) hlen (fun q hq => hhi q (by omega)) ?_ ?_ (fun k hk hkk => ?_) (fun k hk hkr => ?_)
        · rw [ho, e, marks_succ, if_neg (by simpa using hkf)]; simp
        · rw [hh, e, marks_succ, if_neg (by simpa using hkf)]; simp
        · rcases Nat.lt_or_ge k pc.val with h | h
          · exact hsub k h hkk
          · have : k = pc.val := by omega
            subst this; rw [hkf'] at hkk; cases hkk
        · rcases Nat.lt_or_ge k pc.val with h | h
          · exact hok k h hkr
          · have : k = pc.val := by omega
            subst this; exact absurd hkr (by simpa using hbf)
  · apply PS.ok'
    have : pc.val = n.val := by scalar_tac
    intro oo hh' h
    cases h
    rw [← this]
    exact ⟨ho, hh, hsub, hok⟩
termination_by n.val - pc.val
decreasing_by all_goals scalar_decr_tac

theorem emit_ps (ops : alloc.vec.Vec prog.Op) (heights : alloc.vec.Vec Std.U32)
    (reach kept : alloc.vec.Vec Bool)
    (newpc rank : alloc.vec.Vec Std.U32) (used : alloc.vec.Vec Bool) (m : Std.Usize) :
    PS (slice.emit ops heights reach kept newpc rank used m) (fun r =>
      ∀ oo hh, r.1 = .Ok (oo, hh) → reach.val[0]! = true ∧
        oo.val = (marks kept.val ops.length).map (fun k => retR newpc.val rank.val ops.val[k]!) ∧
        hh.val = (marks kept.val ops.length).map (fun k => heights.val[k]!) ∧
        (∀ k, k < ops.length → kept.val[k]! = true → reach.val[k]! = true) ∧
        ∀ k, k < ops.length → reach.val[k]! = true →
          (kept.val[k]! = true → EmitOK reach.val used.val ops.val[k]! k) ∧
          (kept.val[k]! = false → ElideOK reach.val newpc.val m.val ops.val[k]! k)) := by
  unfold slice.emit
  apply PS.bind; intro b hb
  obtain ⟨-, rfl⟩ := ps_index _ _ b hb
  split
  · rename_i h0
    simp only [with_capacity_eq_new]
    refine PS.mono (emit_loop_ps ops.val heights reach kept newpc rank used m _ (by simp) ops _ _ 0#usize
      (by simp) rfl (fun _ _ => rfl) (by simp [marks]) (by simp [marks]) (fun k hk => by simp at hk)
      (fun k hk => by simp at hk))
      (fun r h oo hh hr => ?_)
    obtain ⟨a, b, c, d⟩ := h oo hh hr
    simp only [alloc.vec.Vec.len_val] at a b c d
    exact ⟨h0, a, b, c, d⟩
  · exact PS.ok' (fun _ _ h => by cases h)

/-! ### `check_pin` -/

/-- What `check_pin_list` checked of the addresses `l`: each is a UID of the request segment of
    `rq0`, and `uid_eq` finds the UIDs at two different positions different. -/
def PinOK (rq0 : alloc.vec.Vec Std.U8) (l : alloc.vec.Vec Std.U32) : Prop :=
  ∀ i < l.length, slice.var_is_uid rq0 l.val[i]! = ok true ∧ ∀ j < i, ∃ o1 o2,
    mem.off l.val[j]! = ok o1 ∧ mem.off l.val[i]! = ok o2 ∧ mem.uid_eq rq0 o1 rq0 o2 = ok false

theorem pin_dup_loop_ps (rq0 : alloc.vec.Vec Std.U8) (l : alloc.vec.Vec Std.U32) (i : Std.Usize)
    (a : Std.U32) :
    ∀ j r, slice.pin_dup_loop rq0 l i a j = ok r → r = false → ∀ m, j.val ≤ m → m < i.val →
      ∃ o1 o2, mem.off l.val[m]! = ok o1 ∧ mem.off a = ok o2 ∧ mem.uid_eq rq0 o1 rq0 o2 = ok false := by
  refine slice.pin_dup_loop.fixpoint_induct rq0 l i a
    (fun f => ∀ j r, f j = ok r → r = false → ∀ m, j.val ≤ m → m < i.val →
      ∃ o1 o2, mem.off l.val[m]! = ok o1 ∧ mem.off a = ok o2 ∧ mem.uid_eq rq0 o1 rq0 o2 = ok false)
    (adm_fun _) ?_
  intro f ih j r hr hrf m hjm hmi
  beta_reduce at hr
  try dsimp only at hr
  split at hr
  case isFalse hge => exfalso; scalar_tac
  obtain ⟨x, hx, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨o1, ho1, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨o2, ho2, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨-, rfl⟩ := ps_index _ _ x hx
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨j1, hj1, hr⟩ := bind_eq_ok.1 hr
    have e1 := add_ok hj1
    rcases Nat.eq_or_lt_of_le hjm with h | h
    · subst h; exact ⟨o1, o2, ho1, ho2, hb⟩
    · exact ih j1 r hr hrf m (by simp at e1; omega) hmi
  · simp only [↓reduceIte] at hr; cases ok_inj hr; simp at hrf

theorem check_pin_list_loop_ps (rq0 : alloc.vec.Vec Std.U8) (l : alloc.vec.Vec Std.U32) (v : Std.U8) :
    ∀ i r, slice.check_pin_list_loop rq0 l v i = ok r → r = .Ok () →
      ∀ k, i.val ≤ k → k < l.length → slice.var_is_uid rq0 l.val[k]! = ok true ∧ ∀ j < k, ∃ o1 o2,
        mem.off l.val[j]! = ok o1 ∧ mem.off l.val[k]! = ok o2 ∧ mem.uid_eq rq0 o1 rq0 o2 = ok false := by
  refine slice.check_pin_list_loop.fixpoint_induct rq0 l v
    (fun f => ∀ i r, f i = ok r → r = .Ok () →
      ∀ k, i.val ≤ k → k < l.length → slice.var_is_uid rq0 l.val[k]! = ok true ∧ ∀ j < k, ∃ o1 o2,
        mem.off l.val[j]! = ok o1 ∧ mem.off l.val[k]! = ok o2 ∧ mem.uid_eq rq0 o1 rq0 o2 = ok false)
    (adm_fun _) ?_
  intro f ih i r hr hrf k hik hk
  beta_reduce at hr
  try dsimp only at hr
  split at hr
  case isFalse hge => exfalso; scalar_tac
  obtain ⟨x, hx, hr⟩ := bind_eq_ok.1 hr
  obtain ⟨-, rfl⟩ := ps_index _ _ x hx
  obtain ⟨b, hb, hr⟩ := bind_eq_ok.1 hr
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases ok_inj hr; simp at hrf
  simp only [↓reduceIte] at hr
  obtain ⟨b1, hb1, hr⟩ := bind_eq_ok.1 hr
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨i2, hi2, hr⟩ := bind_eq_ok.1 hr
    have e2 := add_ok hi2
    rcases Nat.eq_or_lt_of_le hik with h | h
    · subst h
      exact ⟨hb, fun j hj => pin_dup_loop_ps rq0 l i _ 0#usize false hb1 rfl j (by simp) hj⟩
    · exact ih i2 r hr hrf k (by simp at e2; omega) hk
  · simp only [↓reduceIte] at hr; cases ok_inj hr; simp at hrf

theorem check_pin_list_ok {rq0 : alloc.vec.Vec Std.U8} {l : alloc.vec.Vec Std.U32} {v : Std.U8}
    (h : slice.check_pin_list rq0 l v = ok (.Ok ())) : PinOK rq0 l :=
  fun k hk => check_pin_list_loop_ps rq0 l v 0#usize _ h rfl k (by simp) hk

theorem branch_ok {α : Type} {r : core.result.Result α slice.SliceError} {cf}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ x, r = .Ok x ∧ cf = .Continue x) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok x => left; simp [core.result.Result.Insts.CoreOpsTry.branch] at h; exact ⟨x, rfl, h.symm⟩
  | Err e => right; simp [core.result.Result.Insts.CoreOpsTry.branch] at h; exact ⟨e, rfl, h.symm⟩

/-- `check_pin` returned `Ok`: the pinned addresses of each fixed variable pass `check_pin_list`. -/
theorem check_pin_ok {rq0 : alloc.vec.Vec Std.U8} {pin : slice.Pin} {fx : slice.SliceFix}
    (h : slice.check_pin rq0 pin fx = ok (.Ok ())) :
    ∀ v, fixedB fx v = true → PinOK rq0 (pinL pin v) := by
  unfold slice.check_pin at h
  rcases fx with ⟨fp, fa, fr⟩
  intro v hv
  simp only at h
  -- peel the three checks
  have peel : ∀ {l : alloc.vec.Vec Std.U32} {c : Std.U8}
      {k : Std.Result (core.result.Result Unit slice.SliceError)},
      (do
        let r ← slice.check_pin_list rq0 l c
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => k
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame slice.SliceError) residual) = ok (.Ok ()) →
      PinOK rq0 l ∧ k = ok (.Ok ()) := by
    intro l c k hk
    obtain ⟨r, hr, hk⟩ := bind_eq_ok.1 hk
    obtain ⟨cf, hcf, hk⟩ := bind_eq_ok.1 hk
    rcases branch_ok hcf with ⟨x, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨check_pin_list_ok hr, hk⟩
    · obtain ⟨e', h'⟩ := from_residual_err _ hk; cases h'
  cases fp <;> cases fa <;> cases fr <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    cases v <;> simp [fixedB] at hv <;> simp only [pinL]
  all_goals first
    | exact (peel h).1
    | exact (peel (peel h).2).1
    | exact (peel (peel (peel h).2).2).1

/-! ### `slice_program` -/

/-- What `slice_program p effects rq0 vars0 fx` returned (`sp`), with the vectors of its passes:
    the rewritten instructions `ops1`, the marks `reach` and `used`, the instructions that were
    copied (`kept`, a subset of `reach`), and the counts `newpc` (of `kept`) and `rank` (of `used`). -/
structure SliceFacts (p : prog.Program) (effects : alloc.vec.Vec Std.U8) (rq0 : alloc.vec.Vec Std.U8)
    (vars0 : exec.Vars) (pin : slice.Pin) (fx : slice.SliceFix) (sp : slice.Sliced)
    (ops1 : alloc.vec.Vec prog.Op)
    (reach used kept : alloc.vec.Vec Bool) (newpc rank : alloc.vec.Vec Std.U32) : Prop where
  n_lt   : p.ops.length < 2^32 - 1
  e_le   : effects.length ≤ 2^32 - 1
  len1   : ops1.length = p.ops.length
  rw     : ∀ q, RwAt p.lits rq0 vars0 pin fx p.ops.val ops1.val q
  pinok  : ∀ v, fixedB fx v = true → PinOK rq0 (pinL pin v)
  rlen   : reach.length = p.ops.length
  ulen   : used.length = effects.length
  klen   : kept.length = p.ops.length
  np     : newpc.val.map (·.val) = (List.range p.ops.length).map (cnt kept.val)
  rk     : rank.val.map (·.val) = (List.range effects.length).map (cnt used.val)
  keep   : sp.keep.val.map (·.val) = marks used.val effects.length
  effs   : sp.effects.val = sp.keep.val.map (fun x => effects.val[x.val]!)
  r0     : reach.val[0]! = true
  opsE   : sp.prog.ops.val = (marks kept.val p.ops.length).map (fun k => retR newpc.val rank.val ops1.val[k]!)
  hsE    : sp.prog.heights.val = (marks kept.val p.ops.length).map (fun k => p.heights.val[k]!)
  esub   : ∀ k, k < p.ops.length → kept.val[k]! = true → reach.val[k]! = true
  emit   : ∀ k, k < p.ops.length → reach.val[k]! = true → kept.val[k]! = true →
    EmitOK reach.val used.val ops1.val[k]! k
  elide  : ∀ k, k < p.ops.length → reach.val[k]! = true → kept.val[k]! = false →
    ElideOK reach.val newpc.val (cnt kept.val p.ops.length) ops1.val[k]! k
  lits   : sp.prog.lits = p.lits
  cap    : sp.prog.cap = p.cap

theorem slice_program_facts {p : prog.Program} {effects rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars}
    {pin : slice.Pin} {fx : slice.SliceFix} {sp : slice.Sliced}
    (h : slice.slice_program p effects rq0 vars0 pin fx = ok (.Ok sp)) :
    ∃ ops1 reach used kept newpc rank,
      SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank := by
  unfold slice.slice_program at h
  simp only [lift, bind_ok] at h
  split at h
  · cases ok_inj h
  rename_i hn
  split at h
  · cases ok_inj h
  rename_i he
  have hNO : (UScalar.cast .Usize prog.NO_HEIGHT : Std.Usize).val = 2^32 - 1 := by
    rw [cast_usize_val, Heights.noh_val]; rfl
  have hMX : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [cast_usize_val]; rfl
  have hn' : p.ops.length < 2^32 - 1 := by
    have : ¬ (alloc.vec.Vec.len p.ops).val ≥ (UScalar.cast .Usize prog.NO_HEIGHT : Std.Usize).val := hn
    rw [hNO] at this; simp at this; omega
  have he' : effects.length ≤ 2^32 - 1 := by
    have : ¬ (alloc.vec.Vec.len effects).val > (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val := he
    rw [hMX] at this; simp at this; omega
  obtain ⟨r, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok.1 h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases ok_inj hcf
    obtain ⟨e', h'⟩ := from_residual_err _ h
    cases h'
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases ok_inj hcf
  try simp only at h
  obtain ⟨rp, hrp, h⟩ := bind_eq_ok.1 h
  obtain ⟨cfp, hcfp, h⟩ := bind_eq_ok.1 h
  cases rp with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfp
    cases ok_inj hcfp
    obtain ⟨e', h'⟩ := from_residual_err _ h
    cases h'
  | Ok up =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfp
  cases ok_inj hcfp
  try simp only at h
  have hpinok := check_pin_ok hrp
  obtain ⟨reach0, hreach0, h⟩ := bind_eq_ok.1 h
  have hr0 := from_elem_ok (by rfl) hreach0
  obtain ⟨z, hz, h⟩ := bind_eq_ok.1 h
  obtain ⟨hz0, -, hz2⟩ := ps_index_mut _ _ z hz
  obtain ⟨z1, back⟩ := z
  simp only at hz2
  subst hz2
  obtain ⟨used0, hused0, h⟩ := bind_eq_ok.1 h
  have hu0 := from_elem_ok (by rfl) hused0
  obtain ⟨x1, hx1, h⟩ := bind_eq_ok.1 h
  obtain ⟨r1, ops1, reach2, used1⟩ := x1
  have hp1 : Pass1Post p.lits rq0 vars0 pin fx p.ops.val (alloc.vec.Vec.length p.ops) effects.length
      (r1, ops1, reach2, used1) := by
    unfold slice.pass1 at hx1
    refine pass1_loop_ps p.lits rq0 vars0 pin fx p.ops.val _ (by simp) _ _ p.ops _ _ 0#usize rfl
      (by simp [hr0]) (by simp [hu0]) (fun _ _ => rfl) (fun q hq => by simp at hq) _ hx1
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok.1 h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases ok_inj hcf1
    obtain ⟨e', h'⟩ := from_residual_err _ h
    cases h'
  | Ok u1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  cases ok_inj hcf1
  try simp only at h
  obtain ⟨hl1, hrw, hrl, hul⟩ := hp1 rfl
  obtain ⟨kept, hkept, h⟩ := bind_eq_ok.1 h
  try simp only at h
  split at h
  · cases ok_inj h
  rename_i hkn
  have hkl : kept.length = p.ops.length := by
    have : ¬ (alloc.vec.Vec.len kept).val ≠ (alloc.vec.Vec.len p.ops).val := by
      intro hne; apply hkn; simpa [bne_iff_ne] using hne
    simpa using this
  obtain ⟨x2, hx2, h⟩ := bind_eq_ok.1 h
  obtain ⟨newpc, m⟩ := x2
  obtain ⟨hnp, hm⟩ := prefix_counts_ps _ _ hx2
  obtain ⟨x3, hx3, h⟩ := bind_eq_ok.1 h
  obtain ⟨rank, m2⟩ := x3
  obtain ⟨hrk, -⟩ := prefix_counts_ps _ _ hx3
  obtain ⟨x4, hx4, h⟩ := bind_eq_ok.1 h
  obtain ⟨keep, eff⟩ := x4
  obtain ⟨hkp, hef⟩ := keep_policies_ps used1 effects (by rw [hul]; omega) _ hx4
  obtain ⟨x5, hx5, h⟩ := bind_eq_ok.1 h
  obtain ⟨r2, ops9⟩ := x5
  have hemit := emit_ps _ _ _ _ _ _ _ _ _ hx5
  obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok.1 h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
    cases ok_inj hcf2
    obtain ⟨e', h'⟩ := from_residual_err _ h
    cases h'
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
  cases ok_inj hcf2
  obtain ⟨ops2, hs2⟩ := val
  obtain ⟨e0, eo, eh, esub, eok⟩ := hemit ops2 hs2 rfl
  try simp only at h
  obtain ⟨x6, -, h⟩ := bind_eq_ok.1 h
  obtain ⟨fp, fr⟩ := x6
  try simp only at h
  have hsp := ok_inj h
  have hsp' : core.result.Result.Ok sp = core.result.Result.Ok _ := hsp.symm
  cases hsp'
  have hrl' : reach2.length = p.ops.length := by rw [hrl]; try simp [hr0]
  have hul' : used1.length = effects.length := by rw [hul]; try simp [hu0]
  have hmv : (UScalar.cast .Usize m : Std.Usize).val = cnt kept.val p.ops.length := by
    rw [cast_usize_val, hm, hkl]
  refine ⟨ops1, reach2, used1, kept, newpc, rank, ⟨hn', he', hl1, hrw, hpinok, hrl', hul', hkl, ?_, ?_,
    ?_, hef, e0, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩
  · rw [hnp, hkl]
  · rw [hrk, hul']
  · rw [hkp, hul']
  · rw [eo, hl1]
  · rw [eh, hl1]
  · intro k hk hkk; exact esub k (by rw [hl1]; exact hk) hkk
  · intro k hk hkr hkk; exact ((eok k (by rw [hl1]; exact hk) hkr).1 hkk)
  · intro k hk hkr hkf
    have := (eok k (by rw [hl1]; exact hk) hkr).2 hkf
    rw [hmv] at this
    exact this

end KernelProofs.SliceRust
