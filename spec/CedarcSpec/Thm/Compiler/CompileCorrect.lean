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

/-
  CedarcSpec.Thm.Compiler.CompileCorrect — correctness of `compile` against `InstrSem`.

  For a well-typed `tx`, on a request and entity store that are an instance of
  the type environment and canonical, the compiled program returns the erased
  value Cedar's `evaluate` returns, or the error it raises (other than
  `typeError`, which well-typed expressions never raise but which the machine
  reports as `fault`).

  The proof follows Nipkow and Klein's stack-machine compiler proof: the code
  of `tx` placed at `base` runs, from any stack `stk`, in at most
  `code.length` steps to `base + code.length` with `erase v` pushed onto `stk`
  (`SimK` with an empty prefix), or halts with Cedar's error. `SimK` also
  covers the code that follows a subexpression, which starts on the
  subexpression's results (`pre`) and consumes them. List elements (`set`,
  `record`, `call`) push their values in evaluation order (`SimL`).

  The induction is on the `TypedExpr.WellTyped` derivation. Typing is used in
  `unaryApp`, `binaryApp` and `call`, through `well_typed_is_sound`, to apply
  the erasure lemmas of `Thm/Compiler/EraseTyped.lean`. `ite`, `and` and `or` do not
  need it: when the operand is not a bool, Cedar raises `typeError`.

  This file is not a `module`: it uses `well_typed_is_sound` and
  `InstanceOfType`, which live in non-module files of the Cedar spec.
-/
import CedarcSpec.Thm.Compiler.CompileRun
import CedarcSpec.Thm.Compiler.Safe
import CedarcSpec.Thm.Compiler.EraseTyped
import CedarcSpec.Thm.MergedTyping.Agree
import Cedar.Thm.WellTyped.Expr
import Cedar.Thm.WellTyped.Expr.Typechecking
import Cedar.Thm.Validation.Typechecker
import Cedar.Thm.Validation.SubstituteAction
import Cedar.Thm.Validation.Validator

namespace Cedarc.Compiler

open Cedarx Cedarx.InstrSem
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarx.Packed (Canonical CanonicalList_iff CanonicalFields_iff canonical_prim)

set_option hygiene false in
/-- The prologue of a case of `node_sim`. -/
local macro "node_intro" : tactic => `(tactic| (
  intro hk hty hcap hc hcode hpre
  rename_i ctx c ts k tx c' lits base lits' code
  have hd := merge_live hk
  rw [merge] at hc hd))

/-! ### Evaluation of the list cases -/

theorem mapM_map' {α γ β : Type} (g : α → γ) (f : γ → Result β) :
    ∀ (xs : List α), (xs.map g).mapM f = xs.mapM (fun x => f (g x))
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, mapM_map' g f xs]

theorem eval_set (xs : List Expr) (req : Request) (es : Entities) :
    evaluate (.set xs) req es =
      xs.mapM (fun x => evaluate x req es) >>= fun vs => .ok (.set (Set.make vs)) := by
  rw [evaluate, List.mapM₁_eq_mapM (evaluate · req es)]

theorem eval_call (xfn : ExtFun) (xs : List Expr) (req : Request) (es : Entities) :
    evaluate (.call xfn xs) req es =
      xs.mapM (fun x => evaluate x req es) >>= fun vs => call xfn vs := by
  rw [evaluate, List.mapM₁_eq_mapM (evaluate · req es)]

theorem mapM_bindAttr {α : Type} (f : α → Result Value) : ∀ (axs : List (Attr × α)),
    axs.mapM (fun p => bindAttr p.1 (f p.2)) =
      (axs.map Prod.snd).mapM f >>= fun vs => .ok ((axs.map Prod.fst).zip vs)
  | [] => rfl
  | (a, x) :: axs => by
    rw [List.mapM_cons, mapM_bindAttr f axs, List.map_cons, List.map_cons, List.mapM_cons]
    simp only [bindAttr]
    cases f x <;> cases (axs.map Prod.snd).mapM f <;> rfl

theorem eval_record (axs : List (Attr × Expr)) (req : Request) (es : Entities) :
    evaluate (.record axs) req es =
      (axs.map Prod.snd).mapM (fun x => evaluate x req es) >>=
        fun vs => .ok (.record (Map.make ((axs.map Prod.fst).zip vs))) := by
  rw [evaluate,
    List.mapM₂_eq_mapM (fun p : Attr × Expr => bindAttr p.1 (evaluate p.2 req es))]
  have h := mapM_bindAttr (fun x : Expr => evaluate x req es) axs
  rw [h]
  cases (axs.map Prod.snd).mapM (fun x => evaluate x req es) <;> rfl

/-- Element values of a successful `mapM` are instances of the element types. -/
theorem mapM_typed {env : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ {xs : List TypedExpr} {vs : List Value}, (∀ x ∈ xs, TypedExpr.WellTyped env x) →
      xs.mapM (fun x => evaluate x.toExpr req es) = .ok vs →
      List.Forall₂ (fun v x => InstanceOfType env v x.typeOf) vs xs
  | [], vs, _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | x :: xs, vs, hwt, h => by
    rw [List.mapM_cons] at h
    cases hx : evaluate x.toExpr req es with
    | error e => rw [hx] at h; cases h
    | ok v =>
      rw [hx] at h
      cases hxs : xs.mapM (fun x => evaluate x.toExpr req es) with
      | error e => rw [hxs] at h; cases h
      | ok ws =>
        rw [hxs] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact .cons (well_typed_is_sound henv (hwt x (by simp)) hx)
          (mapM_typed henv (fun y hy => hwt y (List.mem_cons_of_mem _ hy)) hxs)

theorem mapM_length {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length :=
  (forall₂_length (List.mapM_ok_iff_forall₂.1 h)).symm

/-! ### `Except` and machine helpers -/

theorem except_bind_error_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [bind, Except.bind]

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem extOps_eq_extOpsOf (xfn : ExtFun) (n : Nat) : extOps xfn n = extOpsOf xfn n := by
  cases xfn <;> rfl

theorem finish_err {s : State} {rest : List Value} {e : Error} (hne : e ≠ .typeError) :
    finish s rest (.error e) = .halt (.err e) := by
  cases e <;> first | rfl | exact absurd rfl hne

theorem popN_rev {n : Nat} {l stk : List Value} (h : n = l.length) :
    popN n (l.reverse ++ stk) = some (l, stk) := by
  subst h
  simp [popN]

theorem zip_map_erase : ∀ (ks : List Attr) (vs : List Value),
    (ks.zip vs).map (fun kv => (kv.1, erase kv.2)) = ks.zip (vs.map erase)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | k :: ks, v :: vs => by simp [zip_map_erase ks vs]

theorem canonical_ext (x : Ext) : Canonical (.ext x) := by simp [Canonical]

/-- The three outcomes of `Result.as Bool`. -/
theorem as_bool_cases (r : Result Value) :
    (∃ e, r = .error e ∧ r.as Bool = .error e) ∨
    (∃ b : Bool, r = .ok (.prim (.bool b)) ∧ r.as Bool = .ok b) ∨
    r.as Bool = .error .typeError := by
  cases r with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok v =>
    right
    cases v with
    | prim p =>
      cases p with
      | bool b => exact Or.inl ⟨b, rfl, rfl⟩
      | _ => right; rfl
    | _ => right; rfl

/-! ### Simulation relations

The code of an expression may read cells below its own: the values of the
shared subexpressions (`dup`, `Exec/Compiler.lean`). So the relations hold for
the stacks `stk` below the code's operands that satisfy a predicate `P`; for an
expression compiled with the shared values `ctx`, `P` is `CtxOK E ctx`. -/

/-- `code` at `base`, run on a stack `pre ++ stk` with `P stk`, simulates the
    evaluation result `r`: on `.ok v` it reaches `base + code.length` with `pre`
    replaced by `erase v`, and `v` is canonical; on `.error e` (other than
    `typeError`) it halts with `e`. Both take at most `code.length` steps. -/
structure SimK (P : List Value → Prop) (E : Env) (base : Nat) (code : List Instr) (pre : List Value)
    (r : Result Value) : Prop where
  ok : ∀ v, r = .ok v → ∀ stk, P stk → Canonical v ∧ ∃ n ≤ code.length,
    stepsTo E n ⟨base, pre ++ stk⟩ = .next ⟨base + code.length, erase v :: stk⟩
  err : ∀ e, r = .error e → e ≠ .typeError → ∀ stk, P stk → ∃ n ≤ code.length,
    stepsTo E n ⟨base, pre ++ stk⟩ = .halt (.err e)

/-- The code of an expression: `SimK` with nothing consumed. -/
abbrev Sim (P : List Value → Prop) (E : Env) (base : Nat) (code : List Instr) (r : Result Value) : Prop :=
  SimK P E base code [] r

/-- The bodies of a list of expressions push the element values in evaluation
    order (the last one on top), or halt with the first error. -/
structure SimL (P : List Value → Prop) (E : Env) (base : Nat) (bodies : List (List Instr))
    (rs : Result (List Value)) : Prop where
  ok : ∀ vs, rs = .ok vs → ∀ stk, P stk → (∀ v ∈ vs, Canonical v) ∧ ∃ n ≤ bodies.flatten.length,
    stepsTo E n ⟨base, stk⟩ =
      .next ⟨base + bodies.flatten.length, (vs.map erase).reverse ++ stk⟩
  err : ∀ e, rs = .error e → e ≠ .typeError → ∀ stk, P stk → ∃ n ≤ bodies.flatten.length,
    stepsTo E n ⟨base, stk⟩ = .halt (.err e)

theorem simK_typeError {P : List Value → Prop} {E : Env} {base : Nat} {code : List Instr}
    {pre : List Value} : SimK P E base code pre (.error .typeError) :=
  ⟨fun _ h => (by cases h), fun e h hne => (by cases h; exact absurd rfl hne)⟩

/-- Sequencing: an expression, then code consuming its value. The expression
    runs on `pre ++ stk`, so its predicate must hold there. -/
theorem simK_bind {P Pa : List Value → Prop} {E : Env} {base : Nat} {ai rest : List Instr}
    {pre : List Value} {ra : Result Value} {K : Value → Result Value}
    (ha : Sim Pa E base ai ra) (hP : ∀ stk, P stk → Pa (pre ++ stk))
    (hk : ∀ v, ra = .ok v → Canonical v →
      SimK P E (base + ai.length) rest (erase v :: pre) (K v)) :
    SimK P E base (ai ++ rest) pre (ra >>= K) := by
  constructor
  · intro w hw stk hs
    obtain ⟨v, hv, hkv⟩ := except_bind_ok_iff.1 hw
    obtain ⟨cv, n₁, hn₁, h₁⟩ := ha.ok v hv (pre ++ stk) (hP stk hs)
    obtain ⟨cw, n₂, hn₂, h₂⟩ := (hk v hv cv).ok w hkv stk hs
    refine ⟨cw, n₁ + n₂, by simp only [List.length_append]; omega, ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact stepsTo_trans h₁ h₂
  · intro e he hne stk hs
    rcases except_bind_error_iff.1 he with he | ⟨v, hv, hkv⟩
    · obtain ⟨n, hn, h⟩ := ha.err e he hne (pre ++ stk) (hP stk hs)
      exact ⟨n, by simp only [List.length_append]; omega, h⟩
    · obtain ⟨cv, n₁, hn₁, h₁⟩ := ha.ok v hv (pre ++ stk) (hP stk hs)
      obtain ⟨n₂, hn₂, h₂⟩ := (hk v hv cv).err e hkv hne stk hs
      exact ⟨n₁ + n₂, by simp only [List.length_append]; omega, stepsTo_trans h₁ h₂⟩

/-- Sequencing: a list of expressions, then code consuming their values. -/
theorem simK_bindL {P Ps : List Value → Prop} {E : Env} {base : Nat} {bodies : List (List Instr)}
    {rest : List Instr} {pre : List Value} {rs : Result (List Value)} {K : List Value → Result Value}
    (hs : SimL Ps E base bodies rs) (hP : ∀ stk, P stk → Ps (pre ++ stk))
    (hk : ∀ vs, rs = .ok vs → (∀ v ∈ vs, Canonical v) →
      SimK P E (base + bodies.flatten.length) rest ((vs.map erase).reverse ++ pre) (K vs)) :
    SimK P E base (bodies.flatten ++ rest) pre (rs >>= K) := by
  constructor
  · intro w hw
    obtain ⟨vs, hv, hkv⟩ := except_bind_ok_iff.1 hw
    intro stk hst
    obtain ⟨cv, n₁, hn₁, h₁⟩ := hs.ok vs hv (pre ++ stk) (hP stk hst)
    obtain ⟨cw, n₂, hn₂, h₂⟩ := (hk vs hv cv).ok w hkv stk hst
    rw [List.append_assoc] at h₂
    refine ⟨cw, n₁ + n₂, by simp only [List.length_append]; omega, ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact stepsTo_trans h₁ h₂
  · intro e he hne stk hst
    rcases except_bind_error_iff.1 he with he | ⟨vs, hv, hkv⟩
    · obtain ⟨n, hn, h⟩ := hs.err e he hne (pre ++ stk) (hP stk hst)
      exact ⟨n, by simp only [List.length_append]; omega, h⟩
    · obtain ⟨cv, n₁, hn₁, h₁⟩ := hs.ok vs hv (pre ++ stk) (hP stk hst)
      obtain ⟨n₂, hn₂, h₂⟩ := (hk vs hv cv).err e hkv hne stk hst
      rw [List.append_assoc] at h₂
      exact ⟨n₁ + n₂, by simp only [List.length_append]; omega, stepsTo_trans h₁ h₂⟩

/-- A single instruction that pops `pre` and finishes with `r'`, where `r'`
    agrees with `r` up to `erase`. -/
theorem simK_finish {P : List Value → Prop} {E : Env} {pc : Nat} {I : Instr} {pre : List Value}
    {r' r : Result Value}
    (hI : E.prog[pc]? = some I)
    (hx : ∀ stk, exec1 E ⟨pc, pre ++ stk⟩ I = finish ⟨pc, pre ++ stk⟩ stk r')
    (hr : r'.map erase = r.map erase) (hc : ∀ w, r = .ok w → Canonical w) :
    SimK P E pc [I] pre r := by
  constructor
  · intro w hw
    subst hw
    refine fun stk _ => ⟨hc w rfl, 1, Nat.le_refl _, ?_⟩
    rw [stepsTo_one (s := ⟨pc, pre ++ stk⟩) hI, hx]
    cases r' with
    | error e => simp [Except.map] at hr
    | ok w' =>
      simp only [Except.map, Except.ok.injEq] at hr
      simp only [finish, hr, List.length_singleton]
  · intro e he hne stk _
    subst he
    refine ⟨1, Nat.le_refl _, ?_⟩
    rw [stepsTo_one (s := ⟨pc, pre ++ stk⟩) hI, hx]
    cases r' with
    | ok w' => simp [Except.map] at hr
    | error e' =>
      simp only [Except.map, Except.error.injEq] at hr
      subst hr
      exact finish_err hne

/-- A single instruction that pops `pre` and pushes `erase w`. -/
theorem simK_next {P : List Value → Prop} {E : Env} {pc : Nat} {I : Instr} {pre : List Value}
    {w : Value}
    (hI : E.prog[pc]? = some I)
    (hx : ∀ stk, exec1 E ⟨pc, pre ++ stk⟩ I = .next ⟨pc + 1, erase w :: stk⟩)
    (cw : Canonical w) :
    SimK P E pc [I] pre (.ok w) := by
  constructor
  · intro v hv
    cases hv
    exact fun stk _ => ⟨cw, 1, Nat.le_refl _, by rw [stepsTo_one (s := ⟨pc, pre ++ stk⟩) hI, hx]; rfl⟩
  · intro e he; cases he

/-- No instruction: the value on top already is the erased result. -/
theorem simK_nil {P : List Value → Prop} {E : Env} {pc : Nat} {x : Value} {r : Result Value}
    (hr : r.map erase = .ok (erase x)) (hc : ∀ w, r = .ok w → Canonical w) :
    SimK P E pc [] [erase x] r := by
  constructor
  · intro w hw
    subst hw
    simp only [Except.map, Except.ok.injEq] at hr
    exact fun stk _ => ⟨hc w rfl, 0, Nat.le_refl _, by rw [hr]; rfl⟩
  · intro e he
    subst he
    simp [Except.map] at hr

theorem simL_nil {P : List Value → Prop} {E : Env} {base : Nat} : SimL P E base [] (.ok []) := by
  constructor
  · intro vs hvs
    cases hvs
    exact fun stk _ => ⟨by simp, 0, Nat.le_refl _, by simp [stepsTo]⟩
  · intro e he; cases he

/-- The next element runs on the previous one's value. -/
theorem simL_cons {P P' : List Value → Prop} {E : Env} {base : Nat} {b : List Instr}
    {bs : List (List Instr)} {rx : Result Value} {rs : Result (List Value)}
    (hx : Sim P E base b rx) (hs : SimL P' E (base + b.length) bs rs)
    (hP : ∀ v stk, P stk → P' (erase v :: stk)) :
    SimL P E base (b :: bs) (rx >>= fun v => rs >>= fun vs => pure (v :: vs)) := by
  constructor
  · intro ws hws
    obtain ⟨v, hv, h'⟩ := except_bind_ok_iff.1 hws
    obtain ⟨vs, hvs, h''⟩ := except_bind_ok_iff.1 h'
    simp only [pure, Except.pure, Except.ok.injEq] at h''
    subst h''
    intro stk hst
    obtain ⟨cv, n₁, hn₁, h₁⟩ := hx.ok v hv stk hst
    obtain ⟨cvs, n₂, hn₂, h₂⟩ := hs.ok vs hvs (erase v :: stk) (hP v stk hst)
    refine ⟨fun w hw => ?_, n₁ + n₂, by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact cv
      · exact cvs w hw
    · rw [List.flatten_cons, List.length_append, ← Nat.add_assoc, List.map_cons,
        List.reverse_cons, List.append_assoc]
      exact stepsTo_trans h₁ h₂
  · intro e he hne stk hst
    rcases except_bind_error_iff.1 he with he | ⟨v, hv, h'⟩
    · obtain ⟨n, hn, h⟩ := hx.err e he hne stk hst
      exact ⟨n, by simp only [List.flatten_cons, List.length_append]; omega, h⟩
    · rcases except_bind_error_iff.1 h' with h' | ⟨vs, _, h''⟩
      · obtain ⟨_, n₁, hn₁, h₁⟩ := hx.ok v hv stk hst
        obtain ⟨n₂, hn₂, h₂⟩ := hs.err e h' hne (erase v :: stk) (hP v stk hst)
        exact ⟨n₁ + n₂, by simp only [List.flatten_cons, List.length_append]; omega,
          stepsTo_trans h₁ h₂⟩
      · cases h''

/-! ### Jumping code -/

/-- Jumping code `code` at `base`, its holes filled with `l` (`Compiler.condAt`), simulating
    the result `r` of a condition: on `.ok b` it reaches `l` when `b = on` and its end
    otherwise, with the stack as before; on `.error e` (other than `typeError`) it halts with
    `e`. Both in at most `code.length` steps. Any other result is a type error of Cedar's, which
    the code need not reproduce. -/
structure CSim (P : List Value → Prop) (E : Env) (base : Nat) (code : List Instr) (l : Nat)
    (on : Bool) (r : Result Value) : Prop where
  ok : ∀ b : Bool, r = .ok (.prim (.bool b)) → ∀ stk, P stk → ∃ n ≤ code.length,
    stepsTo E n ⟨base, stk⟩ = .next ⟨if b = on then l else base + code.length, stk⟩
  err : ∀ e, r = .error e → e ≠ .typeError → ∀ stk, P stk → ∃ n ≤ code.length,
    stepsTo E n ⟨base, stk⟩ = .halt (.err e)

theorem csim_typeError {P : List Value → Prop} {E : Env} {base : Nat} {code : List Instr}
    {l : Nat} {on : Bool} : CSim P E base code l on (.error .typeError) :=
  ⟨fun _ h => (by cases h), fun e h hne => (by cases h; exact absurd rfl hne)⟩

/-- The value code of a condition, then one jump on `on` to `l`. -/
theorem csim_leaf {P : List Value → Prop} {E : Env} {base : Nat} {mi : List Instr} {l : Nat}
    {on : Bool} {r : Result Value} (hs : Sim P E base mi r)
    (hj : E.prog[base + mi.length]? = some (if on then .jmpIfTrue l else .jmpIfFalse l)) :
    CSim P E base (mi ++ [if on then .jmpIfTrue l else .jmpIfFalse l]) l on r := by
  constructor
  · intro b hb stk hst
    obtain ⟨-, n, hn, h⟩ := hs.ok _ hb stk hst
    simp only [erase_prim, List.nil_append] at h
    refine ⟨n + 1, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    refine stepsTo_trans h ?_
    rw [stepsTo_one (s := ⟨base + mi.length, _⟩) hj]
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    cases on <;> cases b <;> rfl
  · intro e he hne stk hst
    obtain ⟨n, hn, h⟩ := hs.err e he hne stk hst
    exact ⟨n, by simp only [List.length_append, List.length_singleton]; omega, h⟩

/-! ### Shared values -/

open Cedarc.Compiler (SCtx shift lookupS)

/-- The shared values `ctx` are on `stk`: each recorded expression evaluates to a
    canonical value whose erasure is at its depth. -/
def CtxOK (E : Env) (ctx : SCtx) (stk : List Value) : Prop :=
  ∀ x k, (x, k) ∈ ctx → ∃ v, evaluate x E.req E.es = .ok v ∧ Canonical v ∧ stk[k]? = some (erase v)

theorem ctxOK_nil {E : Env} {stk : List Value} : CtxOK E [] stk := fun _ _ h => by cases h

theorem ctxOK_shift {E : Env} {ctx : SCtx} {stk : List Value} (h : CtxOK E ctx stk) (w : Value) :
    CtxOK E (shift ctx) (w :: stk) := by
  intro x k hm
  simp only [shift, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨⟨x', k'⟩, hm, rfl, rfl⟩ := hm
  obtain ⟨v, h₁, h₂, h₃⟩ := h x' k' hm
  exact ⟨v, h₁, h₂, by simpa using h₃⟩

theorem ctxOK_cons {E : Env} {ctx : SCtx} {stk : List Value} {x : Expr} {v : Value}
    (h : CtxOK E ctx stk) (hv : evaluate x E.req E.es = .ok v) (cv : Canonical v) :
    CtxOK E ((x, 0) :: shift ctx) (erase v :: stk) := by
  intro y k hm
  rcases List.mem_cons.1 hm with he | hm
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨v, hv, cv, rfl⟩
  · exact ctxOK_shift h _ y k hm

theorem lookupS_mem {ctx : SCtx} {x : Expr} {k : Nat} (h : lookupS ctx x = some k) : (x, k) ∈ ctx := by
  simp only [lookupS, Option.map_eq_some_iff] at h
  obtain ⟨⟨y, k'⟩, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have he := List.find?_some hf
  simp only [beq_iff_eq] at he
  subst he
  exact hm

/-! ### Typing facts

The merged typing records, for an environment `env`, what `typeOf` returns at
each node `env` evaluates (`Thm/MergedTyping/Agree.lean`). On a request in
`env` this gives what the induction needs: the lifted typed expression is well
typed and evaluates like the node (`typed_facts`); an operand typed `ff` (`tt`)
evaluates to `false` (`true`) or to an error, so the code the walk marked dead
in `env` is not reached (`typed_bool`); and the combinators consult the
operands the walk keeps (`typeOfAnd_right` and the like). -/

open Cedarc.Merged Cedarc.Proof.Merged

theorem typed_facts {env : TypeEnv} {req : Request} {es : Entities} {x : Expr}
    {c c' : Capabilities} {tx : TypedExpr}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (h : typeOf (subst env x) c env = .ok (tx, c')) :
    TypedExpr.WellTyped env tx.liftBoolTypes ∧
    evaluate tx.liftBoolTypes.toExpr req es = evaluate x req es ∧
    (evaluate x req es = .ok (.prim (.bool true)) → CapabilitiesInvariant c' req es) ∧
    ∃ v, EvaluatesTo x req es v ∧ InstanceOfType env v tx.typeOf := by
  have hs := type_of_is_sound hcap henv h
  refine ⟨typechecked_is_well_typed_after_lifting h, ?_, ?_, ?_⟩
  · rw [← type_lifting_preserves_expr, ← type_of_preserves_evaluation_results hcap henv h,
      eval_subst henv]
  · intro ht; exact hs.1 (by rw [eval_subst henv]; exact ht)
  · obtain ⟨v, hv, hi⟩ := hs.2
    refine ⟨v, ?_, hi⟩
    unfold EvaluatesTo at hv ⊢
    rwa [eval_subst henv] at hv

/-- The boolean an operand typed `ff` or `tt` evaluates to. -/
theorem typed_bool {env : TypeEnv} {req : Request} {es : Entities} {x : Expr}
    {c c' : Capabilities} {tx : TypedExpr} {b : Bool}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es)
    (h : typeOf (subst env x) c env = .ok (tx, c'))
    (hb : evaluate x req es = .ok (.prim (.bool b))) :
    (tx.typeOf = .bool .ff → b = false) ∧ (tx.typeOf = .bool .tt → b = true) := by
  obtain ⟨v, hv, hi⟩ := (typed_facts henv hcap h).2.2.2
  have hv' : v = .prim (.bool b) := by
    unfold EvaluatesTo at hv
    rw [hb] at hv
    rcases hv with h | h | h | h <;> cases h
    rfl
  subst hv'
  refine ⟨fun hff => ?_, fun htt => ?_⟩
  · rw [hff] at hi; simpa using instance_of_ff_is_false hi
  · rw [htt] at hi; simpa using instance_of_tt_is_true hi

theorem typeOfAnd_right {r₁ : TypedExpr × Capabilities} {r₂ : ResultType}
    {r : TypedExpr × Capabilities} (h : typeOfAnd r₁ r₂ = .ok r) (hn : r₁.1.typeOf ≠ .bool .ff) :
    ∃ r', r₂ = .ok r' := by
  cases r₂ with
  | ok r' => exact ⟨r', rfl⟩
  | error e =>
    exfalso
    unfold typeOfAnd at h
    split at h <;> simp_all [err, bind, Except.bind]

theorem typeOfOr_right {r₁ : TypedExpr × Capabilities} {r₂ : ResultType}
    {r : TypedExpr × Capabilities} (h : typeOfOr r₁ r₂ = .ok r) (hn : r₁.1.typeOf ≠ .bool .tt) :
    ∃ r', r₂ = .ok r' := by
  cases r₂ with
  | ok r' => exact ⟨r', rfl⟩
  | error e =>
    exfalso
    unfold typeOfOr at h
    split at h <;> simp_all [err, bind, Except.bind]

theorem typeOfIf_then {r₁ : TypedExpr × Capabilities} {r₂ r₃ : ResultType}
    {r : TypedExpr × Capabilities} (h : typeOfIf r₁ r₂ r₃ = .ok r) (hn : r₁.1.typeOf ≠ .bool .ff) :
    ∃ r', r₂ = .ok r' := by
  cases r₂ with
  | ok r' => exact ⟨r', rfl⟩
  | error e =>
    exfalso
    unfold typeOfIf at h
    split at h <;> simp_all [err, bind, Except.bind]

theorem typeOfIf_else {r₁ : TypedExpr × Capabilities} {r₂ r₃ : ResultType}
    {r : TypedExpr × Capabilities} (h : typeOfIf r₁ r₂ r₃ = .ok r) (hn : r₁.1.typeOf ≠ .bool .tt) :
    ∃ r', r₃ = .ok r' := by
  cases r₃ with
  | ok r' => exact ⟨r', rfl⟩
  | error e =>
    exfalso
    unfold typeOfIf at h
    split at h
    · simp_all
    · simp_all [bind, Except.bind]
    · cases r₂ <;> simp_all [bind, Except.bind]
    · simp_all [err]

theorem typeOfUnaryApp_shape {op : UnaryOp} {ty : TypedExpr} {r : TypedExpr × Capabilities}
    (h : typeOfUnaryApp op ty = .ok r) : ∃ T, r.1 = .unaryApp op ty T := by
  unfold typeOfUnaryApp at h
  split at h <;> simp only [ok, err, Function.comp_apply, Except.ok.injEq, reduceCtorEq] at h <;>
    (subst h; exact ⟨_, rfl⟩)

theorem typeOfBinaryApp_shape {op : BinaryOp} {ty₁ ty₂ : TypedExpr} {x₁ x₂ : Expr}
    {c : Capabilities} {env : TypeEnv} {r : TypedExpr × Capabilities}
    (h : typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c env = .ok r) : ∃ T, r.1 = .binaryApp op ty₁ ty₂ T := by
  unfold typeOfBinaryApp at h
  split at h
  all_goals first
    | (simp only [ok, err, Except.ok.injEq, reduceCtorEq] at h; subst h; exact ⟨_, rfl⟩)
    | (unfold typeOfEq at h
       repeat' split at h
       all_goals (simp only [ok, err, Function.comp_apply, Except.ok.injEq, reduceCtorEq] at h
                  try (subst h; exact ⟨_, rfl⟩)))
    | (obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
       simp only [ok, Except.ok.injEq] at h; subst h; exact ⟨_, rfl⟩)
    | (simp only [err, reduceCtorEq] at h)

theorem typeOfCall_shape {xfn : ExtFun} {tys : List TypedExpr} {xs : List Expr}
    {r : TypedExpr × Capabilities} (h : typeOfCall xfn tys xs = .ok r) :
    ∃ T, r.1 = .call xfn tys T := by
  unfold typeOfCall at h
  split at h
  all_goals first
    | (simp only [ok, err, Except.ok.injEq, reduceCtorEq] at h; subst h; exact ⟨_, rfl⟩)
    | (obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
       simp only [ok, Except.ok.injEq] at h; subst h; exact ⟨_, rfl⟩)
    | (unfold typeOfIsInRange at h
       repeat' split at h
       all_goals (simp only [ok, err, Except.ok.injEq, reduceCtorEq] at h
                  try (subst h; exact ⟨_, rfl⟩)))
    | (simp only [err, reduceCtorEq] at h)

/-- The elements of a list typed by `justType`. -/
theorem mapM_justType {f : Expr → ResultType} :
    ∀ {xs : List Expr} {tys : List TypedExpr}, xs.mapM (fun x => justType (f x)) = .ok tys →
      List.Forall₂ (fun x ty => ∃ c', f x = .ok (ty, c')) xs tys
  | [], tys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | x :: xs, tys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨ty, hx, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨tys', hxs, h⟩ := except_bind_ok_iff.1 h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine .cons ?_ (mapM_justType hxs)
    unfold justType at hx
    cases hf : f x with
    | error e => rw [hf] at hx; cases hx
    | ok r => rw [hf] at hx; cases hx; exact ⟨r.2, rfl⟩

/-- On a request in `env`, typed list elements evaluate like their lifted typed
    expressions, which are well typed. -/
theorem mapM_typed_eval {env : TypeEnv} {req : Request} {es : Entities} {c : Capabilities}
    (henv : InstanceOfWellFormedEnvironment req es env) (hcap : CapabilitiesInvariant c req es) :
    ∀ {xs : List Expr} {tys : List TypedExpr},
      List.Forall₂ (fun x ty => ∃ c', typeOf (subst env x) c env = .ok (ty, c')) xs tys →
      (tys.map TypedExpr.liftBoolTypes).mapM (fun t => evaluate t.toExpr req es) =
        xs.mapM (fun x => evaluate x req es) ∧
      ∀ t ∈ tys.map TypedExpr.liftBoolTypes, TypedExpr.WellTyped env t
  | _, _, .nil => ⟨rfl, by simp⟩
  | x :: xs, ty :: tys, .cons ⟨c', hx⟩ hs => by
    obtain ⟨hwt, heq, -⟩ := typed_facts henv hcap hx
    obtain ⟨ih₁, ih₂⟩ := mapM_typed_eval henv hcap hs
    refine ⟨by rw [List.map_cons, List.mapM_cons, List.mapM_cons, heq, ih₁], fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hwt
    · exact ih₂ t ht

/-! ### The typing tree's children -/

theorem kid_get {ts : List ATree} {k i : Nat} {t : ATree} (hk : ts[k]? = some t) :
    (ts.map (·.kid i))[k]? = some (t.kid i) := by
  simp [hk]

theorem kid_of_drop {t : ATree} {i : Nat} {a : ATree} {rest : List ATree}
    (h : t.kids.drop i = a :: rest) : t.kid i = a ∧ t.kids.drop (i + 1) = rest := by
  have h₀ : t.kids[i]? = some a := by
    have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  refine ⟨?_, ?_⟩
  · simp [ATree.kid, List.getD_eq_getElem?_getD, h₀]
  · rw [show t.kids.drop (i + 1) = (t.kids.drop i).drop 1 by simp [List.drop_drop], h]
    rfl

/-- A node the merged typing of environment `k` reaches is not dead everywhere. -/
theorem merge_live {env : TypeEnv} {x : Expr} {ts : List ATree} {k : Nat} {c : Capabilities}
    (hk : ts[k]? = some (atype env x c)) : (merge x ts).deadEverywhere = false := by
  simp only [MTypedExpr.deadEverywhere, merge_anns]
  rw [List.all_eq_false]
  exact ⟨_, List.mem_map.2 ⟨_, List.mem_of_getElem? hk, rfl⟩, by simp [atype_sann, slimAnn]⟩

theorem atype_ite {env : TypeEnv} {x₁ x₂ x₃ : Expr} {c c₁ : Capabilities} {ty₁ : TypedExpr}
    (h₁ : typeOf (subst env x₁) c env = .ok (ty₁, c₁)) :
    (atype env (.ite x₁ x₂ x₃) c).kid 0 = atype env x₁ c ∧
    (ty₁.typeOf ≠ .bool .ff → (atype env (.ite x₁ x₂ x₃) c).kid 1 = atype env x₂ (c ∪ c₁)) ∧
    (ty₁.typeOf ≠ .bool .tt → (atype env (.ite x₁ x₂ x₃) c).kid 2 = atype env x₃ c) := by
  rw [atype]
  simp only [atype_res, h₁]
  refine ⟨rfl, fun hn => ?_, fun hn => ?_⟩ <;> simp only [ATree.kid, ATree.kids] <;>
    rfl

theorem atype_and {env : TypeEnv} {x₁ x₂ : Expr} {c c₁ : Capabilities} {ty₁ : TypedExpr}
    (h₁ : typeOf (subst env x₁) c env = .ok (ty₁, c₁)) :
    (atype env (.and x₁ x₂) c).kid 0 = atype env x₁ c ∧
    (ty₁.typeOf ≠ .bool .ff → (atype env (.and x₁ x₂) c).kid 1 = atype env x₂ (c ∪ c₁)) := by
  rw [atype]
  simp only [atype_res, h₁]
  refine ⟨rfl, fun hn => ?_⟩
  simp only [ATree.kid, ATree.kids]
  rfl

theorem atype_or {env : TypeEnv} {x₁ x₂ : Expr} {c c₁ : Capabilities} {ty₁ : TypedExpr}
    (h₁ : typeOf (subst env x₁) c env = .ok (ty₁, c₁)) :
    (atype env (.or x₁ x₂) c).kid 0 = atype env x₁ c ∧
    (ty₁.typeOf ≠ .bool .tt → (atype env (.or x₁ x₂) c).kid 1 = atype env x₂ c) := by
  rw [atype]
  simp only [atype_res, h₁]
  refine ⟨rfl, fun hn => ?_⟩
  simp only [ATree.kid, ATree.kids]
  rfl

theorem atypeRec_snd (env : TypeEnv) (c : Capabilities) :
    ∀ (axs : List (Attr × Expr)), (atypeRec env axs c).map Prod.snd = atypeList env (axs.map Prod.snd) c
  | [] => by simp [atypeRec, atypeList]
  | (a, x) :: axs => by simp [atypeRec, atypeList, atypeRec_snd env c axs]

theorem mergeRec_snd (ts : List ATree) :
    ∀ (axs : List (Attr × Expr)) (i : Nat),
      (mergeRec axs ts i).map Prod.snd = mergeList (axs.map Prod.snd) ts i
  | [], _ => by simp [mergeRec, mergeList]
  | (a, x) :: axs, i => by simp [mergeRec, mergeList, mergeRec_snd ts axs (i + 1)]

theorem mergeRec_fst (ts : List ATree) :
    ∀ (axs : List (Attr × Expr)) (i : Nat), (mergeRec axs ts i).map Prod.fst = axs.map Prod.fst
  | [], _ => by simp [mergeRec]
  | (a, x) :: axs, i => by simp [mergeRec, mergeRec_fst ts axs (i + 1)]

theorem mergeList_length (ts : List ATree) :
    ∀ (xs : List Expr) (i : Nat), (mergeList xs ts i).length = xs.length
  | [], _ => by simp [mergeList]
  | x :: xs, i => by simp [mergeList, mergeList_length ts xs (i + 1)]

theorem atypeList_cons (env : TypeEnv) (x : Expr) (xs : List Expr) (c : Capabilities) :
    atypeList env (x :: xs) c = atype env x c :: atypeList env xs c := by
  rw [atypeList]

/-- The only merged list that is a single literal is the merge of that literal. -/
theorem mergeList_lit {xs : List Expr} {ts : List ATree} {i : Nat} {p : Prim}
    {a : List Merged.Ann} (h : mergeList xs ts i = [.lit p a]) : xs = [.lit p] := by
  match xs, h with
  | [x], h =>
    simp only [mergeList, List.cons.injEq, and_true] at h
    cases x <;> simp [merge] at h
    obtain ⟨rfl, -⟩ := h; rfl
  | [], h => simp [mergeList] at h
  | _ :: _ :: _, h => simp [mergeList] at h

/-! ### Compiler correctness -/

/-- The correctness statement for one expression, as used by the induction: for a
    request in `env` (fixed by `E`), if environment `k`'s typing tree of `x`
    under capabilities `c` that hold is in `ts` and types `x`, the code of the
    merged typing simulates `evaluate x`. -/
abbrev ExprCorrect (env : TypeEnv) (E : Env) (x : Expr) : Prop :=
  ∀ {ctx : SCtx} {c : Capabilities} {ts : List ATree} {k : Nat} {tx : TypedExpr} {c' : Capabilities}
    {lits : Array Lit} {base : Nat} {lits' : Array Lit} {code : List Instr},
    ts[k]? = some (atype env x c) → typeOf (subst env x) c env = .ok (tx, c') →
    CapabilitiesInvariant c E.req E.es →
    compileAtL lits base (merge x ts) ctx = .ok (lits', code) → CodeAt E.prog base code →
    lits'.toList <+: E.lits.toList → Sim (CtxOK E ctx) E base code (evaluate x E.req E.es)

/-- `ExprCorrect` for the jumping code of a condition (`condAtL`), its holes filled with
    any target `l`. -/
abbrev CondCorrect (env : TypeEnv) (E : Env) (x : Expr) : Prop :=
  ∀ {ctx : SCtx} {c : Capabilities} {ts : List ATree} {k : Nat} {tx : TypedExpr} {c' : Capabilities}
    {lits : Array Lit} {base : Nat} {lits' : Array Lit} {code : List Compiler.Slot} {on : Bool}
    {l : Nat},
    ts[k]? = some (atype env x c) → typeOf (subst env x) c env = .ok (tx, c') →
    CapabilitiesInvariant c E.req E.es →
    condAtL lits base (merge x ts) ctx on = .ok (lits', code) →
    CodeAt E.prog base (Compiler.fill l code) →
    lits'.toList <+: E.lits.toList →
    CSim (CtxOK E ctx) E base (Compiler.fill l code) l on (evaluate x E.req E.es)

/-- `ExprCorrect` for the code of the node itself (`nodeL`), its children
    compiled with `compileAtL`. -/
abbrev NodeCorrect (env : TypeEnv) (E : Env) (x : Expr) : Prop :=
  ∀ {ctx : SCtx} {c : Capabilities} {ts : List ATree} {k : Nat} {tx : TypedExpr} {c' : Capabilities}
    {lits : Array Lit} {base : Nat} {lits' : Array Lit} {code : List Instr},
    ts[k]? = some (atype env x c) → typeOf (subst env x) c env = .ok (tx, c') →
    CapabilitiesInvariant c E.req E.es →
    nodeL lits base (merge x ts) ctx = .ok (lits', code) → CodeAt E.prog base code →
    lits'.toList <+: E.lits.toList → Sim (CtxOK E ctx) E base code (evaluate x E.req E.es)

/-- List compilation is correct when each element's compilation is. -/
theorem compileList_correct {env : TypeEnv} {E : Env} {c : Capabilities}
    (hcap : CapabilitiesInvariant c E.req E.es) :
    ∀ (xs : List Expr), (∀ x ∈ xs, ExprCorrect env E x) →
    ∀ {ctx : SCtx} {ts : List ATree} {k i : Nat} {t : ATree} {lits : Array Lit} {base : Nat}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      ts[k]? = some t → t.kids.drop i = atypeList env xs c →
      (∀ x ∈ xs, ∃ r, typeOf (subst env x) c env = .ok r) →
      compileListL (mergeList xs ts i) base lits ctx = .ok (bodies, base', lits') →
      CodeAt E.prog base bodies.flatten → lits'.toList <+: E.lits.toList →
      SimL (CtxOK E ctx) E base bodies (xs.mapM (fun x => evaluate x E.req E.es))
  | [], _, ctx, ts, k, i, t, lits, base, bodies, base', lits', _, _, _, h, _, _ => by
    rw [mergeList, compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact simL_nil
  | x :: xs, ih, ctx, ts, k, i, t, lits, base, bodies, base', lits', hk, hdrop, hty, h, hcode, hpre => by
    rw [mergeList] at h
    obtain ⟨l₁, b, hb, bs, hbs, rfl⟩ := compileListL_cons_ok.1 h
    rw [List.flatten_cons, CodeAt_append] at hcode
    have hp := (compileListL_state hbs).2.1
    rw [atypeList_cons] at hdrop
    have hkid := kid_of_drop hdrop
    obtain ⟨⟨tx, c'⟩, hx⟩ := hty x (by simp)
    rw [List.mapM_cons]
    exact simL_cons (ih x (by simp) (by rw [kid_get hk, hkid.1]) hx hcap hb hcode.1 (hp.trans hpre))
      (compileList_correct hcap xs (fun y hy => ih y (List.mem_cons_of_mem _ hy)) hk hkid.2
        (fun y hy => hty y (List.mem_cons_of_mem _ hy)) hbs hcode.2 hpre)
      (fun v stk h => ctxOK_shift h _)

theorem lit_eval {x : TypedExpr} {req : Request} {es : Entities} {v : Value}
    (hv : evaluate x.toExpr req es = .ok v) : ∀ p t, x = .lit p t → v = .prim p := by
  intro p t h
  subst h
  rw [TypedExpr.toExpr, evaluate] at hv
  cases hv
  rfl

theorem elems_typed {env : TypeEnv} {c : Capabilities} {xs : List Expr} {tys : List TypedExpr}
    (h : (xs.map (subst env)).mapM₁ (fun x => justType (typeOf x.val c env)) = .ok tys) :
    List.Forall₂ (fun x ty => ∃ c', typeOf (subst env x) c env = .ok (ty, c')) xs tys := by
  rw [List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), mapM_map] at h
  simp only [Function.comp_def] at h
  exact mapM_justType (f := fun x => typeOf (subst env x) c env) h

theorem fields_typed {env : TypeEnv} {c : Capabilities} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × TypedExpr)},
      axs.mapM (fun p => (typeOf (subst env p.2) c env).map fun r => (p.1, r.1)) = .ok atys →
      ∀ x ∈ axs.map Prod.snd, ∃ r, typeOf (subst env x) c env = .ok r
  | [], _, _, x, hx => by cases hx
  | (a, y) :: axs, atys, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨_, hy, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨_, hys, -⟩ := except_bind_ok_iff.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hr : typeOf (subst env x) c env with
      | error e => simp [hr, Except.map] at hy
      | ok r => exact ⟨r, rfl⟩
    · exact fields_typed hys x hx

/-- `Compiler.isTrue` holds only of the merge of the literal `true` and of a
    node the typing decides is `true`. -/
theorem isTrue_merge {x : Expr} {ts : List ATree} (h : Compiler.isTrue (merge x ts) = true) :
    x = .lit (.bool true) ∨ Compiler.foldB (merge x ts) = some true := by
  unfold Compiler.isTrue at h
  split at h
  · rename_i anns heq
    cases x with
    | lit p =>
      simp only [merge, MTypedExpr.lit.injEq] at heq
      exact .inl (by rw [heq.1])
    | _ => simp [merge] at heq
  · exact .inr (by simpa using h)

/-- `Compiler.isFalse` holds only of the merge of the literal `false` and of a
    node the typing decides is `false`. -/
theorem isFalse_merge {x : Expr} {ts : List ATree} (h : Compiler.isFalse (merge x ts) = true) :
    x = .lit (.bool false) ∨ Compiler.foldB (merge x ts) = some false := by
  unfold Compiler.isFalse at h
  split at h
  · rename_i anns heq
    cases x with
    | lit p =>
      simp only [merge, MTypedExpr.lit.injEq] at heq
      exact .inl (by rw [heq.1])
    | _ => simp [merge] at heq
  · exact .inr (by simpa using h)

/-! ### Shared subexpressions

`compileAt` shares a node `s` of the leftmost path of `merge x ts`. Such an `s`
is the merge of a subexpression `y` of `x` that is typed in the same
environment and capabilities as `x` (it is evaluated first), and whose error is
`x`'s (`leftPath_merge`). -/

mutual
theorem untyped_merge : ∀ (x : Expr) (ts : List ATree), MTypedExpr.untyped (merge x ts) = x
  | .lit _, _ | .var _, _ => by simp [merge, MTypedExpr.untyped]
  | .ite a b c, ts => by simp [merge, MTypedExpr.untyped, untyped_merge a, untyped_merge b, untyped_merge c]
  | .and a b, ts | .or a b, ts | .binaryApp _ a b, ts => by
    simp [merge, MTypedExpr.untyped, untyped_merge a, untyped_merge b]
  | .unaryApp _ a, ts | .getAttr a _, ts | .hasAttr a _, ts | .extHasAttr a _ _, ts => by
    simp [merge, MTypedExpr.untyped, untyped_merge a]
  | .set xs, ts | .call _ xs, ts => by simp [merge, MTypedExpr.untyped, untypedList_merge xs ts 0]
  | .record axs, ts => by simp [merge, MTypedExpr.untyped, untypedRec_merge axs ts 0]

theorem untypedList_merge : ∀ (xs : List Expr) (ts : List ATree) (i : Nat),
    MTypedExpr.untypedList (mergeList xs ts i) = xs
  | [], _, _ => by simp [mergeList, MTypedExpr.untypedList]
  | x :: xs, ts, i => by simp [mergeList, MTypedExpr.untypedList, untyped_merge x, untypedList_merge xs ts (i + 1)]

theorem untypedRec_merge : ∀ (axs : List (Attr × Expr)) (ts : List ATree) (i : Nat),
    MTypedExpr.untypedRec (mergeRec axs ts i) = axs
  | [], _, _ => by simp [mergeRec, MTypedExpr.untypedRec]
  | (a, x) :: axs, ts, i => by
    simp [mergeRec, MTypedExpr.untypedRec, untyped_merge x, untypedRec_merge axs ts (i + 1)]
end

/-- What a first child `y` of `x` shares with `x`: it is smaller; its typing
    trees are those of `x` through `f`, which keeps a dead tree dead and takes
    the walk's tree of `x` to that of `y` in the same capabilities, where `x`
    types; and an error of `y` is `x`'s. -/
structure FirstOf (x y : Expr) (ts ts' : List ATree) : Prop where
  lt : sizeOf y < sizeOf x
  map : ∃ f : ATree → ATree, ts' = ts.map f ∧ f ATree.dead = ATree.dead ∧
    ∀ (env : TypeEnv) (c : Capabilities) (r : TypedExpr × Capabilities),
      typeOf (subst env x) c env = .ok r →
      f (atype env x c) = atype env y c ∧ ∃ r', typeOf (subst env y) c env = .ok r'
  err : ∀ req es e, evaluate y req es = .error e → evaluate x req es = .error e

theorem FirstOf.typed {env : TypeEnv} {x y : Expr} {ts ts' : List ATree} (h : FirstOf x y ts ts')
    (c : Capabilities) (k : Nat) (r : TypedExpr × Capabilities)
    (hk : ts[k]? = some (atype env x c)) (ht : typeOf (subst env x) c env = .ok r) :
    ts'[k]? = some (atype env y c) ∧ ∃ r', typeOf (subst env y) c env = .ok r' := by
  obtain ⟨f, rfl, -, hf⟩ := h.map
  obtain ⟨h₁, h₂⟩ := hf env c r ht
  exact ⟨by simp [hk, h₁], h₂⟩

theorem FirstOf.trans {x y z : Expr} {ts ts' ts'' : List ATree}
    (h₁ : FirstOf x y ts ts') (h₂ : FirstOf y z ts' ts'') : FirstOf x z ts ts'' := by
  obtain ⟨f, rfl, hd, hf⟩ := h₁.map
  obtain ⟨g, rfl, hd', hg⟩ := h₂.map
  refine ⟨by have := h₁.lt; have := h₂.lt; omega, ⟨g ∘ f, by simp, by simp [hd, hd'], ?_⟩,
    fun req es e h => h₁.err req es e (h₂.err req es e h)⟩
  intro env c r ht
  obtain ⟨e₁, r', ht'⟩ := hf env c r ht
  obtain ⟨e₂, ht''⟩ := hg env c r' ht'
  exact ⟨by simp [e₁, e₂], ht''⟩

theorem dead_kid0 : ATree.dead.kid 0 = ATree.dead := by
  simp [ATree.kid, ATree.dead, ATree.kids]

/-- The first child, through `(·.kid 0)`. -/
theorem firstOf_kid {x y : Expr} {ts : List ATree}
    (hsz : sizeOf y < sizeOf x)
    (hty : ∀ (env : TypeEnv) (c : Capabilities) (r : TypedExpr × Capabilities),
      typeOf (subst env x) c env = .ok r →
      (atype env x c).kid 0 = atype env y c ∧ ∃ r', typeOf (subst env y) c env = .ok r')
    (herr : ∀ req es e, evaluate y req es = .error e → evaluate x req es = .error e) :
    FirstOf x y ts (ts.map (·.kid 0)) :=
  ⟨hsz, ⟨(·.kid 0), rfl, dead_kid0, hty⟩, herr⟩

theorem err_bind {α β : Type} {x : Except Error α} {f : α → Except Error β} {e : Error}
    (h : x = .error e) : (x >>= f) = .error e := by
  rw [h]; rfl

theorem err_as {r : Result Value} {e : Error} (h : r = .error e) :
    (r.as Bool) = .error e := by
  rw [h]; rfl

theorem mapM_cons_err {α β : Type} {f : α → Except Error β} {x : α} {xs : List α} {e : Error}
    (h : f x = .error e) : (x :: xs).mapM f = .error e := by
  rw [List.mapM_cons, h]; rfl

theorem typed_head {env : TypeEnv} {c : Capabilities} {y : Expr} {ys : List Expr} {tys : List TypedExpr}
    (h : ((y :: ys).map (subst env)).mapM₁ (fun x => justType (typeOf x.val c env)) = .ok tys) :
    ∃ r, typeOf (subst env y) c env = .ok r := by
  have hf := elems_typed h
  cases hf with
  | cons h₁ _ => obtain ⟨c', h₁⟩ := h₁; exact ⟨_, h₁⟩

/-- The nodes of the leftmost path of a merged typing. -/
theorem leftPath_merge : ∀ {x : Expr} {ts : List ATree} {s : MTypedExpr},
    s ∈ Compiler.leftPath (merge x ts) → ∃ y ts', s = merge y ts' ∧ FirstOf x y ts ts'
  | x, ts, s, h => by
    -- the first child
    obtain ⟨y, hy, hp⟩ : ∃ y, FirstOf x y ts (ts.map (·.kid 0)) ∧
        Compiler.leftPath (merge x ts) = merge y (ts.map (·.kid 0)) ::
          Compiler.leftPath (merge y (ts.map (·.kid 0))) := by
      match x, h with
      | .ite a b d, _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_as he]; rfl), by simp [merge, Compiler.leftPath]⟩
        rw [subst_ite, typeOf] at ht
        obtain ⟨⟨ty₁, c₁⟩, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨(atype_ite (x₂ := b) (x₃ := d) h₁).1, _, h₁⟩
      | .and a b, _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_as he]; rfl), by simp [merge, Compiler.leftPath]⟩
        rw [subst_and, typeOf] at ht
        obtain ⟨⟨ty₁, c₁⟩, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨(atype_and (x₂ := b) h₁).1, _, h₁⟩
      | .or a b, _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_as he]; rfl), by simp [merge, Compiler.leftPath]⟩
        rw [subst_or, typeOf] at ht
        obtain ⟨⟨ty₁, c₁⟩, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨(atype_or (x₂ := b) h₁).1, _, h₁⟩
      | .unaryApp op a, _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_bind he]), by simp [merge, Compiler.leftPath]⟩
        rw [subst_unaryApp, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, _, h₁⟩
      | .binaryApp op a b, _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_bind he]), by simp [merge, Compiler.leftPath]⟩
        rw [subst_binaryApp, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, _, h₁⟩
      | .getAttr a at', _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_bind he]), by simp [merge, Compiler.leftPath]⟩
        rw [subst_getAttr, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, _, h₁⟩
      | .hasAttr a at', _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_bind he]), by simp [merge, Compiler.leftPath]⟩
        rw [subst_hasAttr, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, _, h₁⟩
      | .extHasAttr a at' ats, _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by rw [evaluate, err_bind he]), by simp [merge, Compiler.leftPath]⟩
        rw [subst_extHasAttr, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, _, h₁⟩
      | .set (a :: ats), _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by
            rw [eval_set, mapM_cons_err (f := fun x => evaluate x req es) he]; rfl),
          by simp [merge, mergeList, Compiler.leftPath]⟩
        rw [subst_set, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, typed_head h₁⟩
      | .call f (a :: ats), _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by
            rw [eval_call, mapM_cons_err (f := fun x => evaluate x req es) he]; rfl),
          by simp [merge, mergeList, Compiler.leftPath]⟩
        rw [subst_call, typeOf] at ht
        obtain ⟨_, h₁, -⟩ := except_bind_ok_iff.1 ht
        exact ⟨by rw [atype]; rfl, typed_head h₁⟩
      | .record ((at', a) :: ats), _ =>
        refine ⟨a, firstOf_kid (by simp; omega) (fun env c r ht => ?_)
          (fun req es e he => by
            rw [eval_record, List.map_cons, mapM_cons_err (f := fun x => evaluate x req es) he]; rfl),
          by simp [merge, mergeRec, Compiler.leftPath]⟩
        rw [subst_record, typeOf] at ht
        obtain ⟨atys, hatys, -⟩ := except_bind_ok_iff.1 ht
        rw [List.mapM₂_eq_mapM (fun (p : Attr × Expr) =>
          Except.map (fun r => (p.1, r.1)) (typeOf p.2 c env)), mapM_map] at hatys
        simp only [Function.comp_def] at hatys
        exact ⟨by rw [atype]; rfl, fields_typed hatys a (by simp)⟩
      | .lit _, h | .var _, h | .set [], h | .call _ [], h | .record [], h =>
        simp [merge, mergeList, mergeRec, Compiler.leftPath] at h
    rw [hp, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨y, _, rfl, hy⟩
    · have := hy.lt
      obtain ⟨z, ts'', rfl, hz⟩ := leftPath_merge h
      exact ⟨z, ts'', rfl, hy.trans hz⟩
  termination_by x => sizeOf x

/-- A shared node: a copy of its value. -/
theorem sim_dup {E : Env} {ctx : SCtx} {x : Expr} {j base : Nat} (hm : (x, j) ∈ ctx)
    (hI : E.prog[base]? = some (.dup j)) :
    Sim (CtxOK E ctx) E base [.dup j] (evaluate x E.req E.es) := by
  constructor
  · intro v hv stk hs
    obtain ⟨v', hv', cv', hj⟩ := hs x j hm
    rw [hv] at hv'
    cases hv'
    refine ⟨cv', 1, Nat.le_refl _, ?_⟩
    rw [stepsTo_one (s := ⟨base, [] ++ stk⟩) hI]
    simp [exec1, hj, push]
  · intro e he _ stk hs
    obtain ⟨v', hv', -⟩ := hs x j hm
    rw [he] at hv'; cases hv'

/-- `let s₁ in … let sₙ in m`: each `sᵢ` runs, its value stays under the code
    that follows, which reads it, and `nip` drops it at the end. -/
theorem bind_sim {E : Env} {x : Expr} {m : MTypedExpr} :
    ∀ (cs : List MTypedExpr) {ctx : SCtx} {lits : Array Lit} {base : Nat} {lits' : Array Lit}
      {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      (∀ s ∈ cs, ∀ (ctx' : SCtx) (lits : Array Lit) (base : Nat) (lits' : Array Lit) (code : List Instr),
        compileAtL lits base s ctx' = .ok (lits', code) → CodeAt E.prog base code →
        lits'.toList <+: E.lits.toList → Sim (CtxOK E ctx') E base code (evaluate (MTypedExpr.untyped s) E.req E.es)) →
      (∀ s ∈ cs, ∀ e, evaluate (MTypedExpr.untyped s) E.req E.es = .error e → evaluate x E.req E.es = .error e) →
      (∀ (ctx' : SCtx) (lits : Array Lit) (base : Nat) (lits' : Array Lit) (code : List Instr),
        nodeL lits base m ctx' = .ok (lits', code) → CodeAt E.prog base code →
        lits'.toList <+: E.lits.toList → Sim (CtxOK E ctx') E base code (evaluate x E.req E.es)) →
      bindThenL cs lits base m ctx = .ok (lits', code) → CodeAt E.prog base code →
      lits'.toList <+: E.lits.toList → Sim (CtxOK E ctx) E base code (evaluate x E.req E.es)
  | [], ctx, lits, base, lits', code, _, _, _, hnode, h, hcode, hpre => by
    rw [bindThenL_nil] at h
    exact hnode ctx lits base lits' code h hcode hpre
  | s :: ss, ctx, lits, base, lits', code, hsz, hsim, herr, hnode, h, hcode, hpre => by
    obtain ⟨l₁, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    have hp := bindThenL_lits_prefix (fun y hy => hsz y (List.mem_cons_of_mem _ hy)) h₂
    simp only [CodeAt_append, CodeAt_singleton, List.length_append] at hcode
    obtain ⟨⟨hcs, hcr⟩, hnip⟩ := hcode
    rw [← Nat.add_assoc] at hnip
    have ss_ := hsim s (by simp) ctx lits base l₁ si h₁ hcs (hp.trans hpre)
    have sr := bind_sim ss (ctx := (MTypedExpr.untyped s, 0) :: shift ctx)
      (fun y hy => hsz y (List.mem_cons_of_mem _ hy)) (fun y hy => hsim y (List.mem_cons_of_mem _ hy))
      (fun y hy => herr y (List.mem_cons_of_mem _ hy)) hnode h₂ hcr hpre
    -- the value of `s`
    have hnipstep : ∀ (w u : Value) (stk : List Value),
        stepsTo E 1 ⟨base + si.length + ri.length, w :: u :: stk⟩ =
          .next ⟨base + (si.length + ri.length + 1), w :: stk⟩ := by
      intro w u stk
      rw [stepsTo_one (s := ⟨base + si.length + ri.length, _⟩) hnip]
      simp [exec1]; omega
    constructor
    · intro v hv stk hs
      cases hsv : evaluate (MTypedExpr.untyped s) E.req E.es with
      | error e => rw [herr s (by simp) e hsv] at hv; cases hv
      | ok vs =>
        obtain ⟨cvs, n₁, hn₁, e₁⟩ := ss_.ok vs hsv stk hs
        obtain ⟨cv, n₂, hn₂, e₂⟩ := sr.ok v hv (erase vs :: stk) (ctxOK_cons hs hsv cvs)
        refine ⟨cv, n₁ + (n₂ + 1), by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
        refine stepsTo_trans e₁ (stepsTo_trans e₂ ?_)
        simp only [List.length_append, List.length_singleton]
        rw [show base + si.length + ri.length = base + si.length + ri.length from rfl]
        exact hnipstep _ _ _
    · intro e he hne stk hs
      cases hsv : evaluate (MTypedExpr.untyped s) E.req E.es with
      | error e' =>
        have := herr s (by simp) e' hsv
        rw [he] at this; cases this
        obtain ⟨n, hn, h⟩ := ss_.err e hsv hne stk hs
        exact ⟨n, by simp only [List.length_append, List.length_singleton]; omega, h⟩
      | ok vs =>
        obtain ⟨cvs, n₁, hn₁, e₁⟩ := ss_.ok vs hsv stk hs
        obtain ⟨n₂, hn₂, e₂⟩ := sr.err e he hne (erase vs :: stk) (ctxOK_cons hs hsv cvs)
        exact ⟨n₁ + n₂, by simp only [List.length_append, List.length_singleton]; omega,
          stepsTo_trans e₁ e₂⟩

mutual

/-- A node the typing decides (`foldB`) evaluates to its boolean. -/
theorem foldB_eval {env : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es env) {x : Expr} {ts : List ATree} {k : Nat}
    {c c' : Capabilities} {tx : TypedExpr} {b : Bool}
    (hk : ts[k]? = some (atype env x c)) (hty : typeOf (subst env x) c env = .ok (tx, c'))
    (hcap : CapabilitiesInvariant c req es) (hf : Compiler.foldB (merge x ts) = some b) :
    evaluate x req es = .ok (.prim (.bool b)) := by
  have hmem : slimAnn (some (Except.ok (tx, c'))) ∈ (merge x ts).anns :=
    sann_mem_merge (List.mem_of_getElem? hk) (by rw [atype_ann, hty])
  have key : ∀ b', (merge x ts).anns.all (Compiler.annIs b') = true →
      tx.typeOf = .bool (if b' then .tt else .ff) ∧ safeT tx = true := by
    intro b' hall
    have h := List.all_eq_true.1 hall _ hmem
    rw [annIs_slimAnn] at h
    simp only [annIsR, Bool.and_eq_true] at h
    refine ⟨?_, h.1⟩
    have h2 := h.2
    cases b' <;> split at h2 <;> simp_all
  unfold Compiler.foldB at hf
  split at hf
  · rename_i hall
    cases hf; exact DecisionPath.bool_value henv hcap hty (key true hall).1 (key true hall).2
  · split at hf
    · rename_i hall
      cases hf; exact DecisionPath.bool_value henv hcap hty (key false hall).1 (key false hall).2
    · cases hf

/-- Main lemma: the code of the merged typing, with the shared values `ctx`,
    simulates `evaluate`, for a request of environment `env`. By induction on
    the expression: a shared node is a copy of its value (`sim_dup`); otherwise
    the shared nodes of its leftmost path run first (`bind_sim`), then the node
    (`node_sim`). -/
theorem compileAt_sim {env : TypeEnv} {E : Env}
    (henv : InstanceOfWellFormedEnvironment E.req E.es env) (hin : InputsCanonical E.req E.es) :
    ∀ (x : Expr), ExprCorrect env E x
  | x => by
    intro hk hty hcap hc hcode hpre
    rename_i ctx c ts k tx c' lits base lits' code
    have hd := merge_live hk
    cases hf : Compiler.foldB (merge x ts) with
    | some b =>
      rw [compileAtL_fold hd hf] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [foldB_eval henv hk hty hcap hf]
      exact simK_next (CodeAt_singleton.1 hcode) (fun stk => by simp [exec1, push, erase_prim])
        (canonical_prim _)
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped (merge x ts)) with
    | some j =>
      rw [compileAtL_hit hd hf hl] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [untyped_merge] at hl
      exact sim_dup (lookupS_mem hl) (CodeAt_singleton.1 hcode)
    | none =>
      rw [compileAtL_miss hd hf hl] at hc
      refine bind_sim (x := x) (candsL ctx (merge x ts))
        (fun s hs => Compiler.leftPath_lt (candsL_sub hs)) ?_ ?_
        (fun ctx' lits base lits' code h₁ h₂ h₃ => node_sim henv hin x hk hty hcap h₁ h₂ h₃)
        hc hcode hpre
      · intro s hs ctx' lits₀ base₀ lits₀' code₀ h₁ h₂ h₃
        obtain ⟨y, ts', rfl, hy⟩ := leftPath_merge (candsL_sub hs)
        have hlt := hy.lt
        obtain ⟨hk', ⟨tx', c''⟩, hty'⟩ := hy.typed (env := env) c k _ hk hty
        rw [untyped_merge]
        exact compileAt_sim henv hin y hk' hty' hcap h₁ h₂ h₃
      · intro s hs e he
        obtain ⟨y, ts', rfl, hy⟩ := leftPath_merge (candsL_sub hs)
        rw [untyped_merge] at he
        exact hy.err _ _ e he
  termination_by x => (sizeOf x, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; assumption)
      | (apply Prod.Lex.right; decide)

/-- The jumping code of a condition simulates `evaluate`: a `&&` or `||` that `condAt` takes
    apart by its sides, any other condition by its value code (`compileAt_sim`) and a jump. -/
theorem cond_sim {env : TypeEnv} {E : Env}
    (henv : InstanceOfWellFormedEnvironment E.req E.es env) (hin : InputsCanonical E.req E.es) :
    ∀ (x : Expr), CondCorrect env E x
  | .and x₁ x₂ => by
    intro hk hty hcap hc hcode hpre
    rename_i ctx c ts k tx c' lits base lits' code on l
    have hmerge := hc
    rw [merge] at hc
    rcases condAtL_and_ok.1 hc with ⟨-, l₁, ai, hai, bi, hbi, rfl⟩ | ⟨-, mi, hmi, rfl⟩
    · have hp₁ := condAtL_lits_prefix hbi
      have hfill : Compiler.fill l (if on then (Compiler.fill (base + ai.length + bi.length) ai).map
            .ins ++ bi else ai ++ bi) =
          Compiler.fill (if on then base + ai.length + bi.length else l) ai ++ Compiler.fill l bi := by
        cases on <;> simp [fill_append, fill_ins]
      rw [hfill] at hcode ⊢
      rw [CodeAt_append] at hcode
      obtain ⟨hca, hcb⟩ := hcode
      simp only [fill_length] at hcb
      rw [subst_and, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁⟩ := atype_and (x₂ := x₂) h₁
      have sa := cond_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hca (hp₁.trans hpre)
      try simp only [fill_length] at sa
      rw [evaluate]
      rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
      · rw [ha, error_bind]
        refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
        cases h
        obtain ⟨n, hn, h⟩ := sa.err e he hne stk hs
        exact ⟨n, by simp only [List.length_append, fill_length] at *; omega, h⟩
      · rw [ha, ok_bind]
        cases b with
        | false =>
          simp only [Bool.not_false, ite_true]
          refine ⟨fun b' hw stk hs => ?_, fun e he => by cases he⟩
          cases hw
          obtain ⟨n, hn, h⟩ := sa.ok false hb stk hs
          refine ⟨n, by simp only [List.length_append, fill_length] at *; omega, ?_⟩
          rw [h]
          cases on <;> simp [List.length_append, fill_length, Nat.add_assoc]
        | true =>
          have hn : ty₁.typeOf ≠ .bool .ff :=
            fun h => absurd ((typed_bool henv hcap h₁ hb).1 h) (by decide)
          obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfAnd_right hand hn
          have sb := cond_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂
            (capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hb)) hbi hcb hpre
          try simp only [fill_length] at sb
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          rcases as_bool_cases (evaluate x₂ E.req E.es) with
            ⟨e, he, hb'⟩ | ⟨c'', hc', hb'⟩ | hb'
          · rw [hb', error_bind]
            refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
            cases h
            obtain ⟨n₁, hn₁, h₁⟩ := sa.ok true hb stk hs
            simp only [Bool.true_eq_false, ↓reduceIte, fill_length] at h₁
            obtain ⟨n₂, hn₂, h₂⟩ := sb.err e he hne stk hs
            exact ⟨n₁ + n₂, by simp only [List.length_append, fill_length] at *; omega,
              stepsTo_trans h₁ h₂⟩
          · rw [hb', ok_bind]
            refine ⟨fun b' hw stk hs => ?_, fun e he => by cases he⟩
            cases hw
            obtain ⟨n₁, hn₁, h₁⟩ := sa.ok true hb stk hs
            simp only [Bool.true_eq_false, ↓reduceIte, fill_length] at h₁
            obtain ⟨n₂, hn₂, h₂⟩ := sb.ok c'' hc' stk hs
            refine ⟨n₁ + n₂, by simp only [List.length_append, fill_length] at *; omega,
              stepsTo_trans h₁ (h₂.trans ?_)⟩
            simp [List.length_append, fill_length, Nat.add_assoc]
          · rw [hb', error_bind]; exact csim_typeError
      · rw [ha, error_bind]; exact csim_typeError
    · rw [fill_condLeaf] at hcode ⊢
      rw [CodeAt_append, CodeAt_singleton] at hcode
      have hmi' : compileAtL lits base (merge (.and x₁ x₂) ts) ctx = .ok (lits', mi) := by
        rw [merge]; exact hmi
      exact csim_leaf (compileAt_sim henv hin (.and x₁ x₂) hk hty hcap hmi' hcode.1 hpre) hcode.2
  | .or x₁ x₂ => by
    intro hk hty hcap hc hcode hpre
    rename_i ctx c ts k tx c' lits base lits' code on l
    rw [merge] at hc
    rcases condAtL_or_ok.1 hc with ⟨-, l₁, ai, hai, bi, hbi, rfl⟩ | ⟨-, mi, hmi, rfl⟩
    · have hp₁ := condAtL_lits_prefix hbi
      have hfill : Compiler.fill l (if on then ai ++ bi else
            (Compiler.fill (base + ai.length + bi.length) ai).map .ins ++ bi) =
          Compiler.fill (if on then l else base + ai.length + bi.length) ai ++ Compiler.fill l bi := by
        cases on <;> simp [fill_append, fill_ins]
      rw [hfill] at hcode ⊢
      rw [CodeAt_append] at hcode
      obtain ⟨hca, hcb⟩ := hcode
      simp only [fill_length] at hcb
      rw [subst_or, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hor⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁⟩ := atype_or (x₂ := x₂) h₁
      have sa := cond_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hca (hp₁.trans hpre)
      try simp only [fill_length] at sa
      rw [evaluate]
      rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
      · rw [ha, error_bind]
        refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
        cases h
        obtain ⟨n, hn, h⟩ := sa.err e he hne stk hs
        exact ⟨n, by simp only [List.length_append, fill_length] at *; omega, h⟩
      · rw [ha, ok_bind]
        cases b with
        | true =>
          simp only [ite_true]
          refine ⟨fun b' hw stk hs => ?_, fun e he => by cases he⟩
          cases hw
          obtain ⟨n, hn, h⟩ := sa.ok true hb stk hs
          refine ⟨n, by simp only [List.length_append, fill_length] at *; omega, ?_⟩
          rw [h]
          cases on <;> simp [List.length_append, fill_length, Nat.add_assoc]
        | false =>
          have hn : ty₁.typeOf ≠ .bool .tt :=
            fun h => absurd ((typed_bool henv hcap h₁ hb).2 h) (by decide)
          obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfOr_right hor hn
          have sb := cond_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂ hcap hbi hcb hpre
          try simp only [fill_length] at sb
          simp only [Bool.false_eq_true, ite_false]
          rcases as_bool_cases (evaluate x₂ E.req E.es) with
            ⟨e, he, hb'⟩ | ⟨c'', hc', hb'⟩ | hb'
          · rw [hb', error_bind]
            refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
            cases h
            obtain ⟨n₁, hn₁, h₁⟩ := sa.ok false hb stk hs
            simp only [Bool.false_eq_true, ↓reduceIte, fill_length] at h₁
            obtain ⟨n₂, hn₂, h₂⟩ := sb.err e he hne stk hs
            exact ⟨n₁ + n₂, by simp only [List.length_append, fill_length] at *; omega,
              stepsTo_trans h₁ h₂⟩
          · rw [hb', ok_bind]
            refine ⟨fun b' hw stk hs => ?_, fun e he => by cases he⟩
            cases hw
            obtain ⟨n₁, hn₁, h₁⟩ := sa.ok false hb stk hs
            simp only [Bool.false_eq_true, ↓reduceIte, fill_length] at h₁
            obtain ⟨n₂, hn₂, h₂⟩ := sb.ok c'' hc' stk hs
            refine ⟨n₁ + n₂, by simp only [List.length_append, fill_length] at *; omega,
              stepsTo_trans h₁ (h₂.trans ?_)⟩
            simp [List.length_append, fill_length, Nat.add_assoc]
          · rw [hb', error_bind]; exact csim_typeError
      · rw [ha, error_bind]; exact csim_typeError
    · rw [fill_condLeaf] at hcode ⊢
      rw [CodeAt_append, CodeAt_singleton] at hcode
      have hmi' : compileAtL lits base (merge (.or x₁ x₂) ts) ctx = .ok (lits', mi) := by
        rw [merge]; exact hmi
      exact csim_leaf (compileAt_sim henv hin (.or x₁ x₂) hk hty hcap hmi' hcode.1 hpre) hcode.2
  | .lit _ | .var _ | .ite _ _ _ | .unaryApp _ _ | .binaryApp _ _ _ | .getAttr _ _ | .hasAttr _ _
  | .extHasAttr _ _ _ | .set _ | .record _ | .call _ _ => by
    intro hk hty hcap hc hcode hpre
    obtain ⟨mi, hmi, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp [merge], by simp [merge]⟩)).1 hc
    rw [fill_condLeaf] at hcode ⊢
    rw [CodeAt_append, CodeAt_singleton] at hcode
    exact csim_leaf (compileAt_sim henv hin _ hk hty hcap hmi hcode.1 hpre) hcode.2
  termination_by x => (sizeOf x, 2)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- Main lemma, for the node: the code of the merged typing simulates `evaluate`,
    for a request of environment `env`. By induction on the expression, with
    `compileAt_sim` for the children. -/
theorem node_sim {env : TypeEnv} {E : Env}
    (henv : InstanceOfWellFormedEnvironment E.req E.es env) (hin : InputsCanonical E.req E.es) :
    ∀ (x : Expr), NodeCorrect env E x
  | .lit p => by
    node_intro
    rw [evaluate]
    cases p with
    | bool b =>
      rw [nodeL_lit_bool] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact simK_next (CodeAt_singleton.1 hcode) (fun stk => by simp [exec1, push, erase_prim])
        (canonical_prim _)
    | int i =>
      rw [nodeL_lit_int] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact simK_next (CodeAt_singleton.1 hcode) (fun stk => by simp [exec1, push, erase_prim])
        (canonical_prim _)
    | string s =>
      rw [nodeL_lit_string] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hl := lit_of_prefix (internLitL_spec (lits := lits) (l := .str s)
        (lits' := (internLitL lits (.str s)).1) (r := (internLitL lits (.str s)).2) rfl).1 hpre
      exact simK_next (CodeAt_singleton.1 hcode)
        (fun stk => by simp [exec1, pushLit, strLit, hl, push, erase_prim]) (canonical_prim _)
    | entityUID uid =>
      rw [nodeL_lit_entityUID] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hl := lit_of_prefix (internLitL_spec (lits := lits) (l := .uid uid)
        (lits' := (internLitL lits (.uid uid)).1) (r := (internLitL lits (.uid uid)).2) rfl).1 hpre
      exact simK_next (CodeAt_singleton.1 hcode)
        (fun stk => by simp [exec1, pushLit, uidLit, hl, push, erase_prim]) (canonical_prim _)
  | .var v => by
    node_intro
    rw [nodeL_var] at hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases v <;> simp only [evaluate]
    case principal =>
      exact simK_next (CodeAt_singleton.1 hcode)
        (fun stk => by simp [exec1, push, varValue, erase_prim]) (canonical_prim _)
    case action =>
      exact simK_next (CodeAt_singleton.1 hcode)
        (fun stk => by simp [exec1, push, varValue, erase_prim]) (canonical_prim _)
    case resource =>
      exact simK_next (CodeAt_singleton.1 hcode)
        (fun stk => by simp [exec1, push, varValue, erase_prim]) (canonical_prim _)
    case context =>
      exact simK_next (CodeAt_singleton.1 hcode)
        (fun stk => by simp [exec1, push, varValue]) hin.1
  | .ite x₁ x₂ x₃ => by
    node_intro
    rcases nodeL_ite_ok.1 hc with ⟨ha₁, hti⟩ | ⟨-, hb₁, hei⟩ |
      ⟨-, -, l₁, ci, hci, l₂, ti, hti, ei, hei, rfl⟩
    · -- `if true then x₂ else x₃`: the code of `x₂`
      rw [subst_ite, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hif⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁, hk₂⟩ := atype_ite (x₂ := x₂) (x₃ := x₃) h₁
      have hev : evaluate x₁ E.req E.es = .ok (.prim (.bool true)) := by
        rcases isTrue_merge ha₁ with rfl | hf
        · simp [evaluate]
        · exact foldB_eval henv (by rw [kid_get hk, hk₀]) h₁ hcap hf
      have hn : ty₁.typeOf ≠ .bool .ff :=
        fun h => absurd ((typed_bool henv hcap h₁ hev).1 h) (by decide)
      obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfIf_then hif hn
      have st := compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂
        (capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hev)) hti hcode hpre
      rw [evaluate, hev, show Result.as Bool (.ok (.prim (.bool true)) : Result Value) = .ok true
        from rfl, ok_bind]
      simp only [ite_true]
      exact st
    · -- `if false then x₂ else x₃`: the code of `x₃`
      rw [subst_ite, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hif⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁, hk₂⟩ := atype_ite (x₂ := x₂) (x₃ := x₃) h₁
      have hev : evaluate x₁ E.req E.es = .ok (.prim (.bool false)) := by
        rcases isFalse_merge hb₁ with rfl | hf
        · simp [evaluate]
        · exact foldB_eval henv (by rw [kid_get hk, hk₀]) h₁ hcap hf
      have hn : ty₁.typeOf ≠ .bool .tt :=
        fun h => absurd ((typed_bool henv hcap h₁ hev).2 h) (by decide)
      obtain ⟨⟨ty₃, c₃⟩, h₃⟩ := typeOfIf_else hif hn
      have se := compileAt_sim henv hin x₃ (by rw [kid_get hk, hk₂ hn]) h₃ hcap hei hcode hpre
      rw [evaluate, hev, show Result.as Bool (.ok (.prim (.bool false)) : Result Value) = .ok false
        from rfl, ok_bind]
      simp only [Bool.false_eq_true, ite_false]
      exact se
    have hp₂ := compileAtL_lits_prefix hei
    have hp₁ := compileAtL_lits_prefix hti
    simp only [CodeAt_append, CodeAt_singleton, List.length_append, List.length_singleton,
      fill_length, ← Nat.add_assoc] at hcode
    obtain ⟨⟨⟨hcc, htc⟩, hjj⟩, hec⟩ := hcode
    rw [subst_ite, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, hif⟩ := except_bind_ok_iff.1 hty
    obtain ⟨hk₀, hk₁, hk₂⟩ := atype_ite (x₂ := x₂) (x₃ := x₃) h₁
    have sc := cond_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hci hcc
      (hp₁.trans (hp₂.trans hpre))
    try simp only [fill_length] at sc
    rw [evaluate]
    rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
    · rw [ha, error_bind]
      refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
      cases h
      obtain ⟨n, hn, h⟩ := sc.err e he hne stk hs
      exact ⟨n, by simp only [List.length_append, List.length_singleton, fill_length] at *; omega, h⟩
    · rw [ha, ok_bind]
      have hbt := typed_bool henv hcap h₁ hb
      cases b with
      | true =>
        have hn : ty₁.typeOf ≠ .bool .ff := fun h => absurd (hbt.1 h) (by decide)
        obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfIf_then hif hn
        have st := compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂
          (capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hb)) hti htc
          (hp₂.trans hpre)
        simp only [ite_true]
        constructor
        · intro w hw stk hs
          obtain ⟨cw, hst⟩ := st.ok w hw stk hs
          refine ⟨cw, ?_⟩
          obtain ⟨n₁, hn₁, h₁⟩ := sc.ok true hb stk hs
          simp only [Bool.true_eq_false, ↓reduceIte, fill_length] at h₁
          obtain ⟨n₂, hn₂, h₂⟩ := hst
          refine ⟨n₁ + (n₂ + 1), (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          refine stepsTo_trans h₁ ?_
          refine stepsTo_trans h₂ ?_
          rw [stepsTo_one (s := ⟨base + ci.length + ti.length, _⟩) hjj]
          simp only [exec1, StepResult.next.injEq, State.mk.injEq, and_true,
            List.length_append, List.length_singleton, fill_length]
          omega
        · intro e he hne stk hs
          obtain ⟨n₁, hn₁, h₁⟩ := sc.ok true hb stk hs
          simp only [Bool.true_eq_false, ↓reduceIte, fill_length] at h₁
          obtain ⟨n₂, hn₂, h₂⟩ := st.err e he hne stk hs
          refine ⟨n₁ + n₂, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          exact stepsTo_trans h₁ h₂
      | false =>
        have hn : ty₁.typeOf ≠ .bool .tt := fun h => absurd (hbt.2 h) (by decide)
        obtain ⟨⟨ty₃, c₃⟩, h₃⟩ := typeOfIf_else hif hn
        have se := compileAt_sim henv hin x₃ (by rw [kid_get hk, hk₂ hn]) h₃ hcap hei hec hpre
        simp only [Bool.false_eq_true, ite_false]
        constructor
        · intro w hw stk hs
          obtain ⟨cw, hse⟩ := se.ok w hw stk hs
          refine ⟨cw, ?_⟩
          obtain ⟨n₁, hn₁, h₁⟩ := sc.ok false hb stk hs
          simp only [↓reduceIte] at h₁
          obtain ⟨n₃, hn₃, h₃⟩ := hse
          refine ⟨n₁ + n₃, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          refine stepsTo_trans h₁ ?_
          refine h₃.trans ?_
          simp only [StepResult.next.injEq, State.mk.injEq, and_true,
            List.length_append, List.length_singleton, fill_length]
          omega
        · intro e he hne stk hs
          obtain ⟨n₁, hn₁, h₁⟩ := sc.ok false hb stk hs
          simp only [↓reduceIte] at h₁
          obtain ⟨n₃, hn₃, h₃⟩ := se.err e he hne stk hs
          refine ⟨n₁ + n₃, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          exact stepsTo_trans h₁ h₃
    · rw [ha, error_bind]; exact simK_typeError
  | .and x₁ x₂ => by
    node_intro
    rcases nodeL_and_ok.1 hc with ⟨ha₁, hbi⟩ | ⟨-, hb₁, hai⟩ | ⟨-, -, l₁, ai, hai, bi, hbi, rfl⟩
    · -- `true && x₂`: the code of `x₂`
      rw [subst_and, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁⟩ := atype_and (x₂ := x₂) h₁
      have hev : evaluate x₁ E.req E.es = .ok (.prim (.bool true)) := by
        rcases isTrue_merge ha₁ with rfl | hf
        · simp [evaluate]
        · exact foldB_eval henv (by rw [kid_get hk, hk₀]) h₁ hcap hf
      have hn : ty₁.typeOf ≠ .bool .ff :=
        fun h => absurd ((typed_bool henv hcap h₁ hev).1 h) (by decide)
      obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfAnd_right hand hn
      have sb := compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂
        (capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hev)) hbi hcode hpre
      rw [evaluate, hev, show Result.as Bool (.ok (.prim (.bool true)) : Result Value) = .ok true
        from rfl, ok_bind]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rcases as_bool_cases (evaluate x₂ E.req E.es) with
        ⟨e, he, hb'⟩ | ⟨c'', hc', hb'⟩ | hb'
      · rw [hb', error_bind]
        exact ⟨fun _ h => (by cases h), fun e' h hne stk hs => by
          cases h; exact sb.err e he hne stk hs⟩
      · rw [hb', ok_bind]
        refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
        cases hw
        exact sb.ok _ hc' stk hs
      · rw [hb', error_bind]; exact simK_typeError
    · -- `x₁ && true`: the code of `x₁`
      rw [subst_and, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁⟩ := atype_and (x₂ := x₂) h₁
      have sa := compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hcode hpre
      -- where `x₁` is `true`, `x₂` is evaluated, and is `true`
      have hev₂ : evaluate x₁ E.req E.es = .ok (.prim (.bool true)) →
          evaluate x₂ E.req E.es = .ok (.prim (.bool true)) := by
        intro hev
        rcases isTrue_merge hb₁ with rfl | hf
        · simp [evaluate]
        · have hn : ty₁.typeOf ≠ .bool .ff :=
            fun h => absurd ((typed_bool henv hcap h₁ hev).1 h) (by decide)
          obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfAnd_right hand hn
          exact foldB_eval henv (by rw [kid_get hk, hk₁ hn]) h₂
            (capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hev)) hf
      rw [evaluate]
      rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
      · rw [ha, error_bind]
        exact ⟨fun _ h => (by cases h), fun e' h hne stk hs => by
          cases h; exact sa.err e he hne stk hs⟩
      · rw [ha, ok_bind]
        cases b
        · simp only [Bool.not_false, ite_true]
          refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
          cases hw; exact sa.ok _ hb stk hs
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          have hb' : evaluate x₁ E.req E.es = .ok (.prim (.bool true)) := by
            rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨_, _, h'⟩ | ⟨b', hb'', h'⟩ | h' <;>
              rw [ha] at h' <;> cases h'
            · rw [hb'']
          rw [hev₂ hb', show Result.as Bool (.ok (.prim (.bool true)) : Result Value) = .ok true
            from rfl, ok_bind]
          refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
          cases hw; exact sa.ok _ hb stk hs
      · rw [ha, error_bind]; exact simK_typeError
    -- both sides compiled: the jumping code of `x₁`, then `x₂`
    have hp₁ := compileAtL_lits_prefix hbi
    simp only [CodeAt_append, CodeAt_singleton, List.length_append, List.length_singleton,
      fill_length, ← Nat.add_assoc] at hcode
    obtain ⟨⟨⟨hca, hcb⟩, hjj⟩, hpf⟩ := hcode
    rw [subst_and, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, hand⟩ := except_bind_ok_iff.1 hty
    obtain ⟨hk₀, hk₁⟩ := atype_and (x₂ := x₂) h₁
    have sa := cond_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hca (hp₁.trans hpre)
    try simp only [fill_length] at sa
    rw [evaluate]
    rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
    · rw [ha, error_bind]
      refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
      cases h
      obtain ⟨n, hn, h⟩ := sa.err e he hne stk hs
      exact ⟨n, by simp only [List.length_append, List.length_singleton, fill_length] at *; omega, h⟩
    · rw [ha, ok_bind]
      cases b with
      | false =>
        simp only [Bool.not_false, ite_true]
        refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
        cases hw
        refine ⟨canonical_prim _, ?_⟩
        obtain ⟨n₁, hn₁, h₁⟩ := sa.ok false hb stk hs
        simp only [↓reduceIte] at h₁
        refine ⟨n₁ + 1, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
        refine stepsTo_trans h₁ ?_
        rw [stepsTo_one (s := ⟨base + ai.length + bi.length + 1, _⟩) hpf]
        simp only [exec1, push, erase_prim, StepResult.next.injEq, State.mk.injEq, and_true,
          List.length_append, List.length_singleton, fill_length]
        omega
      | true =>
        have hn : ty₁.typeOf ≠ .bool .ff :=
          fun h => absurd ((typed_bool henv hcap h₁ hb).1 h) (by decide)
        obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfAnd_right hand hn
        have sb := compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂
          (capability_union_invariant hcap ((typed_facts henv hcap h₁).2.2.1 hb)) hbi hcb hpre
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rcases as_bool_cases (evaluate x₂ E.req E.es) with
          ⟨e, he, hb'⟩ | ⟨c'', hc', hb'⟩ | hb'
        · rw [hb', error_bind]
          refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
          cases h
          obtain ⟨n₁, hn₁, h₁⟩ := sa.ok true hb stk hs
          simp only [Bool.true_eq_false, ↓reduceIte, fill_length] at h₁
          obtain ⟨n₂, hn₂, h₂⟩ := sb.err e he hne stk hs
          refine ⟨n₁ + n₂, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          exact stepsTo_trans h₁ h₂
        · rw [hb', ok_bind]
          refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
          cases hw
          refine ⟨canonical_prim _, ?_⟩
          obtain ⟨n₁, hn₁, h₁⟩ := sa.ok true hb stk hs
          simp only [Bool.true_eq_false, ↓reduceIte, fill_length] at h₁
          have hsb := fun stk hs => (sb.ok _ hc' stk hs).2
          simp only [erase_prim] at hsb
          obtain ⟨n₂, hn₂, h₂⟩ := hsb stk hs
          refine ⟨n₁ + (n₂ + 1), (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          refine stepsTo_trans h₁ ?_
          refine stepsTo_trans h₂ ?_
          rw [stepsTo_one (s := ⟨base + ai.length + bi.length, _⟩) hjj]
          simp only [exec1, erase_prim, StepResult.next.injEq, State.mk.injEq, and_true,
            List.length_append, List.length_singleton, fill_length]
          omega
        · rw [hb', error_bind]; exact simK_typeError
    · rw [ha, error_bind]; exact simK_typeError
  | .or x₁ x₂ => by
    node_intro
    rcases nodeL_or_ok.1 hc with ⟨ha₁, hbi⟩ | ⟨-, hb₁, hai⟩ | ⟨-, -, l₁, ai, hai, bi, hbi, rfl⟩
    · -- `false || x₂`: the code of `x₂`
      rw [subst_or, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hor⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁⟩ := atype_or (x₂ := x₂) h₁
      have hev : evaluate x₁ E.req E.es = .ok (.prim (.bool false)) := by
        rcases isFalse_merge ha₁ with rfl | hf
        · simp [evaluate]
        · exact foldB_eval henv (by rw [kid_get hk, hk₀]) h₁ hcap hf
      have hn : ty₁.typeOf ≠ .bool .tt :=
        fun h => absurd ((typed_bool henv hcap h₁ hev).2 h) (by decide)
      obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfOr_right hor hn
      have sb := compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂ hcap hbi hcode hpre
      rw [evaluate, hev, show Result.as Bool (.ok (.prim (.bool false)) : Result Value) = .ok false
        from rfl, ok_bind]
      simp only [Bool.false_eq_true, ite_false]
      rcases as_bool_cases (evaluate x₂ E.req E.es) with
        ⟨e, he, hb'⟩ | ⟨c'', hc', hb'⟩ | hb'
      · rw [hb', error_bind]
        exact ⟨fun _ h => (by cases h), fun e' h hne stk hs => by
          cases h; exact sb.err e he hne stk hs⟩
      · rw [hb', ok_bind]
        refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
        cases hw
        exact sb.ok _ hc' stk hs
      · rw [hb', error_bind]; exact simK_typeError
    · -- `x₁ || false`: the code of `x₁`
      rw [subst_or, typeOf] at hty
      obtain ⟨⟨ty₁, c₁⟩, h₁, hor⟩ := except_bind_ok_iff.1 hty
      obtain ⟨hk₀, hk₁⟩ := atype_or (x₂ := x₂) h₁
      have sa := compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hcode hpre
      -- where `x₁` is `false`, `x₂` is evaluated, and is `false`
      have hev₂ : evaluate x₁ E.req E.es = .ok (.prim (.bool false)) →
          evaluate x₂ E.req E.es = .ok (.prim (.bool false)) := by
        intro hev
        rcases isFalse_merge hb₁ with rfl | hf
        · simp [evaluate]
        · have hn : ty₁.typeOf ≠ .bool .tt :=
            fun h => absurd ((typed_bool henv hcap h₁ hev).2 h) (by decide)
          obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfOr_right hor hn
          exact foldB_eval henv (by rw [kid_get hk, hk₁ hn]) h₂ hcap hf
      rw [evaluate]
      rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
      · rw [ha, error_bind]
        exact ⟨fun _ h => (by cases h), fun e' h hne stk hs => by
          cases h; exact sa.err e he hne stk hs⟩
      · rw [ha, ok_bind]
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          have hb' : evaluate x₁ E.req E.es = .ok (.prim (.bool false)) := by
            rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨_, _, h'⟩ | ⟨b', hb'', h'⟩ | h' <;>
              rw [ha] at h' <;> cases h'
            · rw [hb'']
          rw [hev₂ hb', show Result.as Bool (.ok (.prim (.bool false)) : Result Value) = .ok false
            from rfl, ok_bind]
          refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
          cases hw; exact sa.ok _ hb stk hs
        · simp only [ite_true]
          refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
          cases hw; exact sa.ok _ hb stk hs
      · rw [ha, error_bind]; exact simK_typeError
    have hp₁ := compileAtL_lits_prefix hbi
    simp only [CodeAt_append, CodeAt_singleton, List.length_append, List.length_singleton,
      fill_length, ← Nat.add_assoc] at hcode
    obtain ⟨⟨⟨hca, hcb⟩, hjj⟩, hpf⟩ := hcode
    rw [subst_or, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, hor⟩ := except_bind_ok_iff.1 hty
    obtain ⟨hk₀, hk₁⟩ := atype_or (x₂ := x₂) h₁
    have sa := cond_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hca (hp₁.trans hpre)
    try simp only [fill_length] at sa
    rw [evaluate]
    rcases as_bool_cases (evaluate x₁ E.req E.es) with ⟨e, he, ha⟩ | ⟨b, hb, ha⟩ | ha
    · rw [ha, error_bind]
      refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
      cases h
      obtain ⟨n, hn, h⟩ := sa.err e he hne stk hs
      exact ⟨n, by simp only [List.length_append, List.length_singleton, fill_length] at *; omega, h⟩
    · rw [ha, ok_bind]
      cases b with
      | true =>
        simp only [ite_true]
        refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
        cases hw
        refine ⟨canonical_prim _, ?_⟩
        obtain ⟨n₁, hn₁, h₁⟩ := sa.ok true hb stk hs
        simp only [↓reduceIte] at h₁
        refine ⟨n₁ + 1, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
        refine stepsTo_trans h₁ ?_
        rw [stepsTo_one (s := ⟨base + ai.length + bi.length + 1, _⟩) hpf]
        simp only [exec1, push, erase_prim, StepResult.next.injEq, State.mk.injEq, and_true,
          List.length_append, List.length_singleton, fill_length]
        omega
      | false =>
        have hn : ty₁.typeOf ≠ .bool .tt :=
          fun h => absurd ((typed_bool henv hcap h₁ hb).2 h) (by decide)
        obtain ⟨⟨ty₂, c₂⟩, h₂⟩ := typeOfOr_right hor hn
        have sb := compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁ hn]) h₂ hcap hbi hcb hpre
        simp only [Bool.false_eq_true, ite_false]
        rcases as_bool_cases (evaluate x₂ E.req E.es) with
          ⟨e, he, hb'⟩ | ⟨c'', hc', hb'⟩ | hb'
        · rw [hb', error_bind]
          refine ⟨fun _ h => (by cases h), fun e' h hne stk hs => ?_⟩
          cases h
          obtain ⟨n₁, hn₁, h₁⟩ := sa.ok false hb stk hs
          simp only [Bool.false_eq_true, ↓reduceIte, fill_length] at h₁
          obtain ⟨n₂, hn₂, h₂⟩ := sb.err e he hne stk hs
          refine ⟨n₁ + n₂, (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          exact stepsTo_trans h₁ h₂
        · rw [hb', ok_bind]
          refine ⟨fun w hw stk hs => ?_, fun e he => by cases he⟩
          cases hw
          refine ⟨canonical_prim _, ?_⟩
          obtain ⟨n₁, hn₁, h₁⟩ := sa.ok false hb stk hs
          simp only [Bool.false_eq_true, ↓reduceIte, fill_length] at h₁
          have hsb := fun stk hs => (sb.ok _ hc' stk hs).2
          simp only [erase_prim] at hsb
          obtain ⟨n₂, hn₂, h₂⟩ := hsb stk hs
          refine ⟨n₁ + (n₂ + 1), (by simp only [List.length_append, List.length_singleton, fill_length] at *; omega), ?_⟩
          refine stepsTo_trans h₁ ?_
          refine stepsTo_trans h₂ ?_
          rw [stepsTo_one (s := ⟨base + ai.length + bi.length, _⟩) hjj]
          simp only [exec1, erase_prim, StepResult.next.injEq, State.mk.injEq, and_true,
            List.length_append, List.length_singleton, fill_length]
          omega
        · rw [hb', error_bind]; exact simK_typeError
    · rw [ha, error_bind]; exact simK_typeError
  | .unaryApp op x₁ => by
    intro hk hty hcap hc hcode hpre
    rename_i ctx c ts k tx c' lits base lits' code
    have hty₀ := hty
    have hd := merge_live hk
    rw [merge] at hc hd
    obtain ⟨ei, hei, rfl⟩ := nodeL_unaryApp_ok.1 hc
    rw [CodeAt_append, CodeAt_singleton] at hcode
    rw [subst_unaryApp, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, hun⟩ := except_bind_ok_iff.1 hty
    obtain ⟨T, hT⟩ := typeOfUnaryApp_shape hun
    simp only at hT
    subst hT
    have hwt := (typed_facts henv hcap hty₀).1
    simp only [TypedExpr.liftBoolTypes] at hwt
    cases hwt with
    | unaryApp hw₁ hw₂ =>
    obtain ⟨-, he₁, -⟩ := typed_facts henv hcap h₁
    have hk₀ : (atype env (.unaryApp op x₁) c).kid 0 = atype env x₁ c := by rw [atype]; rfl
    rw [evaluate]
    exact simK_bind (P := CtxOK E ctx) (hP := fun _ h => h) (compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hei hcode.1 hpre)
      (fun v hv _ => simK_finish hcode.2 (fun stk => by cases op <;> rfl)
        (apply₁_erase hw₂ (well_typed_is_sound henv hw₁ (he₁.trans hv)))
        (fun _ hw => canonical_apply₁ hw))
  | .binaryApp op x₁ x₂ => by
    intro hk hty hcap hc hcode hpre
    rename_i ctx c ts k tx c' lits base lits' code
    have hty₀ := hty
    have hd := merge_live hk
    rw [merge] at hc hd
    obtain ⟨l₁, ai, hai, bi, hbi, rfl⟩ := nodeL_binaryApp_ok.1 hc
    have hp₁ := compileAtL_lits_prefix hbi
    simp only [CodeAt_append, CodeAt_singleton, List.length_append, ← Nat.add_assoc] at hcode
    obtain ⟨⟨hca, hcb⟩, hI⟩ := hcode
    rw [subst_binaryApp, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, hty⟩ := except_bind_ok_iff.1 hty
    obtain ⟨⟨ty₂, c₂⟩, h₂, hbin⟩ := except_bind_ok_iff.1 hty
    obtain ⟨T, hT⟩ := typeOfBinaryApp_shape hbin
    simp only at hT
    subst hT
    have hwt := (typed_facts henv hcap hty₀).1
    simp only [TypedExpr.liftBoolTypes] at hwt
    cases hwt with
    | binaryApp hw₁ hw₂ hw₃ =>
    obtain ⟨-, he₁, -⟩ := typed_facts henv hcap h₁
    obtain ⟨-, he₂, -⟩ := typed_facts henv hcap h₂
    have hk₀ : (atype env (.binaryApp op x₁ x₂) c).kid 0 = atype env x₁ c := by rw [atype]; rfl
    have hk₁ : (atype env (.binaryApp op x₁ x₂) c).kid 1 = atype env x₂ c := by rw [atype]; rfl
    rw [evaluate, List.append_assoc]
    exact simK_bind (P := CtxOK E ctx) (hP := fun _ h => h) (compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hai hca
        (hp₁.trans hpre)) (fun v hv cv =>
      simK_bind (hP := fun _ h => ctxOK_shift h _) (compileAt_sim henv hin x₂ (by rw [kid_get hk, hk₁]) h₂ hcap hbi hcb hpre)
        (fun w hw cw =>
        simK_finish hI (fun stk => by cases op <;> rfl)
          (apply₂_erase hw₃ (well_typed_is_sound henv hw₁ (he₁.trans hv))
            (well_typed_is_sound henv hw₂ (he₂.trans hw))
            (lit_eval (he₁.trans hv)) (lit_eval (he₂.trans hw)) cv cw)
          (fun _ hu => canonical_apply₂ hin.2.1 hu)))
  | .hasAttr x₁ a => by
    node_intro
    obtain ⟨ei, hei, rfl⟩ := nodeL_hasAttr_ok.1 hc
    rw [CodeAt_append, CodeAt_singleton] at hcode
    rw [subst_hasAttr, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, -⟩ := except_bind_ok_iff.1 hty
    have hk₀ : (atype env (.hasAttr x₁ a) c).kid 0 = atype env x₁ c := by rw [atype]; rfl
    rw [evaluate]
    exact simK_bind (P := CtxOK E ctx) (hP := fun _ h => h) (compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hei hcode.1 hpre)
      (fun v _ _ => simK_finish hcode.2 (fun stk => rfl) (by rw [hasAttr_erase])
        (fun _ hw => canonical_hasAttr hw))
  | .extHasAttr x₁ a atts => by
    node_intro
    obtain ⟨ei, hei, rfl⟩ := nodeL_extHasAttr_ok.1 hc
    rw [CodeAt_append, CodeAt_singleton] at hcode
    rw [subst_extHasAttr, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, -⟩ := except_bind_ok_iff.1 hty
    have hk₀ : (atype env (.extHasAttr x₁ a atts) c).kid 0 = atype env x₁ c := by rw [atype]; rfl
    rw [evaluate]
    exact simK_bind (P := CtxOK E ctx) (hP := fun _ h => h) (compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hei hcode.1 hpre)
      (fun v _ _ => simK_finish hcode.2 (fun stk => rfl) (by rw [hasAttrs_erase])
        (fun _ hw => canonical_hasAttrs hw))
  | .getAttr x₁ a => by
    node_intro
    obtain ⟨ei, hei, rfl⟩ := nodeL_getAttr_ok.1 hc
    rw [CodeAt_append, CodeAt_singleton] at hcode
    rw [subst_getAttr, typeOf] at hty
    obtain ⟨⟨ty₁, c₁⟩, h₁, -⟩ := except_bind_ok_iff.1 hty
    have hk₀ : (atype env (.getAttr x₁ a) c).kid 0 = atype env x₁ c := by rw [atype]; rfl
    rw [evaluate]
    exact simK_bind (P := CtxOK E ctx) (hP := fun _ h => h) (compileAt_sim henv hin x₁ (by rw [kid_get hk, hk₀]) h₁ hcap hei hcode.1 hpre)
      (fun v _ cv => simK_finish hcode.2 (fun stk => rfl) (getAttr_erase v a E.es)
        (fun _ hw => canonical_getAttr hin.2.1 cv hw))
  | .set xs => by
    node_intro
    obtain ⟨bodies, base', hl, rfl⟩ := nodeL_set_ok.1 hc
    rw [CodeAt_append, CodeAt_singleton] at hcode
    rw [subst_set, typeOf] at hty
    obtain ⟨tys, htys, -⟩ := except_bind_ok_iff.1 hty
    have hf := elems_typed htys
    have hkids : (atype env (.set xs) c).kids = atypeList env xs c := by rw [atype]; rfl
    have hsl := compileList_correct hcap xs (fun x _ => compileAt_sim henv hin x) (i := 0) hk
      (by rw [List.drop_zero, hkids]) (fun x hx => by
        obtain ⟨_, -, c'', h⟩ := List.forall₂_implies_all_left hf x hx; exact ⟨_, h⟩) hl hcode.1 hpre
    rw [eval_set]
    exact simK_bindL (hP := fun _ h => h) hsl (fun vs hvs cvs =>
      simK_next hcode.2 (fun stk => by
          rw [List.append_nil]
          simp only [exec1]
          rw [popN_rev (by rw [List.length_map, mapM_length hvs, mergeList_length])]
          simp only [erase_set_make, eraseList_eq_map])
        (canonical_set_make cvs))
  | .record axs => by
    node_intro
    obtain ⟨bodies, base', hl, rfl⟩ := nodeL_record_ok.1 hc
    rw [CodeAt_append, CodeAt_singleton] at hcode
    rw [mergeRec_snd] at hl
    rw [subst_record, typeOf] at hty
    obtain ⟨atys, hatys, -⟩ := except_bind_ok_iff.1 hty
    rw [List.mapM₂_eq_mapM (fun (p : Attr × Expr) =>
      Except.map (fun r => (p.1, r.1)) (typeOf p.2 c env)), mapM_map] at hatys
    simp only [Function.comp_def] at hatys
    have hkids : (atype env (.record axs) c).kids = atypeList env (axs.map Prod.snd) c := by
      rw [atype, ← atypeRec_snd]; rfl
    have hsl := compileList_correct hcap (axs.map Prod.snd) (fun x hx => by
        obtain ⟨⟨a, y⟩, hm, rfl⟩ := List.mem_map.1 hx
        exact compileAt_sim henv hin y) (i := 0) hk (by rw [List.drop_zero, hkids])
      (fields_typed hatys) hl hcode.1 hpre
    rw [eval_record]
    exact simK_bindL (hP := fun _ h => h) hsl (fun vs hvs cvs =>
      simK_next hcode.2 (fun stk => by
          rw [List.append_nil]
          simp only [exec1]
          rw [popN_rev (by simp [mapM_length hvs, mergeRec_fst])]
          simp only [mergeRec_fst, erase_record_make, eraseFields_eq_map, zip_map_erase])
        (Cedarx.Packed.canonical_make_rec (fun kv hkv => cvs _ (List.of_mem_zip hkv).2)))
  | .call xfn xs => by
    intro hk hty hcap hc hcode hpre
    rename_i ctx c ts k tx c' lits base lits' code
    have hty₀ := hty
    have hd := merge_live hk
    rw [merge] at hc hd
    rw [subst_call, typeOf] at hty
    obtain ⟨tys, htys, hcall⟩ := except_bind_ok_iff.1 hty
    have hf := elems_typed htys
    have hkids : (atype env (.call xfn xs) c).kids = atypeList env xs c := by rw [atype]; rfl
    cases hops : extOps xfn (mergeList xs ts 0).length with
    | some ops =>
      obtain ⟨bodies, base', hl, rfl⟩ := (nodeL_call_ext_ok hops).1 hc
      rw [CodeAt_append] at hcode
      have hsl := compileList_correct hcap xs (fun x _ => compileAt_sim henv hin x) (i := 0) hk
        (by rw [List.drop_zero, hkids]) (fun x hx => by
          obtain ⟨_, -, c'', h⟩ := List.forall₂_implies_all_left hf x hx; exact ⟨_, h⟩) hl hcode.1 hpre
      obtain ⟨T, hT⟩ := typeOfCall_shape hcall
      simp only at hT
      subst hT
      have hwt := (typed_facts henv hcap hty₀).1
      simp only [TypedExpr.liftBoolTypes] at hwt
      cases hwt with
      | call hw₁ hw₂ =>
      rw [List.map₁_eq_map TypedExpr.liftBoolTypes] at hw₁ hw₂
      obtain ⟨heqs, -⟩ := mapM_typed_eval henv hcap hf
      have hlen : (tys.map TypedExpr.liftBoolTypes).length = (mergeList xs ts 0).length := by
        rw [List.length_map, mergeList_length, ← forall₂_length hf]
      have hops' : extOpsOf xfn (tys.map TypedExpr.liftBoolTypes).length = some ops := by
        rw [← extOps_eq_extOpsOf, hlen]; exact hops
      rw [eval_call]
      rcases extOpsOf_cases hops' with rfl | ⟨op, rfl⟩
      · refine simK_bindL (hP := fun _ h => h) hsl (fun vs hvs _ => ?_)
        obtain ⟨v, rfl, hmap⟩ := call_erase_nil hw₂ (mapM_typed henv hw₁ (heqs.trans hvs)) hops'
        exact simK_nil hmap (fun _ hw => canonical_call hw)
      · refine simK_bindL (hP := fun _ h => h) hsl (fun vs hvs _ => ?_)
        obtain ⟨har, hmap⟩ := call_erase_op hw₂ (mapM_typed henv hw₁ (heqs.trans hvs)) hops'
        exact simK_finish (CodeAt_singleton.1 hcode.2) (fun stk => by
            rw [List.append_nil]
            simp only [exec1]
            rw [popN_rev (by rw [List.length_map, har]), eraseList_eq_map])
          hmap (fun _ hw => canonical_call hw)
    | none =>
      obtain ⟨s, anns', hargs⟩ := nodeL_call_ctor_args hops hc
      have hxs := mergeList_lit hargs
      subst hxs
      rw [hargs] at hc hd
      cases xfn <;> simp only [extOps, reduceCtorEq] at hops
      · -- decimal
        obtain ⟨d, hdp, rfl, rfl⟩ := nodeL_decimal_ok.1 hc
        have hev : evaluate (.call .decimal [.lit (.string s)]) E.req E.es =
            .ok (.ext (.decimal d)) := by
          rw [eval_call]
          simp [List.mapM_cons, evaluate, call, res, Ext.Decimal.decimal, hdp]
          rfl
        rw [hev]
        exact simK_next (CodeAt_singleton.1 hcode) (fun stk => by simp [exec1, push, erase, NumKind.value])
          (canonical_ext _)
      · -- ip
        obtain ⟨ip, hip, rfl, rfl⟩ := nodeL_ip_ok.1 hc
        have hl := lit_of_prefix (internLitL_spec (lits := lits) (l := .ip ip)
        (lits' := (internLitL lits (.ip ip)).1) (r := (internLitL lits (.ip ip)).2) rfl).1 hpre
        have hev : evaluate (.call .ip [.lit (.string s)]) E.req E.es =
            .ok (.ext (.ipaddr ip)) := by
          rw [eval_call]
          simp [List.mapM_cons, evaluate, call, res, hip]
          rfl
        rw [hev]
        exact simK_next (CodeAt_singleton.1 hcode)
          (fun stk => by simp [exec1, pushLit, ipLit, hl, push, erase]) (canonical_ext _)
      · -- datetime
        obtain ⟨dt, hdt, rfl, rfl⟩ := nodeL_datetime_ok.1 hc
        have hev : evaluate (.call .datetime [.lit (.string s)]) E.req E.es =
            .ok (.ext (.datetime dt)) := by
          rw [eval_call]
          simp [List.mapM_cons, evaluate, call, res, hdt]
          rfl
        rw [hev]
        exact simK_next (CodeAt_singleton.1 hcode) (fun stk => by simp [exec1, push, erase, NumKind.value])
          (canonical_ext _)
      · -- duration
        obtain ⟨dur, hdur, rfl, rfl⟩ := nodeL_duration_ok.1 hc
        have hev : evaluate (.call .duration [.lit (.string s)]) E.req E.es =
            .ok (.ext (.duration dur)) := by
          rw [eval_call]
          simp [List.mapM_cons, evaluate, call, res, hdur]
          rfl
        rw [hev]
        exact simK_next (CodeAt_singleton.1 hcode) (fun stk => by simp [exec1, push, erase, NumKind.value])
          (canonical_ext _)
termination_by x => (sizeOf x, 0)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹(_ : Attr × Expr) ∈ _›
       simp only [Prod.mk.sizeOf_spec] at this
       omega)
    | (have := List.sizeOf_lt_of_mem ‹(_ : Expr) ∈ _›; omega)

end

/-- Compiler correctness: on a request and entity store that are an instance of
    `env` and canonical, the program compiled from a merged typing that holds
    `env`'s typing tree of `x` (at index `k`), where `x` typechecks in `env`,
    returns the erased value of `evaluate x`, or its error other than
    `typeError`, within `c.instrs.size` steps. -/
theorem compile_correct {env : TypeEnv} {x : Expr} {ts : List ATree} {k : Nat}
    {tx : TypedExpr} {c' : Capabilities} {c : Compiled} {req : Request} {es : Entities}
    (hc : compile (merge x ts) = .ok c) (hk : ts[k]? = some (atype env x ∅))
    (hty : typeOf (subst env x) ∅ env = .ok (tx, c'))
    (henv : InstanceOfWellFormedEnvironment req es env) (hin : InputsCanonical req es) :
    match evaluate x req es with
    | .ok v => run c.instrs.size c req es = .ok (erase v)
    | .error e => e ≠ .typeError → run c.instrs.size c req es = .err e := by
  obtain ⟨lits', body, hcomp, hinstr, hlits⟩ := compile_spec hc
  have hprog := CodeAt_toArray (body ++ [Instr.ret])
  rw [← hinstr] at hprog
  have hcode : CodeAt (Env.of c req es).prog 0 body := (CodeAt_append.1 hprog).1
  have hret : (Env.of c req es).prog[0 + body.length]? = some Instr.ret :=
    CodeAt_singleton.1 (CodeAt_append.1 hprog).2
  have hsize : c.instrs.size = body.length + 1 := by rw [hinstr]; simp
  have hpre : lits'.toList <+: (Env.of c req es).lits.toList := by
    rw [show (Env.of c req es).lits = c.lits from rfl, hlits]; exact List.prefix_refl _
  have hs := compileAt_sim (E := Env.of c req es) henv hin x hk hty
    (empty_capabilities_invariant req es) hcomp hcode hpre
  cases h : evaluate x req es with
  | ok v =>
    obtain ⟨-, n, hn, h₁⟩ := hs.ok v h [] ctxOK_nil
    have h₂ : stepsTo (Env.of c req es) 1 ⟨0 + body.length, [erase v]⟩ = .halt (.ok (erase v)) := by
      rw [stepsTo_one (s := ⟨0 + body.length, [erase v]⟩) hret]; rfl
    have h₃ := run_of_stepsTo_halt (body.length - n) (stepsTo_trans h₁ h₂)
    rwa [show n + 1 + (body.length - n) = c.instrs.size by omega] at h₃
  | error e =>
    intro hne
    obtain ⟨n, hn, h₁⟩ := hs.err e h hne [] ctxOK_nil
    have h₃ := run_of_stepsTo_halt (body.length + 1 - n) h₁
    rwa [show n + (body.length + 1 - n) = c.instrs.size by omega] at h₃

end Cedarc.Compiler