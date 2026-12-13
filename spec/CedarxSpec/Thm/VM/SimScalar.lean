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
  CedarxSpec.Thm.VM.SimScalar — `SimOK` for the scalar opcodes:
  control flow (`jmp`, `jmpIfFalse`, `jmpIfTrue`, `raise`, `ret`), `pushBool`,
  `pushInt`, `pushNum`, `not`, `neg`, `eq` (on all values), `less`, `lessEq`
  (on integers, datetimes and durations), `add`, `sub`, `mul`, and the
  extension opcodes on decimals, datetimes and durations.

  Each theorem destructures the related states, splits each operand by its
  kind (`cell_cases3`, or the kind the opcode takes), and compares the abstract
  result with the packed step. An operand of the wrong kind makes the abstract
  step fault (the `*_err` and `*_cases` lemmas), which `StepRel` leaves
  unconstrained.

  The small facts (`cell_bool`, `cell_int`, `cell_bool_of_eq`, `cell_of_vcorr`,
  `canonical_prim`, `stepRel_fault`, `finish_fault`, ...) and the `sim_intro` /
  `sim_bin` tactics are shared by the other Thm/VM/Sim*.lean files.
-/
module

public import CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrBasic
import CedarxSpec.Thm.VM.ExtOps
import all Cedar.Spec.Ext.Datetime

namespace Cedarx.Simulate

open Cedar.Spec
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### Operand shapes -/

/-- Not a boolean and not an integer. -/
public def Other (v : Value) : Prop :=
  (∀ b, v ≠ .prim (.bool b)) ∧ (∀ i, v ≠ .prim (.int i))

public theorem cell_cases3 {a : Arena} {v : Value} {t : UInt8} {p : UInt64}
    (h : CellCorr a v t p) :
    (∃ b, v = .prim (.bool b) ∧ t = TAG_BOOL ∧ p = (if b then 1 else 0)) ∨
    (∃ i, v = .prim (.int i) ∧ t = TAG_INT ∧ p = i.toUInt64) ∨ Other v := by
  rcases v with ⟨q⟩ | _ | _ | x
  · cases q with
    | bool b => exact .inl ⟨b, rfl, by simpa [CellCorr] using h⟩
    | int i => exact .inr (.inl ⟨i, rfl, by simpa [CellCorr] using h⟩)
    | _ => exact .inr (.inr ⟨by simp, by simp⟩)
  all_goals exact .inr (.inr ⟨by simp, by simp⟩)

/-- Integer arithmetic fails on anything but two integers. -/
public theorem apply₂_int_err {op : BinaryOp} (hop : op = .add ∨ op = .sub ∨ op = .mul)
    {v₁ v₂ : Value} (es : Entities)
    (hn : ¬ ∃ i j, v₁ = .prim (.int i) ∧ v₂ = .prim (.int j)) :
    apply₂ op v₁ v₂ es = .error .typeError := by
  rcases hop with rfl | rfl | rfl <;> (unfold apply₂; split <;> simp_all)

/-- `<` succeeds only on two integers, two datetimes or two durations, and
    compares their `Int64`s. -/
public theorem apply₂_less_cases (v₁ v₂ : Value) (es : Entities) :
    apply₂ .less v₁ v₂ es = .error .typeError ∨
    ∃ i j, numOf v₁ = some i ∧ numOf v₂ = some j ∧ valTag v₁ = valTag v₂ ∧
      apply₂ .less v₁ v₂ es = .ok (.prim (.bool (decide (i < j)))) := by
  unfold apply₂; split
  all_goals first
    | contradiction
    | (left; rfl)
    | (right; refine ⟨_, _, rfl, rfl, rfl, ?_⟩
       first | rfl | (congr 3; apply decide_eq_decide.mpr
                      simp [LT.lt, Ext.Datetime.lt, Ext.Datetime.Duration.lt]))

/-- `<=` succeeds only on two integers, two datetimes or two durations, and
    compares their `Int64`s. -/
public theorem apply₂_lessEq_cases (v₁ v₂ : Value) (es : Entities) :
    apply₂ .lessEq v₁ v₂ es = .error .typeError ∨
    ∃ i j, numOf v₁ = some i ∧ numOf v₂ = some j ∧ valTag v₁ = valTag v₂ ∧
      apply₂ .lessEq v₁ v₂ es = .ok (.prim (.bool (decide (i ≤ j)))) := by
  unfold apply₂; split
  all_goals first
    | contradiction
    | (left; rfl)
    | (right; refine ⟨_, _, rfl, rfl, rfl, ?_⟩
       first | rfl | (congr 3; apply decide_eq_decide.mpr
                      simp [LE.le, Ext.Datetime.le, Ext.Datetime.Duration.le]))

public theorem apply₁_not_err {v : Value} (h : ∀ b, v ≠ .prim (.bool b)) :
    apply₁ .not v = .error .typeError := by
  unfold apply₁; split <;> simp_all

public theorem apply₁_neg_err {v : Value} (h : ∀ i, v ≠ .prim (.int i)) :
    apply₁ .neg v = .error .typeError := by
  unfold apply₁; split <;> simp_all

/-- The duration conversions fail on anything but a duration. -/
public theorem extCall_dur_err {op : ExtOp} {v : Value} (h : ∀ d, v ≠ .ext (.duration d))
    (hop : op = .toMilliseconds ∨ op = .toSeconds ∨ op = .toMinutes ∨ op = .toHours ∨
      op = .toDays) :
    extCall op [v] = .error .typeError := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [extCall, ExtOp.fn]; unfold call; split <;> simp_all)

/-- `toTime` and `toDate` fail on anything but a datetime. -/
public theorem extCall_dt_err {op : ExtOp} {v : Value} (h : ∀ d, v ≠ .ext (.datetime d))
    (hop : op = .toTime ∨ op = .toDate) :
    extCall op [v] = .error .typeError := by
  rcases hop with rfl | rfl <;> (simp only [extCall, ExtOp.fn]; unfold call; split <;> simp_all)

public theorem extCall_offset_err {v₁ v₂ : Value}
    (hn : ¬ ∃ d e, v₁ = .ext (.datetime d) ∧ v₂ = .ext (.duration e)) :
    extCall .offset [v₁, v₂] = .error .typeError := by
  simp only [extCall, ExtOp.fn]; unfold call; split <;> simp_all

public theorem extCall_since_err {v₁ v₂ : Value}
    (hn : ¬ ∃ d e, v₁ = .ext (.datetime d) ∧ v₂ = .ext (.datetime e)) :
    extCall .durationSince [v₁, v₂] = .error .typeError := by
  simp only [extCall, ExtOp.fn]; unfold call; split <;> simp_all

public theorem extCall_dec_err {op : ExtOp} {v₁ v₂ : Value}
    (hop : op = .decimalLt ∨ op = .decimalLe ∨ op = .decimalGt ∨ op = .decimalGe)
    (hn : ¬ ∃ d e, v₁ = .ext (.decimal d) ∧ v₂ = .ext (.decimal e)) :
    extCall op [v₁, v₂] = .error .typeError := by
  rcases hop with rfl | rfl | rfl | rfl <;>
    (simp only [extCall, ExtOp.fn]; unfold call; split <;> simp_all)

/-! ### Small facts -/

@[simp] public theorem erase_prim (p : Prim) : erase (.prim p) = .prim p := by simp [erase]
@[simp] public theorem erase_ext (x : Ext) : erase (.ext x) = .ext x := by simp [erase]
@[simp] public theorem coe_datetime (d : Ext.Datetime) : @Coe.coe Ext.Datetime Ext _ d = Ext.datetime d := rfl
@[simp] public theorem coe_duration (d : Ext.Datetime.Duration) :
    @Coe.coe Ext.Datetime.Duration Ext _ d = Ext.duration d := rfl

public theorem sub_two (n : Nat) : n + 1 + 1 - 2 = n := by omega

public theorem cell_bool {a : Arena} (b : Bool) : CellCorr a (.prim (.bool b)) TAG_BOOL (if b then 1 else 0) :=
  by simp [CellCorr]
public theorem cell_int {a : Arena} (i : Int64) : CellCorr a (.prim (.int i)) TAG_INT i.toUInt64 := by
  simp [CellCorr]

/-- A boolean cell, with the payload computed from a boolean equal to the value. -/
public theorem cell_bool_of_eq {a : Arena} {b b' : Bool} (h : b = b') :
    CellCorr a (.prim (.bool b')) TAG_BOOL (if b then 1 else 0) := by
  subst h; exact cell_bool _

/-- A ref holding a value that is not a boolean or a number, as a cell. -/
public theorem cell_of_vcorr {a : Arena} {v : Value} {r : Ref}
    (hb : valTag v ≠ TAG_BOOL) (hi : isNum (valTag v) = false) (h : VCorr a v r) :
    CellCorr a v (valTag v) r.toUInt64 := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  · cases q <;> simp [valTag] at hb hi <;> simp only [CellCorr, UInt32.toUInt32_toUInt64] <;>
      exact ⟨trivial, h⟩
  · simp only [CellCorr, UInt32.toUInt32_toUInt64]; exact ⟨trivial, h⟩
  · simp only [CellCorr, UInt32.toUInt32_toUInt64]; exact ⟨trivial, h⟩
  · cases x <;> simp [valTag] at hi
    simp only [CellCorr, UInt32.toUInt32_toUInt64]; exact ⟨trivial, h⟩

/-- A number as a cell: its tag and its `Int64`. -/
public theorem cell_num {a : Arena} (k : NumKind) (i : Int64) :
    CellCorr a (k.value i) k.tag i.toUInt64 := by
  cases k <;> simp [CellCorr, NumKind.value, NumKind.tag]

public theorem stepRel_fault {cap : Nat} {lits : Array Lit} {refs : Array Ref} (x : StepOut) :
    StepRel cap lits refs (.halt .fault) x := by
  cases x <;> simp [StepRel]

public theorem finish_fault {s : State} {rest : List Value} :
    finish s rest (.error .typeError) = .halt .fault := by simp only [finish]

/-! ### Destructuring tactic -/

set_option hygiene false in
/-- Introduce a `SimOK` goal and destructure the related states into
    `pc tags pays arena stk` with `hts hps hst hl hlen`. -/
macro "sim_intro" : tactic => `(tactic| (
  intro cap env refs envP s cfg _ hrel hlen _
  obtain ⟨hpc, hsp, hts, hps, hst, hl⟩ := hrel
  rcases cfg with ⟨pc, sp, tags, pays, arena⟩
  rcases s with ⟨spc, stk⟩
  simp only at hpc hsp hts hps hst hl hlen
  subst hpc hsp))

set_option hygiene false in
/-- `sim_intro`, also naming the environment relation `henv` and the `Fits`
    hypothesis `hfit`. -/
macro "sim_intro_env" : tactic => `(tactic| (
  intro cap env refs envP s cfg henv hrel hlen hfit
  obtain ⟨hpc, hsp, hts, hps, hst, hl⟩ := hrel
  rcases cfg with ⟨pc, sp, tags, pays, arena⟩
  rcases s with ⟨spc, stk⟩
  simp only at hpc hsp hts hps hst hl hlen hfit
  subst hpc hsp))

/-! ### Pushes and control flow -/

public theorem sim_pushBool (b : Bool) : SimOK (.pushBool b) := by
  sim_intro
  simp only [toPInstr, exec1, push, stepInstr, StepRel]
  exact rel_put hts hps hlen hst hl (by cases b <;> simp [CellCorr]) (canonical_prim _)

public theorem sim_pushInt (i : Int64) : SimOK (.pushInt i) := by
  sim_intro
  simp only [toPInstr, exec1, push, stepInstr, StepRel]
  exact rel_put hts hps hlen hst hl (cell_int i) (canonical_prim _)

public theorem sim_pushNum (k : NumKind) (i : Int64) : SimOK (.pushNum k i) := by
  sim_intro
  simp only [toPInstr, exec1, push, stepInstr, StepRel]
  exact rel_put hts hps hlen hst hl (cell_num k i) (by cases k <;> simp [NumKind.value, Canonical])

public theorem sim_jmp (t : Nat) : SimOK (.jmp t) := by
  sim_intro
  simp only [toPInstr, exec1, stepInstr, StepRel]
  exact rel_keep hts hps hst hl

/-- The cell of the value `k` below the top. -/
public theorem StackRel.get {a : Arena} {tags : ByteArray} {pays : Array UInt64} :
    ∀ {vs : List Value} {k : Nat} {v : Value}, StackRel a tags pays vs → vs[k]? = some v →
      CellCorr a v (tags.get! (vs.length - 1 - k)) (pays[vs.length - 1 - k]!) ∧ Canonical v
  | [], _, _, _, h => by simp at h
  | w :: ws, 0, v, ⟨hw, hc, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa using And.intro hw hc
  | w :: ws, k + 1, v, ⟨_, _, hws⟩, h => by
    simp only [List.getElem?_cons_succ] at h
    have := StackRel.get hws h
    have hk : k < ws.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.length_cons]
    rw [show ws.length + 1 - 1 - (k + 1) = ws.length - 1 - k by omega]
    exact this

public theorem sim_dup (k : Nat) : SimOK (.dup k) := by
  sim_intro
  simp only [toPInstr, exec1]
  cases hv : stk[k]? with
  | none => simp [stepRel_fault]
  | some v =>
    obtain ⟨hcell, hc⟩ := hst.get hv
    simp only [push, stepInstr, StepRel]
    exact rel_put hts hps hlen hst hl hcell hc

public theorem sim_nip : SimOK .nip := by
  sim_intro
  simp only [toPInstr, exec1]
  rcases stk with _ | ⟨v, _ | ⟨w, rest⟩⟩
  · simp [stepRel_fault]
  · simp [stepRel_fault]
  obtain ⟨hv, hc, -, -, hrest⟩ := hst
  simp only [List.length_cons] at hv hlen ⊢
  simp only [stepInstr, StepRel, show rest.length + 1 + 1 - 2 = rest.length by omega,
    show rest.length + 1 + 1 - 1 = rest.length + 1 by omega]
  exact rel_put hts hps (by omega) hrest hl hv hc

theorem sim_jumpIf (w : Bool) (t : Nat) (pi : PInstr)
    (hpi : pi = (if w then .jmptru t else .jmpfal t)) :
    ∀ (cap : Nat) (env : Env) (refs : Array Ref) (envP : SemEnv) (s : State) (cfg : Config),
      Rel cap env.lits refs s cfg →
      StepRel cap env.lits refs (jumpIf s w t) (stepInstr envP cfg pi) := by
  intro cap env refs envP s cfg hrel
  obtain ⟨hpc, hsp, hts, hps, hst, hl⟩ := hrel
  rcases cfg with ⟨pc, sp, tags, pays, arena⟩
  rcases s with ⟨spc, stk⟩
  simp only at hpc hsp hts hps hst hl
  subst hpc hsp hpi
  rcases stk with _ | ⟨v, rest⟩
  · simp [jumpIf, stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons] at *
  rcases cell_cases3 h₁ with ⟨b, rfl, ht, hp⟩ | ⟨i, rfl, _, _⟩ | ⟨hb, _⟩
  · cases w <;> cases b <;> simp [jumpIf, stepInstr, StepRel, hp] <;>
      exact rel_keep hts hps hrest hl
  · simp [jumpIf, stepRel_fault]
  · have : jumpIf { pc := pc, stack := v :: rest } w t = .halt .fault := by
      unfold jumpIf; split
      · next b' rest' h => cases h; exact absurd rfl (hb b')
      · rfl
    rw [this]; exact stepRel_fault _

public theorem sim_jmpIfFalse (t : Nat) : SimOK (.jmpIfFalse t) := by
  intro cap env refs envP s cfg _ hrel _ _
  exact sim_jumpIf false t _ rfl cap env refs envP s cfg hrel

public theorem sim_jmpIfTrue (t : Nat) : SimOK (.jmpIfTrue t) := by
  intro cap env refs envP s cfg _ hrel _ _
  exact sim_jumpIf true t _ rfl cap env refs envP s cfg hrel

public theorem sim_raise (e : Error) : SimOK (.raise e) := by
  sim_intro
  simp [toPInstr, exec1, stepInstr, StepRel, OutRel]

public theorem sim_ret : SimOK .ret := by
  sim_intro
  rcases stk with _ | ⟨v, rest⟩
  · simp [toPInstr, exec1, stepRel_fault]
  simp only [List.length_cons] at *
  simp [toPInstr, exec1, stepInstr, StepRel, OutRel]
  exact hst.1

/-! ### Unary operators -/

public theorem sim_not : SimOK .not := by
  sim_intro
  simp only [toPInstr, exec1, unary]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons] at *
  rcases cell_cases3 h₁ with ⟨b, rfl, ht, hp⟩ | ⟨i, rfl, _, _⟩ | ho
  · simp [apply₁, finish, stepInstr, StepRel, hp]
    exact rel_putp hts hps (by omega) hrest hl (by rw [ht]; cases b <;> simp [CellCorr])
      (canonical_prim _)
  · simp [apply₁, finish, stepRel_fault]
  · rw [apply₁_not_err ho.1, finish_fault]; exact stepRel_fault _

public theorem sim_neg : SimOK .neg := by
  sim_intro
  simp only [toPInstr, exec1, unary]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons] at *
  rcases cell_cases3 h₁ with ⟨b, rfl, _, _⟩ | ⟨i, rfl, ht, hp⟩ | ho
  · simp [apply₁, finish, stepRel_fault]
  · simp only [apply₁, intOrErr, stepInstr, Nat.add_sub_cancel, hp, Int64.toInt64_toUInt64]
    cases h : i.neg? with
    | none => simp [finish, StepRel, OutRel]
    | some r =>
    simp [finish, StepRel]
    exact rel_putp hts hps (by omega) hrest hl (by rw [ht]; exact cell_int _) (canonical_prim _)
  · rw [apply₁_neg_err ho.2, finish_fault]; exact stepRel_fault _

/-! ### Binary operators -/

set_option hygiene false in
/-- Split the two topmost stack values. -/
macro "sim_bin" : tactic => `(tactic| (
  rcases stk with _ | ⟨v₂, _ | ⟨v₁, rest⟩⟩
  · simp [stepRel_fault]
  · simp [stepRel_fault]
  obtain ⟨h₂, hc₂, h₁, hc₁, hrest⟩ := hst
  simp only [List.length_cons, Nat.add_sub_cancel, sub_two] at *))

set_option hygiene false in
/-- Reduce to two integer operands; other shapes make the abstract step fault. -/
local macro "sim_ints" op:term : tactic => `(tactic| (
  rcases Classical.em (∃ i j, v₁ = .prim (.int i) ∧ v₂ = .prim (.int j)) with
    ⟨i, j, rfl, rfl⟩ | hn
  case inr =>
    rw [apply₂_int_err (op := $op) (by simp) _ hn, finish_fault]
    exact stepRel_fault _
  simp only [CellCorr] at h₁ h₂
  obtain ⟨ht₁, hp₁⟩ := h₁
  obtain ⟨ht₂, hp₂⟩ := h₂))

public theorem sim_add : SimOK .add := by
  sim_intro
  simp only [toPInstr, exec1, binary]
  sim_bin
  sim_ints .add
  simp only [apply₂, intOrErr, stepInstr, Nat.add_sub_cancel, sub_two, hp₁, hp₂, Int64.toInt64_toUInt64]
  cases h : i.add? j <;> simp [finish, StepRel, OutRel]
  exact rel_put hts hps (by omega) hrest hl (cell_int _) (canonical_prim _)

public theorem sim_sub : SimOK .sub := by
  sim_intro
  simp only [toPInstr, exec1, binary]
  sim_bin
  sim_ints .sub
  simp only [apply₂, intOrErr, stepInstr, Nat.add_sub_cancel, sub_two, hp₁, hp₂, Int64.toInt64_toUInt64]
  cases h : i.sub? j <;> simp [finish, StepRel, OutRel]
  exact rel_put hts hps (by omega) hrest hl (cell_int _) (canonical_prim _)

public theorem sim_mul : SimOK .mul := by
  sim_intro
  simp only [toPInstr, exec1, binary]
  sim_bin
  sim_ints .mul
  simp only [apply₂, intOrErr, stepInstr, Nat.add_sub_cancel, sub_two, hp₁, hp₂, Int64.toInt64_toUInt64]
  cases h : i.mul? j <;> simp [finish, StepRel, OutRel]
  exact rel_put hts hps (by omega) hrest hl (cell_int _) (canonical_prim _)

public theorem sim_less : SimOK .less := by
  sim_intro
  simp only [toPInstr, exec1, binary]
  sim_bin
  rcases apply₂_less_cases v₁ v₂ env.es with he | ⟨i, j, hi, hj, -, he⟩
  · rw [he, finish_fault]; exact stepRel_fault _
  rw [he]
  simp only [stepInstr, Nat.add_sub_cancel, sub_two, h₁.num hi, h₂.num hj, Int64.toInt64_toUInt64,
    finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
  simp [CellCorr]

public theorem sim_lessEq : SimOK .lessEq := by
  sim_intro
  simp only [toPInstr, exec1, binary]
  sim_bin
  rcases apply₂_lessEq_cases v₁ v₂ env.es with he | ⟨i, j, hi, hj, -, he⟩
  · rw [he, finish_fault]; exact stepRel_fault _
  rw [he]
  simp only [stepInstr, Nat.add_sub_cancel, sub_two, h₁.num hi, h₂.num hj, Int64.toInt64_toUInt64,
    finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
  simp [CellCorr]

/-- Equality on all values, through `cellEq_vcorr`. -/
public theorem sim_eq : SimOK .eq := by
  sim_intro
  simp only [toPInstr, exec1, binary]
  sim_bin
  have heq := cellEq_vcorr hc₁ hc₂ h₁ h₂ (Nat.le_refl _)
  simp only [apply₂, finish, erase_prim, stepInstr, Nat.add_sub_cancel, sub_two, heq]
  have hne : FBool.ofBool (v₁ == v₂) ≠ .outOfFuel := by
    cases (v₁ == v₂) <;> simp [FBool.ofBool]
  split
  · next h => exact absurd h hne
  · simp only [StepRel]
    refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
    cases hb : (v₁ == v₂) <;> simp [CellCorr, FBool.ofBool]

/-! ### Extension opcodes on decimals, datetimes and durations -/

set_option hygiene false in
/-- One operand of kind `$kind` (`duration` or `datetime`) of an extension
    opcode; any other operand makes the abstract step fault (`$err`). -/
local macro "sim_ext1" kind:ident err:term : tactic => `(tactic| (
  sim_intro
  simp only [toPInstr, exec1, popN, extArity]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons, Nat.add_sub_cancel, sub_two] at *
  simp only [Nat.le_add_left, ↓reduceIte, List.take, List.drop, List.reverse_cons,
    List.reverse_nil, List.nil_append]
  rcases Classical.em (∃ d, v = .ext (.$kind d)) with ⟨⟨i⟩, rfl⟩ | hn
  case inr =>
    rw [$err (fun d e => hn ⟨d, e⟩) (by simp), finish_fault]; exact stepRel_fault _
  simp only [CellCorr] at h₁
  obtain ⟨ht, hp⟩ := h₁
  simp only [extCall, ExtOp.fn, call, stepInstr, Nat.add_sub_cancel, sub_two, hp,
    Int64.toInt64_toUInt64]))

public theorem sim_toMilliseconds : SimOK (.ext .toMilliseconds) := by
  sim_ext1 duration extCall_dur_err
  simp only [finish, StepRel, erase_prim]
  refine rel_putt hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr, hp, Ext.Datetime.Duration.toMilliseconds]

public theorem sim_toSeconds : SimOK (.ext .toSeconds) := by
  sim_ext1 duration extCall_dur_err
  simp only [finish, StepRel, erase_prim]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr, toSeconds_eq]

public theorem sim_toMinutes : SimOK (.ext .toMinutes) := by
  sim_ext1 duration extCall_dur_err
  simp only [finish, StepRel, erase_prim]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr, toMinutes_eq]

public theorem sim_toHours : SimOK (.ext .toHours) := by
  sim_ext1 duration extCall_dur_err
  simp only [finish, StepRel, erase_prim]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr, toHours_eq]

public theorem sim_toDays : SimOK (.ext .toDays) := by
  sim_ext1 duration extCall_dur_err
  simp only [finish, StepRel, erase_prim]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr, toDays_eq]

public theorem sim_toTime : SimOK (.ext .toTime) := by
  sim_ext1 datetime extCall_dt_err
  simp only [finish, StepRel, erase_ext]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr, timeOfDay_eq]

public theorem sim_toDate : SimOK (.ext .toDate) := by
  sim_ext1 datetime extCall_dt_err
  simp only [res, dateFloor?_eq]
  cases h : Ext.Datetime.toDate ⟨i⟩ <;> simp [finish, StepRel, OutRel]
  refine rel_putp hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [ht, CellCorr]

set_option hygiene false in
/-- Two operands of kinds `$k₁` and `$k₂` of an extension opcode; any other
    operands make the abstract step fault (`$err`). -/
local macro "sim_ext2" k₁:ident k₂:ident err:term : tactic => `(tactic| (
  sim_intro
  simp only [toPInstr, exec1, popN, extArity]
  sim_bin
  simp only [Nat.le_add_left, ↓reduceIte, List.take, List.drop, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  rcases Classical.em (∃ d e, v₁ = .ext (.$k₁ d) ∧ v₂ = .ext (.$k₂ e)) with
    ⟨d, e, rfl, rfl⟩ | hn
  case inr => rw [$err hn, finish_fault]; exact stepRel_fault _
  simp only [CellCorr] at h₁ h₂
  obtain ⟨ht₁, hp₁⟩ := h₁
  obtain ⟨ht₂, hp₂⟩ := h₂
  simp only [extCall, ExtOp.fn, call, stepInstr, Nat.add_sub_cancel, sub_two, hp₁, hp₂,
    Int64.toInt64_toUInt64]))

public theorem sim_offset : SimOK (.ext .offset) := by
  sim_ext2 datetime duration extCall_offset_err
  rcases d with ⟨i⟩; rcases e with ⟨j⟩
  simp only [res, Ext.Datetime.offset]
  cases h : i.add? j <;> simp [finish, StepRel, OutRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr]

public theorem sim_durationSince : SimOK (.ext .durationSince) := by
  sim_ext2 datetime datetime extCall_since_err
  rcases d with ⟨i⟩; rcases e with ⟨j⟩
  simp only [res, Ext.Datetime.durationSince]
  cases h : i.sub? j <;> simp [finish, StepRel, OutRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (by simp [Canonical])
  simp [CellCorr]

public theorem sim_decimalLt : SimOK (.ext .decimalLt) := by
  sim_ext2 decimal decimal (extCall_dec_err (by simp))
  simp only [finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
  simp [CellCorr]

public theorem sim_decimalLe : SimOK (.ext .decimalLe) := by
  sim_ext2 decimal decimal (extCall_dec_err (by simp))
  simp only [finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
  simp [CellCorr]

public theorem sim_decimalGt : SimOK (.ext .decimalGt) := by
  sim_ext2 decimal decimal (extCall_dec_err (by simp))
  simp only [finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
  simp [CellCorr]

public theorem sim_decimalGe : SimOK (.ext .decimalGe) := by
  sim_ext2 decimal decimal (extCall_dec_err (by simp))
  simp only [finish, erase_prim, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
  simp [CellCorr]

end Cedarx.Simulate
