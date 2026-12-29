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
import CedarcProofs.Size.Pay
import CedarcSpec.Thm.Program.Size
import CedarcProofs.Size.Push
import CedarcProofs.Size.LitInput

/-!
# A wire bound of a program without the square of the atom measure

We bound the payload `codePay` of the codes that the compiler builds by the payloads of the
input policies and templates (`fullCode_pay_le`, `decisionCode_pay_le`, `forbidsCode_pay_le`,
`fullTemplateCode_pay_le`, `blockCode_pay_le`, `trueified_pay`), and the wire measure of a
packed program by `progWireLQ nres I H K P U D O`, in which an instruction of weight `SzQ.pw` 0
counts 5 bytes and the weights, which sum to at most `H`, count `max 10 (5 + max K P) / 4` bytes
each, for the atom measure `K` and the payload `P` (`wProg_LQ`), instead of
`instrWire K = 10 + 9 K + K²` per instruction. With the uid count of `Size/UidSum.lean` and the
literal sums of `Size/LitInput.lean`, this gives the bound `progSumP` on the wire measure of the
programs of a compiled set (`progSum_le_P`) and the input measure `cedarcWireMeasP`
(`cedarcFormatMeas_le_P`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs
namespace SzP

/-! ### The payload of the codes -/

theorem polPay_le_of_mem {p : Policy} {ps : Policies} (h : p ∈ ps) :
    exprPay p.toExpr ≤ polPay ps :=
  le_foldr_max_of_mem (fun p : Policy => exprPay p.toExpr) h

theorem mPay_classTyping (envs : List TypeEnv) (us : List EntityUID) (m : Merged.MTypedExpr) :
    mPay (Pass.classTyping envs us m) = mPay m := by
  simp only [mPay, Pass.classTyping, Proof.Merged.untyped_restrict]

section
open SzF FullPath

/-- For all environments `envs`, modes and policies with typings `pms` such that each typing is
    the merged typing of its policy over `envs`, and every `B` at least the payload of every
    policy of `pms`, the payload of `FullPath.codeOf envs mode pms` is at most `B`. -/
theorem codeOf_pay_le {envs : List TypeEnv} (mode : Mode)
    {pms : List (Policy × Merged.MTypedExpr)} {B : Nat}
    (hT : ∀ pm ∈ pms, mergedIn pm.1 envs = .ok pm.2)
    (hB : ∀ pm ∈ pms, exprPay pm.1.toExpr ≤ B) :
    codePay (codeOf envs mode pms) ≤ B := by
  have hok := codeOf_ok (envs := envs) (Pe := fun m => mPay m ≤ B) (Pu := fun _ => True)
    (Pt := fun _ => True)
    (fun a b anns h => by
      simp only [mPay, Merged.MTypedExpr.untyped, exprPay] at h ⊢
      omega)
    (fun us m h => by rw [mPay_classTyping]; exact h)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) mode
    (fun pm hpm => ⟨by simp only [mPay, SzF.mergedIn_untyped (hT pm hpm)]; exact hB pm hpm,
      fun _ _ _ => trivial⟩)
  exact exprMax_le_of_ok (fun _ h => h) hok

/-- **Payload of the full code.** For all environments `envs`, modes, policies `ps` and typings
    `ms` such that `mergedIn p envs` returns the typing at the position of `p`, the payload of
    `Steps.fullCode envs mode ps ms` is at most `polPay ps`. -/
theorem fullCode_pay_le {envs : List TypeEnv} (mode : Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codePay (Steps.fullCode envs mode ps ms) ≤ polPay ps := by
  obtain ⟨-, h2, h3⟩ := fullPolicies_inv hT
  have hq : ∀ q ∈ (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst,
      exprPay q.toExpr ≤ polPay ps := by
    intro q hq
    simp only [Steps.policiesAll, List.map_map, List.mem_map, Function.comp_def] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact Nat.le_trans (fullPolicy_pay_le envs a) (polPay_le_of_mem (List.of_mem_zip ha).1)
  unfold Steps.fullCode Steps.fullCode3
  rw [h3]
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst = qs at h2 hq ⊢
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  refine codeOf_pay_le mode ?_ (fun pm hpm => hq pm.1 (List.of_mem_zip hpm).1)
  intro pm hpm
  clear hq
  induction h2 with
  | nil => simp at hpm
  | cons hq _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hpm
    rcases hpm with rfl | hpm
    · exact hq
    · exact ih hpm

/-- **Payload of the full code of a template block.** For all environments `envs`, modes,
    policies `p` and typings `m` such that `mergedIn p envs` returns `m`, the payload of
    `FullPath.codeOf envs mode [Normalize.normMerged p m]` is at most `exprPay p.toExpr`. -/
theorem fullTemplateCode_pay_le {envs : List TypeEnv} (mode : Mode) {p : Policy}
    {m : Merged.MTypedExpr} (h : mergedIn p envs = .ok m) :
    codePay (codeOf envs mode [Normalize.normMerged p m]) ≤ exprPay p.toExpr := by
  obtain ⟨-, hq⟩ := Proof.normMerged_inv h
  refine codeOf_pay_le mode (fun pm hpm => ?_) (fun pm hpm => ?_)
  · simp only [List.mem_singleton] at hpm
    subst hpm
    exact hq
  · simp only [List.mem_singleton] at hpm
    subst hpm
    exact normMerged_pay_le p m

end

section
open SzD DecisionPath

theorem andClosed_pay (B : Nat) : AndClosed fun m => mPay m ≤ B := by
  intro a b x h
  simp only [mPay, Merged.MTypedExpr.untyped, exprPay] at h ⊢
  omega

/-- For all environments `envs`, items `all` and bound `B` at least the payload of the typing of
    every item of `all`, the payloads of `DecisionPath.lowerItems envs all` and of
    `DecisionPath.codeOfItems envs all` are at most `B`. -/
theorem codeOfItems_pay_le {envs : List TypeEnv} {all : List Item} {B : Nat}
    (hall : ∀ x ∈ all, mPay x.2.2 ≤ B) :
    codePay (lowerItems envs all) ≤ B ∧ codePay (codeOfItems envs all) ≤ B := by
  have hc := codeOK_codeOfItems
    (Q := fun x : Item => mPay x.2.2 ≤ B) (P := fun m => mPay m ≤ B) (U := fun _ _ => True)
    (T := fun _ => True) (envs := envs) hall
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [mPay, Proof.Merged.untyped_restrict]
      exact hx)
    (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun x hx => codeOK_block (andClosed_pay B) hx)
  exact ⟨exprMax_le_of_codeOK hc.1, exprMax_le_of_codeOK hc.2⟩

theorem decisionPolicy_pay_le (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    exprPay (Steps.decisionPolicy envs a).1.toExpr ≤ exprPay a.1.toExpr := by
  unfold Steps.decisionPolicy
  exact Nat.le_trans (normMerged_pay_le _ _) (retypeWith_pay_le envs a)

/-- **Payload of the decision code.** For all environments `envs`, policies `ps` and typings
    `ms` such that `mergedIn p envs` returns the typing at the position of each policy `p`, the
    payload of `Steps.decisionCode envs ps ms` is at most `polPay ps`. -/
theorem decisionCode_pay_le {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codePay (Steps.decisionCode envs ps ms) ≤ polPay ps := by
  rw [decisionCode_eq]
  refine (codeOfItems_pay_le fun x hx => ?_).2
  obtain ⟨a1, -, a3⟩ := (decItems_facts hT).2.2 x hx
  simp only [mPay, a3]
  unfold decPolicies Steps.policiesAll at a1
  simp only [List.map_map, List.mem_map, Function.comp_def] at a1
  obtain ⟨a, ha, e⟩ := a1
  rw [← e]
  exact Nat.le_trans (decisionPolicy_pay_le envs a) (polPay_le_of_mem (List.of_mem_zip ha).1)

/-- **Payload of the forbids code.** Under the hypothesis of `decisionCode_pay_le`, the payload
    of `DecisionPath.codeOf envs (forbidsAsPermits ps ms)` is at most `polPay ps`. -/
theorem forbidsCode_pay_le {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    codePay (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ≤ polPay ps := by
  refine (codeOfItems_pay_le fun it hit => ?_).2
  have hmem := index_mem hit
  unfold forbidsAsPermits at hmem
  obtain ⟨⟨p, m⟩, hpm, e⟩ := List.mem_map.1 hmem
  have hpm' := (List.mem_filter.1 hpm).1
  have e2 : it.2.2 = m := by rw [← e]
  have hp := (List.of_mem_zip hpm').1
  have hu : m.untyped = p.toExpr := SzD.mergedIn_untyped (zip_forall₂_mem hT hpm')
  rw [e2]
  simp only [mPay, hu]
  exact polPay_le_of_mem hp

/-- **Payload of a decision block.** For every policy `p`, environments `envs` and typing `m`
    that `mergedIn p envs` returns, the payload of
    `DecisionPath.codeOf envs [Normalize.normMerged p m]` is at most `exprPay p.toExpr`. -/
theorem blockCode_pay_le {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    codePay (DecisionPath.codeOf envs [Normalize.normMerged p m]) ≤ exprPay p.toExpr := by
  obtain ⟨-, hf⟩ := blockItems_facts hm
  refine (codeOfItems_pay_le fun x hx => ?_).2
  obtain ⟨a1, -, a3⟩ := hf x hx
  simp only [mPay, a3, a1]
  exact normMerged_pay_le p m

end

/-! ### Templates -/

/-- Returns the payload of the template `t`: the largest payload of the bodies of its
    conditions. Its scopes have no `extHasAttr` or `record` node. -/
def templatePay (t : Template) : Nat := condPay t.condition

theorem exprsPay_map_lit {α : Type} (f : α → Prim) (xs : List α) :
    exprsPay (xs.map fun x => Expr.lit (f x)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [exprsPay, exprPay, ih]

theorem scope_pay (st : ScopeTemplate) (v : Var) : exprPay ((trueifyScope st).toExpr v) = 0 := by
  cases st with
  | any => simp [trueifyScope, Scope.toExpr, exprPay]
  | eq u => cases u <;> simp [trueifyScope, Scope.toExpr, Var.eqEntityUID, exprPay]
  | mem u => cases u <;> simp [trueifyScope, Scope.toExpr, Var.inEntityUID, exprPay]
  | is ety => simp [trueifyScope, Scope.toExpr, Var.isEntityType, exprPay]
  | isMem ety u =>
    cases u <;> simp [trueifyScope, Scope.toExpr, Var.isEntityType, Var.inEntityUID, exprPay]

theorem actionScope_pay (asc : ActionScope) : exprPay asc.toExpr = 0 := by
  cases asc with
  | actionScope s =>
    cases s <;> simp [ActionScope.toExpr, Scope.toExpr, Var.eqEntityUID, Var.inEntityUID,
      Var.isEntityType, exprPay]
  | actionInAny es =>
    simp only [ActionScope.toExpr, exprPay]
    rw [exprsPay_map_lit]
    simp

/-- For every policy id `id` and template `t`, the payload of the expression of the trueified
    template `trueified id t` is at most `templatePay t`. -/
theorem trueified_pay (id : PolicyID) (t : Template) :
    exprPay (trueified id t).toExpr ≤ templatePay t := by
  obtain ⟨eff, ⟨ps⟩, asc, ⟨rs⟩, cs⟩ := t
  simp only [trueified, Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr, exprPay,
    scope_pay, actionScope_pay, conditions_pay, templatePay]
  omega

/-! ### The wire measure of an instruction -/

theorem instrPay_remap (f : Nat → Nat) (i : Instr) :
    instrPay (Steps.remapInstr f i) = instrPay i := by
  cases i <;> simp [Steps.remapInstr, instrPay]

theorem instrPay_resolve (ets : EntitySchema) (i : Instr) :
    instrPay (resolveHint ets i) = instrPay i := by
  unfold resolveHint; split <;> rfl

theorem wStrs_sum_le : ∀ ks : List String, ks.length + (ks.map wStr).sum + ks.length ≤ keysPay ks
  | [] => by simp [keysPay]
  | k :: ks => by
    have := wStrs_sum_le ks
    simp only [List.length_cons, List.map_cons, List.sum_cons, keysPay] at this ⊢
    have e : wStr k = 4 + strAtom k := rfl
    omega

/-- For every literal reference table `refs` and instruction `i`, the wire measure of the
    packed instruction `toPInstr refs i` is at most
    `10 + max (instrAtomL i) (instrPay i) + 9 * jmpLen i`. -/
theorem wInstr_toP_P (refs : Array Ref) (i : Instr) :
    wInstr (toPInstr refs i) ≤ 10 + max (SzL.instrAtomL i) (instrPay i) + 9 * SzL.jmpLen i := by
  cases i with
  | jmpAct v tbl d =>
    have h := SzL.wInstr_toP_L refs (.jmpAct v tbl d)
    simp only [SzL.instrAtomL, SzL.jmpLen, instrAtomMax, Nat.sub_self, SzW.instrWire] at h ⊢
    omega
  | hasAttrs a ks =>
    simp only [toPInstr, wInstr, wStrs, instrPay, SzL.jmpLen]
    have := wStrs_sum_le (a :: ks)
    simp only [List.length_cons, List.map_cons, List.sum_cons] at this ⊢
    omega
  | mkRecord ks =>
    simp only [toPInstr, wInstr, wOpt, SzW.keepFirst_length, instrPay, SzL.jmpLen]
    have h0 := SzW.keepFirst_sum [] ks
    have h1 := wStrs_sum_le ks
    have h2 : (ks.map fun k => 1 + wStr k).sum = ks.length + (ks.map wStr).sum := by
      clear h0 h1
      induction ks with
      | nil => rfl
      | cons k ks ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    omega
  | isType ety =>
    simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, wStr, tyAtom, instrPay]
    omega
  | like p => simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, instrPay]; omega
  | getAttr a h =>
    simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, wStr, strAtom, instrPay]
    omega
  | hasAttr a =>
    simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, wStr, strAtom, instrPay]
    omega
  | mkSet n => simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, instrPay]; omega
  | ext op =>
    cases op <;> simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, instrPay] <;>
      omega
  | _ => simp only [toPInstr, wInstr, SzL.instrAtomL, SzL.jmpLen, instrAtomMax, instrPay]; omega

/-! ### The wire measure of a program -/

/-! ### The wire measure of a program, counting the heavy instructions -/

theorem pw_remap (f : Nat → Nat) (i : Instr) : SzQ.pw (Steps.remapInstr f i) = SzQ.pw i := by
  cases i <;> simp [Steps.remapInstr, SzQ.pw]

theorem pw_resolve (ets : EntitySchema) (i : Instr) : SzQ.pw (resolveHint ets i) = SzQ.pw i := by
  unfold resolveHint; split <;> rfl

theorem psum_filterMap (keep : Nat → Bool) (g : Nat → Instr) (f : Nat → Nat) :
    ∀ l : List Nat,
      SzQ.psum (l.filterMap fun p => if keep p then some (Steps.remapInstr f (g p)) else none) ≤
        (l.map fun p => SzQ.pw (g p)).sum
  | [] => by simp
  | p :: l => by
    have := psum_filterMap keep g f l
    by_cases hk : keep p = true
    · simp only [List.filterMap_cons, hk, ↓reduceIte, List.map_cons, List.sum_cons, SzQ.psum_cons,
        pw_remap]
      omega
    · simp only [List.filterMap_cons, hk, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega

/-- For every program `cp`, the weights `SzQ.pw` of the instructions of `Steps.progCode cp` sum
    to at most those of `cp`. -/
theorem psum_progCode (cp : CompiledProg) :
    SzQ.psum (Steps.progCode cp).instrs.toList ≤ SzQ.psum cp.instrs.toList := by
  simp only [Steps.progCode, Steps.dropNopJumps, Steps.deleteAt, Steps.keptList,
    List.toList_toArray]
  refine le_trans (psum_filterMap _ (fun p => cp.instrs.getD p default) _ _) (le_of_eq ?_)
  have := SzL.map_range_getD cp.instrs
  rw [← this]
  simp [SzQ.psum, Function.comp_def]

theorem psum_resolve (ets : EntitySchema) (l : List Instr) :
    SzQ.psum (l.map (resolveHint ets)) = SzQ.psum l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, SzQ.psum_cons, pw_resolve, ih]

/-- For every literal reference table `refs` and instruction `i`, four times the wire measure
    of the packed instruction `toPInstr refs i` is at most
    `20 + pw i * max 10 (5 + max (instrAtomL i) (instrPay i)) + 36 * jmpLen i`: an instruction
    of weight 0 has at most 5 bytes. -/
theorem wInstr_toP_Q (refs : Array Ref) (i : Instr) :
    4 * wInstr (toPInstr refs i) ≤
      20 + SzQ.pw i * max 10 (5 + max (SzL.instrAtomL i) (instrPay i)) + 36 * SzL.jmpLen i := by
  have h := wInstr_toP_P refs i
  cases i with
  | jmpAct v tbl d =>
    simp only [SzL.instrAtomL, SzL.jmpLen, instrAtomMax, Nat.sub_self, instrPay] at h ⊢
    simp only [SzQ.pw]; omega
  | mkSet n => simp [toPInstr, wInstr, SzQ.pw, SzL.jmpLen]
  | ext op =>
    cases op <;> simp [toPInstr, wInstr, SzQ.pw, SzL.jmpLen]
  | isType _ | like _ | getAttr _ _ | hasAttr _ | hasAttrs _ _ | mkRecord _ =>
    simp only [SzQ.pw]; omega
  | pushInt _ | pushNum _ _ | pushStr _ | pushUid _ | pushIp _ =>
    simp only [toPInstr, wInstr, SzQ.pw, SzL.jmpLen]; omega
  | _ => simp [toPInstr, wInstr, SzQ.pw, SzL.jmpLen]

/-- For every literal reference table `refs` and list `F` of instructions with `instrAtomL` at
    most `K` and payload at most `P`, four times the sum of the wire measures of the packed
    instructions of `F` is at most `20 * F.length + psum F * max 10 (5 + max K P) + 36 * jsum F`. -/
theorem sum_wire_Q (refs : Array Ref) {K P : Nat} :
    ∀ (F : List Instr), (∀ k ∈ F, SzL.instrAtomL k ≤ K ∧ instrPay k ≤ P) →
      4 * ((F.map (toPInstr refs)).map wInstr).sum ≤
        20 * F.length + SzQ.psum F * max 10 (5 + max K P) + 36 * SzL.jsum F
  | [], _ => by simp
  | k :: F, h => by
    have h0 := h k (by simp)
    have h1 := wInstr_toP_Q refs k
    have h2 := sum_wire_Q refs F (fun x hx => h x (by simp [hx]))
    have h3 : SzQ.pw k * max 10 (5 + max (SzL.instrAtomL k) (instrPay k)) ≤
        SzQ.pw k * max 10 (5 + max K P) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons, SzL.jsum_cons, SzQ.psum_cons,
      Nat.add_mul]
    omega

/-- Returns the bound on the wire measure of a packed program with `nres` result slots, at most
    `I` instructions, whose weights `SzQ.pw` sum to at most `H`, of atom measure `instrAtomL` at
    most `K` and payload at most `P`, tables of at most `U` entries in total, an arena of `D`
    bytes, and slots and depths at most `O`. -/
def progWireLQ (nres I H K P U D O : Nat) : Nat :=
  4 + nres + 8 + D + I + 5 * I + H * max 10 (5 + max K P) / 4 + 9 * U + max I (max K O)

theorem progWireLQ_mono {nres I H K P U D O nres' I' H' K' P' U' D' O' : Nat} (h1 : nres ≤ nres')
    (h2 : I ≤ I') (h2' : H ≤ H') (h3 : K ≤ K') (h3' : P ≤ P') (h4 : U ≤ U') (h5 : D ≤ D')
    (h6 : O ≤ O') :
    progWireLQ nres I H K P U D O ≤ progWireLQ nres' I' H' K' P' U' D' O' := by
  unfold progWireLQ
  have := Nat.mul_le_mul h2' (show max 10 (5 + max K P) ≤ max 10 (5 + max K' P') by omega)
  have := Nat.div_le_div_right (c := 4) this
  omega

/-- **Wire measure of a compiled program, weighted form.** For every entity schema `ets`,
    number of result slots `nres`, IR code `c` and program `pp` that `compileProg ets nres c`
    returns, the wire measure `wProg pp` is at most
    `progWireLQ nres (IR.bound c) (IR.bound c) (codeAtomL c) (codePay c) (uidCount c) D
    (max (codeOpMax c) (IR.bound c))`, where `D` is the number of bytes of the arena of
    `pp`: an instruction of weight `SzQ.pw` 0 counts 5 bytes, and the weights sum to at most
    `IR.bound c`. -/
theorem wProg_LQ {ets : EntitySchema} {nres : Nat} {c : Code} {pp : PProg}
    (h : compileProg ets nres c = .ok pp) :
    wProg pp ≤ progWireLQ nres (IR.bound c) (IR.bound c) (SzL.codeAtomL c) (codePay c)
      (uidCount c) pp.arena.data.size (max (SzW.codeOpMax c) (IR.bound c)) := by
  have hsz := Cedarc.Pass.compileProg_size h
  obtain ⟨cp, hcp, hn, hp, -⟩ := SzW.compileProg_parts h
  have hasm : ∃ L code, IR.asm #[] 0 c = .ok (L, code) ∧ cp.instrs = code.toArray := by
    unfold IR.assemble at hcp
    obtain ⟨⟨L, code⟩, h1, h2⟩ := except_bind_ok_iff.1 hcp
    simp only [Except.ok.injEq] at h2; subst h2
    exact ⟨L, code, h1, rfl⟩
  obtain ⟨L, code, hac, hci⟩ := hasm
  obtain ⟨hatL, -, -⟩ := SzL.asm_L hac
  have hjs := asm_J hac
  have hpay := asm_pay hac
  have hhs := SzQ.asm_psum_le c hac
  obtain ⟨-, -, htg⟩ := asm_atom_bound c L code hac
  have hlen : code.length ≤ IR.bound c := by
    have := assemble_length hcp; rw [hci] at this; simpa using this
  have hop : SzW.asmOpMax c = code.foldr (fun i n => max (SzW.opNum i) n) 0 := by
    unfold SzW.asmOpMax; rw [hac]
  have hO := SzW.asmOpMax_le c
  generalize hF : (resolveHints ets (Steps.progCode cp)).instrs.toList = F
  have hFj : SzL.jsum F ≤ SzL.jsum code := by
    rw [← hF]
    simp only [resolveHints, Array.toList_map, SzL.jsum_resolve]
    have := SzL.jsum_progCode cp
    rw [hci] at this; simpa using this
  have hFh : SzQ.psum F ≤ SzQ.psum code := by
    rw [← hF]
    simp only [resolveHints, Array.toList_map, psum_resolve]
    have := psum_progCode cp
    rw [hci] at this; simpa using this
  have hFm : ∀ k ∈ F, (SzL.instrAtomL k ≤ SzL.codeAtomL c ∧ instrPay k ≤ codePay c) ∧
      (∀ t ∈ instrTargets k, t ≤ IR.bound c) ∧
      SzW.opNum k ≤ SzW.asmOpMax c := by
    intro k hk
    rw [← hF] at hk
    simp only [resolveHints, Array.toList_map, List.mem_map] at hk
    obtain ⟨k0, hk0, rfl⟩ := hk
    obtain ⟨f, i, hi, rfl, hf⟩ := SzW.progCode_mem hk0
    rw [hci] at hi hf
    simp only [List.size_toArray] at hf
    refine ⟨⟨?_, ?_⟩, fun t ht => ?_, ?_⟩
    · rw [SzL.instrAtomL_resolve, SzL.instrAtomL_remap]; exact hatL i hi
    · rw [instrPay_resolve, instrPay_remap]; exact hpay i hi
    · rw [SzW.instrTargets_resolve, SzW.instrTargets_remap, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      have := htg i hi t0 ht0
      have := hf t0 this
      omega
    · rw [SzW.opNum_resolve, SzW.opNum_remap, hop]; exact le_foldr_max_of_mem SzW.opNum hi
  have hpl : pp.prog.toList =
      F.map (toPInstr (seedLits (resolveHints ets (Steps.progCode cp)).lits).2) := by
    rw [hp, Array.toList_map, hF]
  have hs := sum_wire_Q (seedLits (resolveHints ets (Steps.progCode cp)).lits).2 F
    (fun k hk => (hFm k hk).1)
  have hm := SzW.foldr_max_le_of instrNum
    (max (IR.bound c) (max (SzL.codeAtomL c) (max (SzW.codeOpMax c) (IR.bound c))))
      pp.prog.toList (fun j hj => by
      rw [hpl, List.mem_map] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      obtain ⟨-, h2, h3⟩ := hFm k hk
      refine le_trans (SzL.instrNum_toP_L _ k (IR.bound c) h2) ?_
      have := SzL.instrAtomL_le k
      have := (hFm k hk).1.1
      omega)
  have hFl : F.length = pp.prog.size := by
    rw [← Array.length_toList, hpl, List.length_map]
  rw [← hpl] at hs
  have hH : SzQ.psum F * max 10 (5 + max (SzL.codeAtomL c) (codePay c)) ≤
      IR.bound c * max 10 (5 + max (SzL.codeAtomL c) (codePay c)) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold wProg wProgram progWireLQ
  rw [hn]
  rw [← hFl] at hsz
  omega

/-- Returns the bound on the wire measure of a program with `nres` result slots, instruction
    bound `b`, atom measure `a`, payload `P` and `E` request environments, whose arena has at
    most `L` bytes: `progWireLQ` with `b` instructions of total weight at most `b`, `E + b / 2`
    table entries, an arena term equal to the smaller of `(E + b / 2) * (a + 5)` and `L`, and
    slots and depths at most `max nres b`. -/
def progWireA (nres b a P E L : Nat) : Nat :=
  progWireLQ nres b b a P (E + b / 2) (min ((E + b / 2) * (a + 5)) L) (max nres b)

/-- **Wire measure of a program, literal-sum form.** For every program `pp` that
    `compileProg ets nres c` returns, where the code `c` satisfies `SzU.CodeU c b d a E`,
    `SzU.LitsU c b E`, `codePay c ≤ P` and `SzW.codeOpMax c ≤ nres`, and for every list `S`
    that contains the literals of `c`, the wire measure `wProg pp` is at most
    `progWireA nres b a P E (SzLI.litSum S)`. -/
theorem wProg_le_of_PA {ets : EntitySchema} {nres : Nat} {c : Code} {pp : PProg}
    {b d a P E : Nat} {S : List Lit} (h : compileProg ets nres c = .ok pp)
    (hB : SzU.CodeU c b d a E) (hL : SzU.LitsU c b E) (hP : codePay c ≤ P)
    (hO : SzW.codeOpMax c ≤ nres) (hS : SzA.codeLits c ⊆ S) :
    wProg pp ≤ progWireA nres b a P E (SzLI.litSum S) := by
  have h1 := wProg_LQ h
  have h2 := SzI.compileProg_arena_le_lits5 h
  have h2' := SzLI.compileProg_arena_le_sum h hS
  obtain ⟨hb, hu, -, -, haL⟩ := hB
  have h3 : (SzA.codeLits c).length * (SzL.codeAtomL c + 5) ≤ (E + b / 2) * (a + 5) :=
    Nat.mul_le_mul (by unfold SzU.LitsU at hL; omega) (by omega)
  unfold progWireA
  exact le_trans h1
    (progWireLQ_mono (le_refl _) hb hb haL hP (by omega) (Nat.le_min.2 ⟨le_trans h2 h3, h2'⟩)
      (by omega))

end SzP

open SzP SzU

/-! ### The wire measure of the programs of a compiled set -/

/-- Returns the bound on the wire measure of the block of the template `t` on the schema `s`:
    `progWireA` with one result slot, the payload `templatePay t`, the bound of the full block
    (`.full`) or of the decision block (`.decision`), and the literal sum of the literals of `t`
    and of the actions of `s`. -/
def tplWireP (s : Schema) (kind : Kind) (t : Template) : Nat :=
  let L := SzLI.litSum (SzLI.templateLits t ++ SzLI.actLits s.environments)
  match kind with
  | .full => progWireA 1 (SzI.tplFullCodeW s t)
      (max (templateAtomMax t) (schemaAtomMax s)) (templatePay t) s.environments.length L
  | .decision => progWireA 1 (SzI.tplDecCodeW s t)
      (max (templateAtomMax t) (schemaAtomMax s)) (templatePay t) s.environments.length L

/-- Returns the bound on the wire measure of the programs of the set that
    `compileSetT inp s kind` returns: the sum of `progWireA` on the main program (instruction
    bound `fullCodeW` for `.full`, `decCodeW` for `.decision`) and on the forbids program
    (`decCodeW` on the static forbids), with the payload `polPay inp.statics` and the literal
    sums of the static policies and of the static forbids with the actions of the schema, and
    of `tplWireP` on each template. -/
def progSumP (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  let E := s.environments.length
  let ps := inp.statics
  let A := max (polAtomMax ps) (schemaAtomMax s)
  let P := polPay ps
  let acts := SzLI.actLits s.environments
  let L := SzLI.litSum (SzLI.polLits ps ++ acts)
  (match kind with
   | .full => progWireA ps.length (SzI.fullCodeW s.environments ps) A P E L
   | .decision => progWireA 1 (SzI.decCodeW s.environments ps) A P E L) +
  (inp.templates.map fun p => tplWireP s kind p.2).sum +
  progWireA 1 (SzI.decCodeW s.environments (SzI.forbidsOf ps)) A P E
    (SzLI.litSum (SzLI.polLits (SzI.forbidsOf ps) ++ acts))

namespace SzP

/-- **Wire measure of the programs of a compiled set, payload form.** For every set `cps` that
    `compileSetT inp s kind` returns, the wire measure of its programs `SzW.progSum cps` is at
    most `progSumP inp s kind`. -/
theorem progSum_le_P {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    (h : compileSetT inp s kind = .ok cps) :
    SzW.progSum cps ≤ progSumP inp s kind := by
  obtain ⟨ms, hms, hfull, hdec, htpl, hforb⟩ := SzW.compileSetT_progs h
  have hT := (Cedarc.Proof.typePolicies_inv hms).2.2
  have htp : ∀ (x : TemplateID × Template) (pt : PTemplate),
      compileTemplate x.1 x.2 s kind .dispatch = .ok pt → wProg pt.prog ≤ tplWireP s kind x.2 := by
    intro x pt hc
    have hp := SzW.compileTemplate_parts hc
    cases kind with
    | full =>
      obtain ⟨m, hm, hcp⟩ := SzW.templateBlock_code (hp.2.1 rfl)
      exact wProg_le_of_PA hcp (tplFullCode_UW .dispatch hm) (tplFullCode_LW .dispatch hm)
        (le_trans (fullTemplateCode_pay_le .dispatch hm) (trueified_pay x.1 x.2))
        (SzO.fullCodeOf_ops_le _ _ _)
        (List.Subset.trans (SzLI.fullTemplateCode_lits .dispatch hm)
          (SzLI.app_sub (fun _ h => h) SzLI.actLits_envsLive))
    | decision =>
      obtain ⟨m, hm, hcp⟩ := SzW.templateDecisionBlock_code (hp.2.2 rfl)
      exact wProg_le_of_PA hcp (tplDecCode_UW hm rfl (SzI.exprNodes_trueified_le x.1 x.2)
        (trueified_atoms x.1 x.2)) (tplDecCode_LW hm rfl (SzI.exprNodes_trueified_le x.1 x.2))
        (le_trans (blockCode_pay_le hm) (trueified_pay x.1 x.2))
        (le_trans (SzO.decisionCodeOf_ops_le _ _) (Nat.zero_le _))
        (List.Subset.trans (SzLI.blockCode_lits hm)
          (SzLI.app_sub (fun _ h => h) SzLI.actLits_envsLive))
  have hsumT := SzI.compileSetT_templates_sum h (fun t : PTemplate => wProg t.prog)
    (fun x => tplWireP s kind x.2) htp
  have hf : (cps.forbids.map wProg).getD 0 ≤
      progWireA 1 (SzI.decCodeW s.environments (SzI.forbidsOf inp.statics))
        (max (polAtomMax inp.statics) (schemaAtomMax s)) (polPay inp.statics)
        s.environments.length
        (SzLI.litSum (SzLI.polLits (SzI.forbidsOf inp.statics) ++
          SzLI.actLits s.environments)) := by
    cases hfo : cps.forbids with
    | none => simp
    | some f =>
      have hc : compileProg s.ets 1
          (DecisionPath.codeOf s.environments (forbidsAsPermits inp.statics ms)) = .ok f :=
        SzW.forbidsProg_code (hforb f hfo)
      simpa using wProg_le_of_PA hc (forbidsCode_UW hT) (forbidsCode_LW hT) (forbidsCode_pay_le hT)
        (le_trans (SzO.decisionCodeOf_ops_le _ _) (Nat.zero_le _)) (SzLI.forbidsCode_lits hT)
  unfold SzW.progSum progSumP
  cases kind with
  | full =>
    have hmain := wProg_le_of_PA (SzW.fullProg_code (hfull rfl)) (fullCode_U .dispatch hT)
      (fullCode_L .dispatch hT)
      (fullCode_pay_le .dispatch hT) (SzO.fullCode_ops_le .dispatch hT)
      (SzLI.fullCode_lits .dispatch hT)
    dsimp only
    omega
  | decision =>
    have hmain := wProg_le_of_PA (SzW.decisionProg_code (hdec rfl)) (decisionCode_UW hT)
      (decisionCode_LW hT)
      (decisionCode_pay_le hT) (le_trans (SzO.decisionCode_ops_le _ _ _) (Nat.zero_le _))
      (SzLI.decisionCode_lits hT)
    dsimp only
    omega

end SzP

/-- Returns the wire measure of the Lean input `inp`, schema `s`, kind `kind` and metadata `md`:
    the maximum of `linkTypesFitBound inp s`, the bound `inp.links.length * digestRowBound inp`
    of the links digest input, and the sum of `wMeta md`, `ltSecI inp s`, `wireInputI inp s` and
    the bound `progSumP inp s kind` of the programs.

    The metadata enters the measure as the summand `wMeta md`. For metadata with a hash and a
    schema id of 32 bytes and no section, `wMeta md` is 76 plus the number of bytes of the
    payload. The following numbers of policies are computed from the definitions of the measures
    for static policy sets with atoms of at most 64 bytes, policies of 10 nodes, key payloads of
    at most 64 bytes and metadata of wire measure 100, and `cedarcWireMeasP inp s kind md ≤ 2^30`
    holds up to them.

    When every policy is a forbid scoped to every action: for the kind full, 29629 policies over
    10 request environments and 217808 policies over one environment; for the kind decision,
    28941 policies over 10 request environments and 214105 policies over one environment. When
    every policy is a forbid scoped to all the environments, 10147 policies over 30 request
    environments and 3073 over 100. When each policy is scoped to actions with one environment
    and one policy in ten is a forbid, 397012 policies over 30 environments. -/
def cedarcWireMeasP (inp : Cedarc.TInput) (s : Schema) (kind : Kind) (md : Wire.Metadata) : Nat :=
  max (linkTypesFitBound inp s) (max (inp.links.length * digestRowBound inp)
    (wMeta md + ltSecI inp s + wireInputI inp s + progSumP inp s kind))

namespace SzP

theorem wire_le_P {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    {lt : List (UInt32 × ByteArray)} (hc : compileSetT inp s kind = .ok cps)
    (hl : linkTypesSection inp s = .ok lt) (md : Wire.Metadata) :
    wMeta md + lt.length + (lt.map wSec).sum + SzW.wireInput inp + SzW.progSum cps ≤
      wMeta md + ltSecI inp s + wireInputI inp s + progSumP inp s kind := by
  have h1 := SzI.linkTypesSection_le_I hl
  have h2 := SzW.wireInput_le inp s
  have h3 := progSum_le_P hc
  unfold wireInputI
  omega

end SzP

/-- **The format measure is bounded by the input measure, payload form.** For every Lean input
    `inp`, schema `s`, kind `kind` and metadata `md`, the format measure
    `cedarcFormatMeas inp s kind md` is at most `cedarcWireMeasP inp s kind md`. -/
theorem cedarcFormatMeas_le_P (inp : Cedarc.TInput) (s : Schema) (kind : Kind)
    (md : Wire.Metadata) : cedarcFormatMeas inp s kind md ≤ cedarcWireMeasP inp s kind md := by
  have h1 := linkTypesFitMeas_le inp s
  unfold cedarcFormatMeas cedarcWireMeasP
  split
  · rename_i cps hc
    have h2 := wDigest_le hc
    split
    · rename_i lt hl
      have h3 := SzW.wireMeasL_le_input hc md lt
      have h4 := SzP.wire_le_P hc hl md
      omega
    · omega
  · omega

end CedarcProofs

namespace CedarcProofs

/-! ### The smaller of the two input measures -/

end CedarcProofs
