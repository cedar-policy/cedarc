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
  CedarxSpec.Thm.VM.SimLits — `SimOK` for the literal pushes
  `.pushStr`, `.pushUid`, `.pushIp` (packed `pshref TAG_* refs[l]!`), the
  variable loads `.loadVar v` (packed `ldvar_ v`), and the unary opcodes on arena
  values `.isEmpty`, `.isType ety`, `.like p` (packed `isempt`, `istype`,
  `strlik`).

  * Literal pushes: `LitsRel` says the arena holds literal `l` at `refs[l]!`. A
    literal of the wrong kind makes the abstract step fault.
  * `loadVar`: the VM erases the request value into the arena with `eraseP`,
    which never fails (`eraseP_some`). `eraseP_corr` (with `EnvRel.ctx` for the
    context) relates the result, and `erase_canonical` gives canonicity. The
    rest of the stack and the literals survive the arena growth
    (`StackRel.extend`, `LitsRel.extend`); `Fits` is the `UInt32` bound.
  * `isEmpty`, `isType`, `like`: the operand cell holds an arena ref (`VCorr`),
    whose set count, UID type string, or string the VM reads. `encName_eq_iff`
    turns the type-string comparison into Cedar's `ety == uid.ty`. Any other
    operand makes Cedar's `apply₁` return `typeError`, so the abstract step
    faults.
-/
module

public import CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrBasic
import CedarxSpec.Thm.VM.SimScalar
import CedarxSpec.Thm.VM.NameEnc
import CedarxSpec.Thm.VM.ArenaWF
import all Cedar.Data.Set

namespace Cedarx.Simulate

open Cedar.Spec
open Cedar.Data
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### `eraseP` never fails -/

mutual
private theorem eraseP_some (a : Arena) : ∀ (v : Value), ∃ p, eraseP a v = some p
  | .prim (.bool _) => ⟨_, by rw [eraseP]⟩
  | .prim (.int _) => ⟨_, by rw [eraseP]⟩
  | .prim (.string _) => ⟨_, by rw [eraseP]⟩
  | .prim (.entityUID _) => ⟨_, by rw [eraseP]⟩
  | .ext (.decimal _) => ⟨_, by rw [eraseP]⟩
  | .ext (.datetime _) => ⟨_, by rw [eraseP]⟩
  | .ext (.duration _) => ⟨_, by rw [eraseP]⟩
  | .ext (.ipaddr _) => ⟨_, by rw [eraseP]⟩
  | .set (.mk vs) => by
    obtain ⟨⟨a1, refs⟩, h⟩ := eraseListP_some a vs
    exact ⟨_, by rw [eraseP, h]; rfl⟩
  | .record (.mk kvs) => by
    obtain ⟨⟨a1, fs⟩, h⟩ := eraseFieldsP_some a kvs
    exact ⟨_, by rw [eraseP, h]; rfl⟩

private theorem eraseListP_some (a : Arena) : ∀ (vs : List Value), ∃ p, eraseListP a vs = some p
  | [] => ⟨_, by rw [eraseListP]⟩
  | v :: vs => by
    obtain ⟨⟨a1, r⟩, h1⟩ := eraseP_some a v
    obtain ⟨⟨a2, rs⟩, h2⟩ := eraseListP_some a1 vs
    exact ⟨_, by rw [eraseListP, h1]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [h2]; rfl⟩

private theorem eraseFieldsP_some (a : Arena) :
    ∀ (kvs : List (String × Value)), ∃ p, eraseFieldsP a kvs = some p
  | [] => ⟨_, by rw [eraseFieldsP]⟩
  | (k, v) :: kvs => by
    obtain ⟨⟨a1, vr⟩, h1⟩ := eraseP_some (a.pushStr k).1 v
    obtain ⟨⟨a2, rest⟩, h2⟩ := eraseFieldsP_some a1 kvs
    exact ⟨_, by rw [eraseFieldsP]; simp only [Option.bind_eq_bind]; rw [h1]; simp only [Option.bind_some]; rw [h2]; rfl⟩
end

/-! ### Literal pushes -/

public theorem sim_pushStr (l : Nat) : SimOK (.pushStr l) := by
  sim_intro
  simp only [toPInstr, exec1, strLit, stepInstr]
  cases hlit : env.lits[l]? with
  | none => simp [pushLit, stepRel_fault]
  | some lit =>
    cases lit with
    | str s =>
      simp only [pushLit, push, StepRel]
      have hv := hl l _ hlit
      refine rel_put hts hps hlen hst hl ?_ (canonical_prim _)
      simp only [CellCorr, valTag, UInt32.toUInt32_toUInt64]
      exact ⟨trivial, hv⟩
    | uid _ => simp [pushLit, stepRel_fault]
    | ip _ => simp [pushLit, stepRel_fault]

public theorem sim_pushUid (l : Nat) : SimOK (.pushUid l) := by
  sim_intro
  simp only [toPInstr, exec1, uidLit, stepInstr]
  cases hlit : env.lits[l]? with
  | none => simp [pushLit, stepRel_fault]
  | some lit =>
    cases lit with
    | uid u =>
      simp only [pushLit, push, StepRel]
      have hv := hl l _ hlit
      refine rel_put hts hps hlen hst hl ?_ (canonical_prim _)
      simp only [CellCorr, valTag, UInt32.toUInt32_toUInt64]
      exact ⟨trivial, hv⟩
    | str _ => simp [pushLit, stepRel_fault]
    | ip _ => simp [pushLit, stepRel_fault]

public theorem sim_pushIp (l : Nat) : SimOK (.pushIp l) := by
  sim_intro
  simp only [toPInstr, exec1, ipLit, stepInstr]
  cases hlit : env.lits[l]? with
  | none => simp [pushLit, stepRel_fault]
  | some lit =>
    cases lit with
    | ip net =>
      simp only [pushLit, push, StepRel]
      have hv := hl l _ hlit
      refine rel_put hts hps hlen hst hl ?_ (by simp [Canonical])
      simp only [CellCorr, valTag, UInt32.toUInt32_toUInt64]
      exact ⟨trivial, hv⟩
    | str _ => simp [pushLit, stepRel_fault]
    | uid _ => simp [pushLit, stepRel_fault]

/-! ### Variable loads -/

/-- The value the VM erases for a variable. -/
private def valP (req : Request) : Var → Value
  | .principal => .prim (.entityUID req.principal)
  | .action    => .prim (.entityUID req.action)
  | .resource  => .prim (.entityUID req.resource)
  | .context   => .record req.context

private theorem erase_valP (req : Request) (v : Var) : erase (valP req v) = varValue req v := by
  cases v <;> simp [valP, varValue]

private theorem valP_ok (req : Request) (hctx : InputOK (.record req.context)) (v : Var) :
    InputOK (valP req v) := by
  cases v
  · simp [valP, InputOK, EraseNodup, RecSorted]
  · simp [valP, InputOK, EraseNodup, RecSorted]
  · simp [valP, InputOK, EraseNodup, RecSorted]
  · exact hctx

private theorem varValue_shape (req : Request) (v : Var) :
    (∀ b, varValue req v ≠ .prim (.bool b)) ∧ isNum (valTag (varValue req v)) = false := by
  cases v
  case context =>
    rcases h : req.context with ⟨kvs⟩
    simp [varValue, h, erase, valTag]
  all_goals simp [varValue, valTag]

/-- `loadVar` once the VM's `match` on the variable is resolved to `valP`. -/
private theorem sim_loadVar_aux (v : Var) (cap : Nat) (env : Env) (refs : Array Ref)
    (envP : SemEnv) (pc : Nat) (stk : List Value) (tags : ByteArray) (pays : Array UInt64)
    (arena : Arena) (henv : EnvRel env envP) (hts : tags.size = cap) (hps : pays.size = cap)
    (hst : StackRel arena tags pays stk) (hl : LitsRel arena env.lits refs) (hlen : stk.length < cap)
    (out : StepOut)
    (hout : out = match eraseP arena (valP env.req v) with
      | some (a, r) =>
        if a.fits then
          StepOut.next ⟨pc+1, stk.length+1, tags.set! stk.length (a.tag r),
            pays.set! stk.length r.toUInt64, a⟩
        else .halt .outOfMemory a
      | none => .halt .fault default)
    (hfits : Fits out) :
    StepRel cap env.lits refs (exec1 env { pc := pc, stack := stk } (.loadVar v)) out := by
  obtain ⟨⟨a', r⟩, he⟩ := eraseP_some arena (valP env.req v)
  rw [he] at hout
  cases hf : a'.fits
  · simp only [hf, Bool.false_eq_true, ite_false] at hout
    subst hout; simp only [exec1, push, StepRel]
  simp only [hf, ite_true] at hout
  subst hout
  simp only [Fits] at hfits
  have hok := valP_ok env.req henv.ctx v
  obtain ⟨hext, hv⟩ := eraseP_corr hok.1 he hfits
  rw [erase_valP] at hv
  have hshape := varValue_shape env.req v
  simp only [exec1, push, StepRel]
  refine rel_put hts hps hlen (hst.extend hext) (hl.extend hext) ?_ ?_
  · rw [hv.tag]
    refine cell_of_vcorr (fun h => ?_) hshape.2 hv
    obtain ⟨b, e⟩ := tagOf_bool h; exact hshape.1 b e
  rw [← erase_valP]
  exact erase_canonical hok.2

public theorem sim_loadVar (v : Var) : SimOK (.loadVar v) := by
  sim_intro
  refine sim_loadVar_aux v cap env refs envP _ stk tags pays arena (by assumption) hts hps hst hl
    hlen _ ?_ (by assumption)
  have hreq : envP.req = env.req := (by assumption : EnvRel env envP).req
  cases v <;> (simp only [toPInstr, stepInstr, valP, hreq]; rfl)

/-! ### Unary opcodes on arena values -/

private theorem isEmpty_err {v : Value} (h : ∀ s, v ≠ .set s) :
    apply₁ .isEmpty v = .error .typeError := by
  unfold apply₁; split <;> simp_all

private theorem is_err {ety : EntityType} {v : Value} (h : ∀ u, v ≠ .prim (.entityUID u)) :
    apply₁ (.is ety) v = .error .typeError := by
  unfold apply₁; split <;> simp_all

private theorem like_err {p : Pattern} {v : Value} (h : ∀ s, v ≠ .prim (.string s)) :
    apply₁ (.like p) v = .error .typeError := by
  unfold apply₁; split <;> simp_all

private theorem set_isEmpty_iff (vs : List Value) :
    (Set.mk vs).isEmpty = (vs.length == 0) := by
  cases vs <;> simp [Set.isEmpty, Set.empty]

public theorem sim_isEmpty : SimOK .isEmpty := by
  sim_intro
  simp only [toPInstr, exec1, unary]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons] at *
  by_cases hs : ∃ s, v = .set s
  · obtain ⟨⟨vs⟩, rfl⟩ := hs
    simp only [CellCorr] at h₁
    obtain ⟨_, hv⟩ := h₁
    have hcnt : arena.setCount (pays[rest.length]!).toUInt32 = vs.length := by
      simp only [VCorr] at hv; exact hv.2.2.1
    simp only [apply₁, finish, erase_prim, stepInstr, Nat.add_sub_cancel, hcnt, StepRel]
    refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
    rw [set_isEmpty_iff]
    cases vs <;> simp [CellCorr]
  · rw [isEmpty_err (fun s h => hs ⟨s, h⟩), finish_fault]; exact stepRel_fault _

public theorem sim_isType (ety : EntityType) : SimOK (.isType ety) := by
  sim_intro
  simp only [toPInstr, exec1, unary]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons] at *
  by_cases hs : ∃ u, v = .prim (.entityUID u)
  · obtain ⟨u, rfl⟩ := hs
    simp only [CellCorr] at h₁
    obtain ⟨_, hv⟩ := h₁
    have hty : arena.readUidType (pays[rest.length]!).toUInt32 = encName u.ty := by
      simp only [VCorr, UidAt] at hv; exact hv.2.2.2.1
    simp only [apply₁, finish, erase_prim, stepInstr, Nat.add_sub_cancel, hty, StepRel]
    refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
    have hiff : (encName u.ty == encName ety) = (ety == u.ty) := by
      cases h : (ety == u.ty)
      · simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
        intro he; exact h (encName_eq_iff.mp he).symm
      · simp only [beq_iff_eq] at h ⊢; rw [h]
    rw [hiff]
    cases (ety == u.ty) <;> simp [CellCorr]
  · rw [is_err (fun u h => hs ⟨u, h⟩), finish_fault]; exact stepRel_fault _

/-- On literals the arena holds, `actTargetP` on the refs finds the target
    `actTarget` finds on the literal indices. -/
private theorem actTargetP_eq {a : Arena} {lits : Array Lit} {refs : Array Ref}
    (hl : LitsRel a lits refs) (u : EntityUID) :
    ∀ (tbl : List (Nat × Nat)) (d t : Nat), actTarget lits u tbl d = some t →
      actTargetP a u (tbl.map fun (l, t) => (refs[l]!, t)) d = t
  | [], d, t, h => by
    simp only [actTarget, Option.some.injEq] at h
    simp [actTargetP, h]
  | (l, t') :: tbl, d, t, h => by
    simp only [actTarget] at h
    cases hlit : lits[l]? with
    | none => simp [hlit] at h
    | some lit =>
      cases lit with
      | uid w =>
        have hv := hl l _ hlit
        simp only [litValue, VCorr, UidAt] at hv
        obtain ⟨-, -, -, hty, heid⟩ := hv
        simp only [hlit] at h
        simp only [List.map, actTargetP, hty, heid]
        by_cases hw : w = u
        · subst hw
          simp only [↓reduceIte, Option.some.injEq] at h
          simp [h]
        · simp only [hw, ↓reduceIte] at h
          have hne : ¬ (encName w.ty = encName u.ty ∧ w.eid = u.eid) := by
            rintro ⟨h1, h2⟩
            exact hw (by cases w; cases u; simp_all [encName_eq_iff])
          have hb : (encName w.ty == encName u.ty && w.eid == u.eid) = false := by
            simpa [Bool.and_eq_true, beq_iff_eq] using hne
          rw [hb]
          exact actTargetP_eq hl u tbl d t h
      | str _ => simp [hlit] at h
      | ip _ => simp [hlit] at h

public theorem sim_jmpAct (v : Var) (tbl : List (Nat × Nat)) (d : Nat) : SimOK (.jmpAct v tbl d) := by
  sim_intro_env
  simp only [toPInstr, exec1, stepInstr]
  cases hv : varUid env.req v with
  | none => simp only [henv.req, hv]; exact stepRel_fault _
  | some a =>
    cases h : actTarget env.lits a tbl d with
    | none => simp only [henv.req, hv, h]; exact stepRel_fault _
    | some t =>
      simp only [StepRel, henv.req, hv, h, actTargetP_eq hl _ tbl d t h]
      exact rel_keep hts hps hst hl

public theorem sim_like (p : Pattern) : SimOK (.like p) := by
  sim_intro
  simp only [toPInstr, exec1, unary]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons] at *
  by_cases hs : ∃ s, v = .prim (.string s)
  · obtain ⟨s, rfl⟩ := hs
    simp only [CellCorr] at h₁
    obtain ⟨_, hv⟩ := h₁
    have hstr : arena.readStr (pays[rest.length]!).toUInt32 = s := by
      simp only [VCorr, StrAt] at hv; exact hv.2.2
    simp only [apply₁, finish, erase_prim, stepInstr, Nat.add_sub_cancel, hstr, StepRel]
    refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)
    cases (wildcardMatch s p) <;> simp [CellCorr]
  · rw [like_err (fun s h => hs ⟨s, h⟩), finish_fault]; exact stepRel_fault _

end Cedarx.Simulate
