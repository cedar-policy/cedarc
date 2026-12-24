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

import CedarxProofs.ProtoRec

/-!
# Values in the protobuf loader

`value`, `set_value`, `record_value` and `map_entry` (`kernel/src/proto.rs`) against
`CedarProto`'s `Expr`, `Set`, `Record` and map-entry messages and `exprToValue` (restated in
`Cedarx.Proto`): the kernel value the loader returns stands for the erasure of the Cedar value
(`ProtoRec.VRel`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim Value Expr ExtFun Attr)
open Cedar.Spec.Proto (ExprKind)

namespace CedarxProofs.ProtoValues

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName CedarxProofs.ProtoValue
open CedarxProofs.ProtoExpr CedarxProofs.ProtoRec CedarxProofs.Pack
open Cedarx.Packed (Canonical CanonicalList_iff CanonicalFields_iff)
open private parseMessageHelper from Protobuf.Message

theorem vrel_prim {p : Prim} {pv : pack.PValue} (h : VR (.prim p) pv) : VRel (.prim p) pv := by
  unfold VRel; rw [Cedarx.InstrSem.erase]; exact ⟨h, by simp [Cedarx.Packed.RecSorted], Cedarx.Packed.canonical_prim _⟩

/-- The kernel value of an extension value. -/
def extPV : proto.Ext → pack.PValue
  | .Decimal x => .Decimal x
  | .Datetime x => .Datetime x
  | .Duration x => .Duration x
  | .Ip v6 pre hi lo => .Ip v6 pre hi lo

theorem vrel_ext {t : proto.Ext} {v : Value} (h : ExtR t v) : VRel v (extPV t) := by
  unfold VRel
  have hv : ∃ x, v = .ext x := by
    cases t <;> simp only [ExtR] at h
    · exact ⟨_, h⟩
    · obtain ⟨ip, rfl, -⟩ := h; exact ⟨_, rfl⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  refine ⟨?_, by obtain ⟨x, rfl⟩ := hv; simp [Cedarx.Packed.RecSorted], by obtain ⟨x, rfl⟩ := hv; simp [Canonical]⟩
  cases t with
  | Decimal x => simp only [ExtR] at h; subst h; rw [Cedarx.InstrSem.erase]; exact VR.dec x
  | Datetime x => simp only [ExtR] at h; subst h; rw [Cedarx.InstrSem.erase]; exact VR.dt x
  | Duration x => simp only [ExtR] at h; subst h; rw [Cedarx.InstrSem.erase]; exact VR.dur x
  | Ip v6 pre hi lo =>
    obtain ⟨ip, rfl, hf⟩ := h
    rw [Cedarx.InstrSem.erase]; exact VR.ip ip v6 pre hi lo hf

theorem literal_ok (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length) (hse : s.val ≤ e.val)
    {pv : pack.PValue} (h : proto.literal b s e = ok (.Ok pv)) :
    ∃ p : Prim, Runs (parseMessageHelper (e.val - s.val) default) (sBytes b) s.val e.val p ∧
      VR (.prim p) pv := by
  unfold proto.literal at h
  exact literal_loop_ok b s e he _ false s default pv hse (fun _ => rfl) (fun h => by cases h) h

theorem mergeSet_default (x : ExprKind.Set) : ExprKind.mergeSet (default : Expr) x = .set x.elts.toList :=
  rfl

theorem mergeRecord_default (x : ExprKind.Record) :
    ExprKind.mergeRecord (default : Expr) x = .record x.items.toList := rfl

theorem mergeExtApp_default (x : ExprKind.ExtensionFunctionApp) :
    ExprKind.mergeExtApp (default : Expr) x = .call x.fn x.args.toList := rfl

/-- The function applied to the fields of a record by `exprToValue`. -/
def fieldVal (ae : Attr × Expr) : Except String (Attr × Value) :=
  do .ok (ae.1, ← Cedarx.Proto.exprToValue ae.2)

/-- The `Field Expr` instance of the map entries of a `Record` inside `exprField (m + 2)`. -/
abbrev FE (m : Nat) : _root_.Proto.Field Expr := @_root_.Proto.Message.instField Expr _ (EM (m + 1))

theorem value_kind_15 {f : Std.U32} {r : Bool} (h : proto.is_value_kind f = ok r) (hr : r = true)
    (h1 : ¬ f = 1#u32) (h9 : ¬ f = 9#u32) (h14 : ¬ f = 14#u32) : f.val = 15 := by
  unfold proto.is_value_kind at h
  simp only [h1, h9, h14, ↓reduceIte] at h
  have := ok_inj h
  subst hr
  have : f = 15#u32 := by simpa using this.symm
  rw [this]; rfl

section
variable (b : Slice Std.U8)

set_option maxHeartbeats 1600000 in
open _root_.Proto in
mutual

theorem value_loop_ok (hx : ExtAgree) (s e : Std.Usize) (he : e.val ≤ b.length) (m : Nat) (depth : Std.U32)
    (hd : depth.val < 128) :
    ∀ (v : pack.PValue) (seen : Bool) (p : Std.Usize) (acc : Expr) (pv : pack.PValue),
      p.val ≤ e.val → e.val - s.val ≤ m → s.val ≤ p.val →
      (seen = false → acc = default) →
      (seen = true → ∃ val, Cedarx.Proto.exprToValue acc = .ok val ∧ VRel val v) →
      proto.value_loop b s e depth v seen p = ok (.Ok pv) →
      ∃ x : Expr, Runs (@parseMessageHelper Expr _ (EM (m + 1)) (e.val - p.val) acc)
        (sBytes b) p.val e.val x ∧
        ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val pv := by
  intro v seen p acc pv hpe hm hsp hf ht h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.value_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
        is_kind_eq] at h
      split at h
      · rename_i hk
        cases seen
        · have hacc := hf rfl
          subst hacc
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
          split at h
          · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag).wireType = .LEN := by
                rw [hw2]; rfl
              -- the rest of the message, once the kind field is read
              have rest : ∀ (g : Expr → Expr) (pv' : pack.PValue),
                  Runs (Cedarx.Proto.exprField (m + 1) ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩)
                    (sBytes b) q.val q2.val (fun r => g <$> pure r) →
                  (∃ val, Cedarx.Proto.exprToValue (g default) = .ok val ∧ VRel val pv') →
                  proto.value_loop b s e depth pv' true q2 = ok (.Ok pv) →
                  ∃ x : Expr, Runs (@parseMessageHelper Expr _ (EM (m + 1)) (e.val - p.val) default)
                    (sBytes b) p.val e.val x ∧
                    ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val pv := by
                intro g pv' hpf hvx h
                obtain ⟨xf, hfin, hv⟩ := value_loop_ok hx s e he m depth hd pv' true q2 (g default) pv hq2e hm
                  (by omega) (fun h => by cases h) (fun _ => hvx) h
                exact ⟨xf, @runs_helper_step Expr _ (EM (m + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg
                  hpf runs_apply_map_pure (by omega) hq2e hfin, hv⟩
              split at h
              · -- a literal
                rename_i hf1
                have hfv : f.val = 1 := by rw [hf1]; rfl
                obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                rcases r2 with pv' | err
                · obtain ⟨lp, hlp, hvr⟩ := literal_ok b o q2 (by omega) hoq2 hr2
                  simp only [Std.bind_ok] at h
                  refine rest _ pv' (runs_expr_lit (m := m) hfv hw (runs_message hl hlp))
                    ⟨.prim lp, by rw [mergePrim_default, Cedarx.Proto.exprToValue], vrel_prim hvr⟩ h
                · err_close h
              · rename_i hf1
                split at h
                · -- an extension call
                  rename_i hf9
                  have hfv : f.val = 9 := by rw [hf9]; rfl
                  obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                  rcases r2 with t | err
                  · obtain ⟨ea, hea, val, hev, hext⟩ := ext_app_ok b hx o q2 hoq2 m depth (by omega)
                      (by omega) t hr2
                    simp only [Std.bind_ok] at h
                    have hpf := runs_expr_ext hfv hw (@runs_message _ _ (extAppMsg m) _ _ _ _ _ _ hl hea)
                    refine rest _ (extPV t) hpf
                      ⟨val, by rw [mergeExtApp_default, Cedarx.Proto.exprToValue]; exact hev, vrel_ext hext⟩ ?_
                    cases t <;> exact h
                  · err_close h
                · rename_i hf9
                  split at h
                  · -- a set
                    rename_i hf14
                    have hfv : f.val = 14 := by rw [hf14]; rfl
                    obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                    rcases r2 with pv' | err
                    · obtain ⟨xs, hxs, val, hev, hvr⟩ := set_value_ok hx o q2 hoq2 (by omega) m depth hd
                        (by omega) pv' hr2
                      simp only [Std.bind_ok] at h
                      have hpf := runs_expr_set hfv hw (@runs_message _ _ (setMsg m) _ _ _ _ _ _ hl hxs)
                      exact rest _ pv' hpf ⟨val, by rw [mergeSet_default]; exact hev, hvr⟩ h
                    · err_close h
                  · -- a record
                    rename_i hf14
                    have hfv : f.val = 15 := value_kind_15 hb2 ‹_› hf1 hf9 hf14
                    obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                    rcases r2 with pv' | err
                    · obtain ⟨xs, hxs, val, hev, hvr⟩ := record_value_ok hx o q2 hoq2 (by omega) m depth hd
                        (by omega) pv' hr2
                      simp only [Std.bind_ok] at h
                      have hpf := runs_expr_record hfv hw (@runs_message _ _ (recordMsg m) _ _ _ _ _ _ hl hxs)
                      exact rest _ pv' hpf ⟨val, by rw [mergeRecord_default]; exact hev, hvr⟩ h
                    · err_close h
            · err_close h
          · simp at h
        · simp at h
      · rename_i hk
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          obtain ⟨xf, hfin, hv⟩ := value_loop_ok hx s e he m depth hd v seen q3 acc pv hq3e hm
            (by omega) hf ht h
          have hpf : Runs (Cedarx.Proto.exprField (m + 1) ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩)
              (sBytes b) q.val q3.val ignore :=
            runs_expr_skip (not_kind (by simpa using hk)) hsk
          exact ⟨xf, @runs_helper_step Expr _ (EM (m + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
            runs_ignore (by omega) hq3e hfin, hv⟩
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      have hpe2 : p.val = e.val := by scalar_tac
      refine ⟨acc, ?_, ht rfl⟩
      rw [hpe2, Nat.sub_self]; exact @runs_helper_done Expr _ (EM (m + 1)) _ _ _
termination_by _ _ p => (129 - depth.val, 3, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A value `proto::value` decodes is the expression cedar-spec's parser reads on the same
    bytes, and it packs the value `Cedarx.Proto.exprToValue` gives (`VRel`). -/
theorem value_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length)
    (m : Nat) (depth : Std.U32) (hm : e.val - s.val ≤ m) (pv : pack.PValue)
    (h : proto.value b s e depth = ok (.Ok pv)) :
    ∃ x : Expr, Runs (@parseMessageHelper Expr _ (EM (m + 1)) (e.val - s.val) default)
      (sBytes b) s.val e.val x ∧
      ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val pv := by
  unfold proto.value at h
  split at h
  · simp at h
  · rename_i hd'
    have hd'' : depth.val < 128 := by have := max_nest_val; scalar_tac
    exact value_loop_ok hx s e he m depth hd'' _ false s default pv hse hm (le_refl _)
      (fun _ => rfl) (fun h => by cases h) h
termination_by (129 - depth.val, 4, 0)
decreasing_by
  all_goals simp_wf

theorem set_value_loop_ok (hx : ExtAgree) (s e : Std.Usize) (he : e.val ≤ b.length) (m : Nat)
    (depth : Std.U32) (hd : depth.val < 128) :
    ∀ (vs : alloc.vec.Vec pack.PValue) (p : Std.Usize) (acc : ExprKind.Set) (pv : pack.PValue),
      p.val ≤ e.val → e.val - s.val ≤ m → s.val ≤ p.val →
      (∃ ls, acc.elts.toList.mapM Cedarx.Proto.exprToValue = .ok ls ∧ List.Forall₂ VRel ls vs.val) →
      proto.set_value_loop b e depth vs p = ok (.Ok pv) →
      ∃ x : ExprKind.Set, Runs (@parseMessageHelper _ _ (setMsg m) (e.val - p.val) acc)
        (sBytes b) p.val e.val x ∧
        ∃ val, Cedarx.Proto.exprToValue (.set x.elts.toList) = .ok val ∧ VRel val pv := by
  intro vs p acc pv hpe hm hsp hinv h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.set_value_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      split at h
      · rename_i hf1
        have hfv : f.val = 1 := by rw [hf1]; rfl
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨x, y⟩ | err
        · obtain ⟨hw2, hqx, hxy, hye, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 x y rfl
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
          have hi' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi
          have hi'' : i.val = depth.val + 1 := by scalar_tac
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
          rcases r2 with pv' | err
          · cases m with
            | zero => omega
            | succ m' =>
            obtain ⟨ex, hex, val, hev, hvr⟩ := value_ok hx x y hxy (by omega) m' i
              (by omega) pv' hr2
            simp only [Std.bind_ok] at h
            obtain ⟨vs1, hvs1, h⟩ := bind_eq_ok.mp h
            have hvs1' := push_ok hvs1
            obtain ⟨ls, hls, hrel⟩ := hinv
            obtain ⟨xf, hfin, hv⟩ := set_value_loop_ok hx s e he (m' + 1) depth hd vs1 y
              ⟨acc.elts ++ #[ex]⟩ pv hye hm (by omega)
              ⟨ls ++ [val], by simp [List.mapM_append, hls, hev],
                by rw [hvs1']; exact List.rel_append hrel (.cons hvr .nil)⟩ h
            have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
              rw [hw2]; rfl
            have hpf := runs_set_elem (m := m' + 1) (d := sBytes b) hfv hw
              (@runs_message _ _ (EM (m' + 1)) _ _ _ _ _ _ hl hex)
            exact ⟨xf, @runs_helper_step _ _ (setMsg (m' + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
              runs_apply_map_pure (by omega) hye hfin, hv⟩
          · err_close h
        · err_close h
      · rename_i hf1
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          obtain ⟨xf, hfin, hv⟩ := set_value_loop_ok hx s e he m depth hd vs q3 acc pv hq3e hm
            (by omega) hinv h
          have hne : f.val ≠ 1 := fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          have hpf := runs_set_skip (pf := Cedarx.Proto.exprField m)
            (t := (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag)) hne hsk
          exact ⟨xf, @runs_helper_step _ _ (setMsg m) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
            runs_ignore (by omega) hq3e hfin, hv⟩
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have := ok_inj h
    simp only [core.result.Result.Ok.injEq] at this
    subst this
    have hpe2 : p.val = e.val := by scalar_tac
    obtain ⟨ls, hls, hrel⟩ := hinv
    refine ⟨acc, by rw [hpe2, Nat.sub_self]; exact @runs_helper_done _ _ (setMsg m) _ _ _, _,
      exprToValue_set _ ls hls, vr_set hrel⟩
termination_by _ p => (129 - depth.val, 1, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem set_value_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length) (m : Nat)
    (depth : Std.U32) (hd : depth.val < 128) (hm : e.val - s.val ≤ m) (pv : pack.PValue)
    (h : proto.set_value b s e depth = ok (.Ok pv)) :
    ∃ x : ExprKind.Set, Runs (@parseMessageHelper _ _ (setMsg m) (e.val - s.val) default)
      (sBytes b) s.val e.val x ∧
      ∃ val, Cedarx.Proto.exprToValue (.set x.elts.toList) = .ok val ∧ VRel val pv := by
  unfold proto.set_value at h
  exact set_value_loop_ok hx s e he m depth hd _ s default pv hse hm (le_refl _)
    ⟨[], rfl, by simp [alloc.vec.Vec.new]⟩ h
termination_by (129 - depth.val, 2, 0)
decreasing_by
  all_goals simp_wf

theorem record_value_loop_ok (hx : ExtAgree) (s e : Std.Usize) (he : e.val ≤ b.length) (m : Nat)
    (depth : Std.U32) (hd : depth.val < 128) :
    ∀ (fs : alloc.vec.Vec Fld) (p : Std.Usize) (acc : ExprKind.Record) (pv : pack.PValue),
      p.val ≤ e.val → e.val - s.val ≤ m → s.val ≤ p.val →
      (∃ vals ls, acc.items.toList.mapM fieldVal = .ok vals ∧ ls.Perm vals ∧
        ls.Pairwise (fun x y => x.1 < y.1) ∧ List.Forall₂ FRel ls fs.val) →
      proto.record_value_loop b e depth fs p = ok (.Ok pv) →
      ∃ x : ExprKind.Record, Runs (@parseMessageHelper _ _ (recordMsg m) (e.val - p.val) acc)
        (sBytes b) p.val e.val x ∧
        ∃ val, Cedarx.Proto.exprToValue (.record x.items.toList) = .ok val ∧ VRel val pv := by
  intro fs p acc pv hpe hm hsp hinv h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.record_value_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      split at h
      · rename_i hf1
        have hfv : f.val = 1 := by rw [hf1]; rfl
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨x, y⟩ | err
        · obtain ⟨hw2, hqx, hxy, hye, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 x y rfl
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
          have hi' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi
          have hi'' : i.val = depth.val + 1 := by scalar_tac
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
          rcases r2 with kv | err
          · cases m with
            | zero => omega
            | succ m' =>
            obtain ⟨k, ex, hme, hkey, val, hev, hvr⟩ := map_entry_ok hx x y hxy (by omega) m' i
              (by omega) (by omega) kv hr2
            simp only [Std.bind_ok] at h
            obtain ⟨⟨ok1, fs1⟩, hins, h⟩ := bind_eq_ok.mp h
            simp only [uncurry_apply_pair] at h
            split at h
            · rename_i hok
              subst hok
              obtain ⟨j, hj, hfs1, hprev, hnext⟩ := insert_field_ok hins
              obtain ⟨vals, ls, hvals, hperm, hsorted, hrel⟩ := hinv
              have hlen : ls.length = fs.val.length := hrel.length_eq
              have hinv' : ∃ vals ls, (acc.items ++ #[(k, ex)]).toList.mapM fieldVal = .ok vals ∧
                  ls.Perm vals ∧ ls.Pairwise (fun x y => x.1 < y.1) ∧ List.Forall₂ FRel ls fs1.val := by
                refine ⟨vals ++ [(k, val)], ls.insertIdx j (k, val), ?_, ?_, ?_, ?_⟩
                · simp [List.mapM_append, hvals, fieldVal, hev]
                · exact (perm_insertIdx' ls j _ (by omega)).trans (hperm.append_right _)
                · exact pairwise_insert hrel hsorted hkey hj hprev hnext
                · rw [hfs1]; exact forall2_insertIdx j hrel ⟨hkey, hvr⟩ (by omega)
              obtain ⟨xf, hfin, hv⟩ := record_value_loop_ok hx s e he (m' + 1) depth hd fs1 y
                ⟨acc.items ++ #[(k, ex)]⟩ pv hye hm (by omega) hinv' h
              have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
                rw [hw2]; rfl
              have hme' : Runs (forIn Lean.Loop.mk ((default : String), (default : Expr))
                  (@mapBody String Expr _ (FE m') x.val (y.val - x.val)) : BParsec (String × Expr))
                  (sBytes b) x.val (x.val + (y.val - x.val)) (k, ex) := by
                rw [show x.val + (y.val - x.val) = y.val by omega]; exact hme
              have hmap := @runs_map String Expr _ _ _ (FE m') _ _ _ _ _ hl hme'
              rw [show x.val + (y.val - x.val) = y.val by omega] at hmap
              have hpf := runs_record_item (m := m' + 1) (d := sBytes b) hfv hw hmap
              exact ⟨xf, @runs_helper_step _ _ (recordMsg (m' + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg
                hpf runs_apply_map_pure (by omega) hye hfin, hv⟩
            · simp at h
          · err_close h
        · err_close h
      · rename_i hf1
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          obtain ⟨xf, hfin, hv⟩ := record_value_loop_ok hx s e he m depth hd fs q3 acc pv hq3e hm
            (by omega) hinv h
          have hne : f.val ≠ 1 := fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          have hpf := runs_record_skip (pf := Cedarx.Proto.exprField m)
            (t := (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag)) hne hsk
          exact ⟨xf, @runs_helper_step _ _ (recordMsg m) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
            runs_ignore (by omega) hq3e hfin, hv⟩
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have := ok_inj h
    simp only [core.result.Result.Ok.injEq] at this
    subst this
    have hpe2 : p.val = e.val := by scalar_tac
    obtain ⟨vals, ls, hvals, hperm, hsorted, hrel⟩ := hinv
    refine ⟨acc, by rw [hpe2, Nat.sub_self]; exact @runs_helper_done _ _ (recordMsg m) _ _ _, _,
      exprToValue_record _ vals hvals, vr_record (items := vals.toArray) (by simpa using hperm) hsorted hrel⟩
termination_by _ p => (129 - depth.val, 1, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem record_value_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length) (m : Nat)
    (depth : Std.U32) (hd : depth.val < 128) (hm : e.val - s.val ≤ m) (pv : pack.PValue)
    (h : proto.record_value b s e depth = ok (.Ok pv)) :
    ∃ x : ExprKind.Record, Runs (@parseMessageHelper _ _ (recordMsg m) (e.val - s.val) default)
      (sBytes b) s.val e.val x ∧
      ∃ val, Cedarx.Proto.exprToValue (.record x.items.toList) = .ok val ∧ VRel val pv := by
  unfold proto.record_value at h
  exact record_value_loop_ok hx s e he m depth hd _ s default pv hse hm (le_refl _)
    ⟨[], [], rfl, List.Perm.refl _, List.Pairwise.nil, by simp [alloc.vec.Vec.new]⟩ h
termination_by (129 - depth.val, 2, 0)
decreasing_by
  all_goals simp_wf

theorem map_entry_loop_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (m : Nat) (depth : Std.U32) (hd : depth.val ≤ 128)
    (hm : e.val - s.val ≤ m + 1) :
    ∀ (s1 s2 : Std.Usize) (kseen : Bool) (v : pack.PValue) (vseen : Bool) (p : Std.Usize)
      (acc : String × Expr) (kv : Fld),
      p.val ≤ e.val → s.val ≤ p.val → s1.val ≤ s2.val → s2.val ≤ e.val →
      (kseen = false → acc.1 = "" ∧ s1 = s2) →
      (kseen = true → utf8 acc.1 = bs b s1.val s2.val) →
      (vseen = false → acc.2 = default) →
      (vseen = true → ∃ val, Cedarx.Proto.exprToValue acc.2 = .ok val ∧ VRel val v) →
      proto.map_entry_loop b s e depth s1 s2 kseen v vseen p = ok (.Ok kv) →
      ∃ (k : String) (x : Expr),
        Runs (forIn Lean.Loop.mk acc
          (@mapBody String Expr _ (FE m) s.val (e.val - s.val)) : BParsec (String × Expr))
          (sBytes b) p.val e.val (k, x) ∧
        kb kv.1 = utf8 k ∧ ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val kv.2 := by
  intro s1 s2 kseen v vseen p acc kv hpe hsp h12 h2e hkf hkt hvf hvt h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.map_entry_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    have hlt : p.val - s.val < e.val - s.val := by scalar_tac
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      split at h
      · -- the key
        rename_i hf1
        have hfv : f.val = 1 := by rw [hf1]; rfl
        cases kseen
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨i, p1⟩ | err
          · obtain ⟨hw2, hqi, hip1, hp1e, str, hst, hstb⟩ := string_ok b q e wt he hr1
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨k, x, hfin, hkey, hv⟩ := map_entry_loop_ok hx s e hse he m depth hd hm i p1 true v
              vseen p1 (str, acc.2) kv hp1e (by omega) hip1 hp1e (fun h => by cases h)
              (fun _ => utf8_of_toUTF8 hstb) hvf hvt h
            have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
              rw [hw2]; rfl
            exact ⟨k, x, @runs_map_key String Expr _ (FE m) _ _ _ _ _ _ _ _ _ _ _ hlt htg hfv (runs_guarded hw hst)
              hfin, hkey, hv⟩
          · err_close h
        · simp at h
      · rename_i hf1
        split at h
        · -- the value
          rename_i hf2
          have hfv : f.val = 2 := by rw [hf2]; rfl
          cases vseen
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
              rcases r2 with pv' | err
              · obtain ⟨ex, hex, val, hev, hvr⟩ := value_ok hx o q2 hoq2 (by omega) m depth
                  (by omega) pv' hr2
                simp only [Std.bind_ok] at h
                obtain ⟨k, x, hfin, hkey, hv⟩ := map_entry_loop_ok hx s e hse he m depth hd hm s1 s2
                  kseen pv' true q2 (acc.1, ex) kv hq2e (by omega) h12 h2e hkf hkt
                  (fun h => by cases h) (fun _ => ⟨val, hev, hvr⟩) h
                have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
                  rw [hw2]; rfl
                exact ⟨k, x, @runs_map_val String Expr _ (FE m) _ _ _ _ _ _ _ _ _ _ _ hlt htg hfv
                  (@runs_guarded _ (FE m) _ _ _ _ _ hw (@runs_message _ _ (EM (m + 1)) _ _ _ _ _ _ hl hex))
                  hfin, hkey, hv⟩
              · err_close h
            · err_close h
          · simp at h
        · simp at h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases vseen
    · simp at h
    · simp only [↓reduceIte] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      obtain ⟨key1, hk1, h⟩ := bind_eq_ok.mp h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      have hpe2 : p.val = e.val := by scalar_tac
      have ek := push_range_ok h12 (by omega) hk1
      rw [with_capacity_val, List.map_nil, List.nil_append] at ek
      obtain ⟨val, hev, hvr⟩ := hvt rfl
      refine ⟨acc.1, acc.2, ?_, ?_, val, hev, hvr⟩
      · rw [hpe2]; exact @runs_map_done String Expr _ (FE m) _ _ _ _ _ (by omega)
      · show key1.val.map toU8 = _
        rw [ek]
        cases kseen
        · obtain ⟨h1, h2⟩ := hkf rfl
          rw [h1, h2, bs_empty]; rfl
        · exact (hkt rfl).symm
termination_by _ _ _ _ _ p => (129 - depth.val, 5, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A map entry `proto::map_entry` decodes is the key and the expression cedar-spec's map
    parser reads on the same bytes, and its value packs `Cedarx.Proto.exprToValue` of it. -/
theorem map_entry_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length)
    (m : Nat) (depth : Std.U32) (hd : depth.val ≤ 128) (hm : e.val - s.val ≤ m + 1) (kv : Fld)
    (h : proto.map_entry b s e depth = ok (.Ok kv)) :
    ∃ (k : String) (x : Expr),
      Runs (forIn Lean.Loop.mk ((default : String), (default : Expr))
        (@mapBody String Expr _ (FE m) s.val (e.val - s.val)) : BParsec (String × Expr))
        (sBytes b) s.val e.val (k, x) ∧
      kb kv.1 = utf8 k ∧ ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val kv.2 := by
  unfold proto.map_entry at h
  exact map_entry_loop_ok hx s e hse he m depth hd hm s s false _ false s _ kv hse (le_refl _)
    (le_refl _) hse (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun _ => rfl) (fun h => by cases h) h
termination_by (129 - depth.val, 6, 0)
decreasing_by
  all_goals simp_wf

end

end

end CedarxProofs.ProtoValues
