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

import KernelProofs.ProtoEntity
import KernelProofs.PackExists
import CedarxProto.Thm.Request

/-!
# The request in the protobuf loader

`request_uid` and `load_request` (`kernel/src/proto.rs`) against `CedarProto`'s `Request` message
and `toRequest` (restated in `Cedarx.Proto`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim Value Expr ExtFun Attr EntityUID EntityData)
open Cedar.Spec.Proto (ExprKind)

namespace KernelProofs.ProtoRequest

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName KernelProofs.ProtoValue
open KernelProofs.ProtoExpr KernelProofs.ProtoRec KernelProofs.ProtoValues KernelProofs.Pack
open KernelProofs.ProtoEntity
open private parseMessageHelper from Protobuf.Message

section
variable (b : Slice Std.U8)

/-- `map_entry` on a context entry, against the map entry of `Field Expr`: the expression is the
    one `exprToValue` turns into the packed value. -/
theorem map_entry_expr_loop_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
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
      ∃ (k : String) (x : Expr) (val : Value),
        Runs (forIn Lean.Loop.mk acc
          (@mapBody String Expr _ (exprF (m + 1)) s.val (e.val - s.val)) :
            BParsec (String × Expr))
          (sBytes b) p.val e.val (k, x) ∧
        Cedarx.Proto.exprToValue x = .ok val ∧ kb kv.1 = utf8 k ∧ VRel val kv.2 := by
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
            obtain ⟨k, x, val, hfin, hev, hkey, hv⟩ := map_entry_expr_loop_ok hx s e hse he m depth hd hm i p1 true v
              vseen p1 (str, acc.2) kv hp1e (by omega) hip1 hp1e (fun h => by cases h)
              (fun _ => utf8_of_toUTF8 hstb) hvf hvt h
            have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
              rw [hw2]; rfl
            exact ⟨k, x, val, @runs_map_key String Expr _ (exprF (m + 1)) _ _ _ _ _ _ _ _ _ _ _ hlt htg hfv (runs_guarded hw hst)
              hfin, hev, hkey, hv⟩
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
              · obtain ⟨ex, hex, val, hev, hvr⟩ := value_ok b hx o q2 hoq2 (by omega) m depth
                  (by omega) pv' hr2
                simp only [Std.bind_ok] at h
                obtain ⟨k, x, val', hfin, hev', hkey, hv⟩ := map_entry_expr_loop_ok hx s e hse he m depth hd hm s1 s2
                  kseen pv' true q2 (acc.1, ex) kv hq2e (by omega) h12 h2e hkf hkt
                  (fun h => by cases h) (fun _ => ⟨val, hev, hvr⟩) h
                have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
                  rw [hw2]; rfl
                exact ⟨k, x, val', @runs_map_val String Expr _ (exprF (m + 1)) _ _ _ _ _ _ _ _ _ _ _ hlt htg hfv
                  (@runs_guarded _ (exprF (m + 1)) _ _ _ _ _ hw
                    (@runs_message _ _ (EM (m + 1)) _ _ _ _ _ _ hl hex))
                  hfin, hev', hkey, hv⟩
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
      refine ⟨acc.1, acc.2, val, ?_, hev, ?_, hvr⟩
      · rw [hpe2]; exact @runs_map_done String Expr _ (exprF (m + 1)) _ _ _ _ _ (by omega)
      · show key1.val.map toU8 = _
        rw [ek]
        cases kseen
        · obtain ⟨h1, h2⟩ := hkf rfl
          rw [h1, h2, bs_empty]; rfl
        · exact (hkt rfl).symm
termination_by _ _ _ _ _ p => (0, e.val - p.val)
decreasing_by all_goals simp_wf; all_goals omega

theorem map_entry_expr_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (m : Nat) (hm : e.val - s.val ≤ m + 1) (kv : Fld)
    (h : proto.map_entry b s e 0#u32 = ok (.Ok kv)) :
    ∃ (k : String) (x : Expr) (val : Value),
      Runs (forIn Lean.Loop.mk ((default : String), (default : Expr))
        (@mapBody String Expr _ (exprF (m + 1)) s.val (e.val - s.val)) :
          BParsec (String × Expr))
        (sBytes b) s.val e.val (k, x) ∧
      Cedarx.Proto.exprToValue x = .ok val ∧ kb kv.1 = utf8 k ∧ VRel val kv.2 := by
  unfold proto.map_entry at h
  exact map_entry_expr_loop_ok b hx s e hse he m 0#u32 (by simp) hm s s false _ false s _ kv hse
    (le_refl _) (le_refl _) hse (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun _ => rfl)
    (fun h => by cases h) h

/-! ### The three UIDs -/

open _root_.Proto in
/-- The type buffer `ty` and the id range `i..i1` of the input hold the UID `u`. -/
def UidRel (ty : alloc.vec.Vec Std.U8) (i i1 : Std.Usize) (u : EntityUID) : Prop :=
  ty.val.map toU8 = utf8 (Cedarx.Packed.encName u.ty) ∧ utf8 u.eid = bs b i.val i1.val ∧
  i.val ≤ i1.val ∧ i1.val ≤ b.length

open _root_.Proto in
/-- `request_uid` on a UID field of the `Request` message. -/
theorem request_uid_ok (p q e : Std.Usize) (wt : Std.U8) (seen : Bool)
    (ty ty' : alloc.vec.Vec Std.U8) (eo eq q2 : Std.Usize) (he : e.val ≤ b.length)
    (h : proto.request_uid b p q e wt seen ty = ok (.Ok (eo, eq, q2), ty')) :
    seen = false ∧ ∃ u : EntityUID, wt.val = 2 ∧ q.val < q2.val ∧ q2.val ≤ e.val ∧
      Runs (Message.parseWithLen : BParsec EntityUID) (sBytes b) q.val q2.val u ∧
      ty'.val.map toU8 = ty.val.map toU8 ++ utf8 (Cedarx.Packed.encName u.ty) ∧
      utf8 u.eid = bs b eo.val eq.val ∧ eo.val ≤ eq.val ∧ eq.val ≤ q2.val := by
  unfold proto.request_uid at h
  cases seen
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
    rcases r1 with ⟨o, q3⟩ | err
    · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q3 rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨⟨r2, ty1⟩, hr2, h⟩ := bind_eq_ok.mp h
      rcases r2 with ⟨eo', eq'⟩ | err
      · obtain ⟨u, hu, htm, hid, heo, heq⟩ := uid_parts_ok b o q3 hoq2 (by omega) ty ty1 eo' eq' hr2
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
        have := ok_inj h
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := this
        exact ⟨u, hw2, by omega, hq2e, runs_message hl hu, htm, hid, heo, by omega⟩
      · err_close h
    · err_close h
  · simp at h


/-! ### The context -/

/-- The conversion of a context entry in `Request.toRequest`. -/
def ctxF : String × Expr → Except String (String × Value) := fun (k, v) => do
  .ok (k, ← Cedarx.Proto.exprToValue v)

theorem toRequest_eq (r : Cedarx.Proto.Request) (vals : Array (String × Value))
    (h : r.context.mapM ctxF = .ok vals) :
    Cedarx.Proto.toRequest r = .ok (⟨r.principal, r.action, r.resource, Cedar.Data.mapOfArray vals⟩ :
      Cedar.Spec.Request) := by
  obtain ⟨p, a, rs, c⟩ := r
  unfold Cedarx.Proto.toRequest Cedarx.Proto.requestOf
  have h' : Array.mapM (fun x : String × Expr => match x with
      | (k, v) => do
        let y ← Cedarx.Proto.exprToValue v
        Except.ok (k, y)) c = .ok vals := h
  simp only [h']; rfl

/-- The kernel fields `ctx` hold the context entries `a`, converted by `exprToValue`. -/
def CtxOf (a : Array (String × Expr)) (ctx : alloc.vec.Vec Fld) : Prop :=
  ∃ vals : Array (String × Value), a.mapM ctxF = .ok vals ∧ FieldsOf vals ctx

theorem ctxOf_empty {ctx : alloc.vec.Vec Fld} (h : ctx.val = []) : CtxOf #[] ctx :=
  ⟨#[], by simp; rfl, fieldsOf_empty h⟩

theorem ctxOf_insert {a : Array (String × Expr)} {ctx ctx' : alloc.vec.Vec Fld} {kv : Fld}
    {k : String} {ex : Expr} {val : Value} (h : CtxOf a ctx)
    (hev : Cedarx.Proto.exprToValue ex = .ok val) (hk : kb kv.1 = utf8 k) (hv : VRel val kv.2)
    (hins : proto.insert_field ctx kv = ok (true, ctx')) : CtxOf (a ++ #[(k, ex)]) ctx' := by
  obtain ⟨vals, hvals, hf⟩ := h
  refine ⟨vals ++ #[(k, val)], ?_, fieldsOf_insert hf hk hv hins⟩
  rw [Array.mapM_append, hvals]
  simp [ctxF, hev]

/-- The packer calls `load_request` makes, on the request `x` it read. -/
def ReqPacked (x : Cedarx.Proto.Request) (rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) : Prop :=
  ∃ (pt pe at' ae rt re : alloc.vec.Vec Std.U8) (ctx : alloc.vec.Vec Fld)
    (b1 b2 b3 : alloc.vec.Vec Std.U8) (stk stk' : alloc.vec.Vec Std.U32),
  pt.val.map toU8 = utf8 (Cedarx.Packed.encName x.principal.ty) ∧
  pe.val.map toU8 = utf8 x.principal.eid ∧
  at'.val.map toU8 = utf8 (Cedarx.Packed.encName x.action.ty) ∧
  ae.val.map toU8 = utf8 x.action.eid ∧
  rt.val.map toU8 = utf8 (Cedarx.Packed.encName x.resource.ty) ∧
  re.val.map toU8 = utf8 x.resource.eid ∧
  CtxOf x.context ctx ∧
  pack.pack_uid (alloc.vec.Vec.new Std.U8) 1#u32 pt pe = Result.ok (.Ok vars.principal, b1) ∧
  pack.pack_uid b1 1#u32 at' ae = Result.ok (.Ok vars.action, b2) ∧
  pack.pack_uid b2 1#u32 rt re = Result.ok (.Ok vars.resource, b3) ∧
  pack.pack_record_in b3 1#u32 ctx 0#u32 stk = Result.ok (.Ok vars.context, rq, stk')

open _root_.Proto in
/-- The loop of `load_request`: the fields of the `Request` message from `p`, and what is packed
    from them. -/
theorem request_loop_ok (hx : ExtAgree) (e : Std.Usize) (he : e.val ≤ b.length) (m : Nat)
    (hm : b.length ≤ m + 1) :
    ∀ (ty1 ty2 ty3 : alloc.vec.Vec Std.U8) (i i1 i2 i3 i4 i5 : Std.Usize) (s1 s2 s3 : Bool)
      (ctx : alloc.vec.Vec Fld) (p : Std.Usize) (acc : Cedarx.Proto.Request)
      (rq : alloc.vec.Vec Std.U8) (vars : exec.Vars),
      p.val ≤ e.val →
      (s1 = false → acc.principal = default ∧ ty1.val = []) →
      (s1 = true → UidRel b ty1 i i1 acc.principal) →
      (s2 = false → acc.action = default ∧ ty2.val = []) →
      (s2 = true → UidRel b ty2 i2 i3 acc.action) →
      (s3 = false → acc.resource = default ∧ ty3.val = []) →
      (s3 = true → UidRel b ty3 i4 i5 acc.resource) →
      CtxOf acc.context ctx →
      proto.load_request_loop b e ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx p =
        ok (.Ok (rq, vars)) →
      ∃ x : Cedarx.Proto.Request,
        Runs (@parseMessageHelper _ _ (Cedarx.Proto.requestMsg (m + 1)) (e.val - p.val) acc)
          (sBytes b) p.val e.val x ∧ ReqPacked x rq vars := by
  intro ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx p acc rq vars hpe hA1 hB1 hA2 hB2 hA3 hB3 hC h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.load_request_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      have hw : ∀ (hw2 : wt.val = 2),
          (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
        intro hw2; rw [hw2]; rfl
      split at h
      · -- the principal
        rename_i hf1
        have hfv : f.val = 1 := by rw [hf1]; rfl
        obtain ⟨⟨r1, ty11⟩, hr1, h1⟩ := bind_eq_ok.mp h
        clear h
        rcases r1 with ⟨eo, eq, q2⟩ | err
        · obtain ⟨hs, u, hw2, hqq2, hq2e, hl, htm, hid, heo, heq⟩ :=
            request_uid_ok b p q e wt s1 ty1 ty11 eo eq q2 he hr1
          simp only [Std.bind_ok, uncurry_apply_pair] at h1
          obtain ⟨hd, hty⟩ := hA1 hs
          obtain ⟨x, hfin, R⟩ := request_loop_ok hx e he m hm ty11 ty2 ty3 eo eq i2 i3 i4 i5 true s2 s3 ctx
            q2 { acc with principal := Field.merge acc.principal u } rq vars hq2e
            (fun h => by cases h) (fun _ => by show UidRel b ty11 eo eq (Field.merge acc.principal u); rw [hd, uid_merge_default]; exact ⟨by rw [htm]; simp [hty], hid, heo, by omega⟩) hA2 hB2 hA3 hB3 hC
            h1
          have hpf := runs_request_principal (n := m + 1) (d := sBytes b) hfv (hw hw2) hl
          exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.requestMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
            (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
        · err_close h1
      · rename_i hf1
        split at h
        · -- the action
          rename_i hf2
          have hfv : f.val = 2 := by rw [hf2]; rfl
          obtain ⟨⟨r1, ty21⟩, hr1, h1⟩ := bind_eq_ok.mp h
          clear h
          rcases r1 with ⟨eo, eq, q2⟩ | err
          · obtain ⟨hs, u, hw2, hqq2, hq2e, hl, htm, hid, heo, heq⟩ :=
              request_uid_ok b p q e wt s2 ty2 ty21 eo eq q2 he hr1
            simp only [Std.bind_ok, uncurry_apply_pair] at h1
            obtain ⟨hd, hty⟩ := hA2 hs
            obtain ⟨x, hfin, R⟩ := request_loop_ok hx e he m hm ty1 ty21 ty3 i i1 eo eq i4 i5 s1 true s3 ctx
              q2 { acc with action := Field.merge acc.action u } rq vars hq2e
              hA1 hB1 (fun h => by cases h) (fun _ => by show UidRel b ty21 eo eq (Field.merge acc.action u); rw [hd, uid_merge_default]; exact ⟨by rw [htm]; simp [hty], hid, heo, by omega⟩) hA3 hB3 hC
              h1
            have hpf := runs_request_action (n := m + 1) (d := sBytes b) hfv (hw hw2) hl
            exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.requestMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
              (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
          · err_close h1
        · rename_i hf2
          split at h
          · -- the resource
            rename_i hf3
            have hfv : f.val = 3 := by rw [hf3]; rfl
            obtain ⟨⟨r1, ty31⟩, hr1, h1⟩ := bind_eq_ok.mp h
            clear h
            rcases r1 with ⟨eo, eq, q2⟩ | err
            · obtain ⟨hs, u, hw2, hqq2, hq2e, hl, htm, hid, heo, heq⟩ :=
                request_uid_ok b p q e wt s3 ty3 ty31 eo eq q2 he hr1
              simp only [Std.bind_ok, uncurry_apply_pair] at h1
              obtain ⟨hd, hty⟩ := hA3 hs
              obtain ⟨x, hfin, R⟩ := request_loop_ok hx e he m hm ty1 ty2 ty31 i i1 i2 i3 eo eq s1 s2 true ctx
                q2 { acc with resource := Field.merge acc.resource u } rq vars hq2e
                hA1 hB1 hA2 hB2 (fun h => by cases h) (fun _ => by show UidRel b ty31 eo eq (Field.merge acc.resource u); rw [hd, uid_merge_default]; exact ⟨by rw [htm]; simp [hty], hid, heo, by omega⟩) hC
                h1
              have hpf := runs_request_resource (n := m + 1) (d := sBytes b) hfv (hw hw2) hl
              exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.requestMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
            · err_close h1
          · rename_i hf3
            split at h
            · -- a context entry
              rename_i hf4
              have hfv : f.val = 4 := by rw [hf4]; rfl
              obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
              rcases r1 with ⟨o, q2⟩ | err
              · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
                simp only [Std.bind_ok, uncurry_apply_pair] at h
                obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                rcases r2 with kv | err
                · obtain ⟨k, ex, val, hme, hev, hkey, hvr⟩ := map_entry_expr_ok b hx o q2 hoq2 (by omega) m
                    (by omega) kv hr2
                  simp only [Std.bind_ok] at h
                  obtain ⟨⟨ok1, fs1⟩, hins, h⟩ := bind_eq_ok.mp h
                  simp only [uncurry_apply_pair] at h
                  split at h
                  · rename_i hok
                    subst hok
                    obtain ⟨x, hfin, R⟩ := request_loop_ok hx e he m hm ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 fs1 q2
                      { acc with context := Array.append (α := String × Expr) acc.context #[(k, ex)] } rq vars hq2e hA1 hB1 hA2 hB2 hA3 hB3
                      (ctxOf_insert hC hev hkey hvr hins) h
                    have hme' : Runs (forIn Lean.Loop.mk ((default : String), (default : Expr))
                        (@mapBody String Expr _ (exprF (m + 1)) o.val (q2.val - o.val)) :
                          BParsec (String × Expr))
                        (sBytes b) o.val (o.val + (q2.val - o.val)) (k, ex) := by
                      rw [show o.val + (q2.val - o.val) = q2.val by omega]; exact hme
                    have hmap := @runs_map String Expr _ _ _ (exprF (m + 1)) _ _ _ _ _ hl hme'
                    rw [show o.val + (q2.val - o.val) = q2.val by omega] at hmap
                    have hpf := runs_request_context (n := m + 1) (d := sBytes b) hfv (hw hw2) hmap
                    exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.requestMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                      (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
                  · simp at h
                · err_close h
              · err_close h
            · -- another field
              rename_i hf4
              obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
              rcases r1 with q3 | err
              · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
                simp only [Std.bind_ok] at h
                obtain ⟨x, hfin, R⟩ := request_loop_ok hx e he m hm ty1 ty2 ty3 i i1 i2 i3 i4 i5 s1 s2 s3 ctx q3
                  acc rq vars hq3e hA1 hB1 hA2 hB2 hA3 hB3 hC h
                have ne : ∀ c : Std.U32, ¬ f = c → f.val ≠ c.val := fun c hc e =>
                  hc (UScalar.eq_of_val_eq e)
                have hpf := runs_request_skip (n := m + 1) (d := sBytes b)
                  (t := (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag))
                  (ne _ hf1) (ne _ hf2) (ne _ hf3) (ne _ hf4) hsk
                exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.requestMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                  (by omega) htg hpf runs_ignore (by omega) hq3e hfin, R⟩
              · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have hpe2 : p.val = e.val := by scalar_tac
    cases s1
    · simp at h
    cases s2
    · simp at h
    cases s3
    · simp at h
    simp only [↓reduceIte] at h
    obtain ⟨id1, hid1, h⟩ := bind_eq_ok.mp h
    obtain ⟨id2, hid2, h⟩ := bind_eq_ok.mp h
    obtain ⟨id3, hid3, h⟩ := bind_eq_ok.mp h
    obtain ⟨ht1, hi1, hii1, hi1b⟩ := hB1 rfl
    obtain ⟨ht2, hi2, hii2, hi2b⟩ := hB2 rfl
    obtain ⟨ht3, hi3, hii3, hi3b⟩ := hB3 rfl
    have e1 := push_range_ok (b := b) hii1 hi1b hid1
    have e2 := push_range_ok (b := b) hii2 hi2b hid2
    have e3 := push_range_ok (b := b) hii3 hi3b hid3
    simp only [alloc.vec.Vec.new] at e1 e2 e3
    obtain ⟨⟨r, seg⟩, hr, h⟩ := bind_eq_ok.mp h
    rcases r with a | err
    · obtain ⟨⟨r1, seg1⟩, hr1, h⟩ := bind_eq_ok.mp h
      rcases r1 with a1 | err
      · obtain ⟨⟨r2, seg2⟩, hr2, h⟩ := bind_eq_ok.mp h
        rcases r2 with a2 | err
        · obtain ⟨⟨r3, seg3, st3⟩, hr3, h⟩ := bind_eq_ok.mp h
          rcases r3 with a3 | err
          · have := ok_inj h
            simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            refine ⟨acc, by rw [hpe2, Nat.sub_self]; exact @runs_helper_done _ _ (Cedarx.Proto.requestMsg (m + 1)) _ _ _, ty1, id1, ty2, id2, ty3, id3,
              ctx, seg, seg1, seg2, alloc.vec.Vec.new Std.U32, st3, ht1, ?_, ht2, ?_, ht3, ?_, hC,
              hr, hr1, hr2, hr3⟩
            · rw [e1]; exact hi1.symm
            · rw [e2]; exact hi2.symm
            · rw [e3]; exact hi3.symm
          · simp at h
        · simp at h
      · simp at h
    · simp at h
termination_by _ _ _ _ _ _ _ _ _ _ _ _ _ p => e.val - p.val
decreasing_by all_goals omega

open _root_.Proto in
/-- `load_request` on the protobuf `Request` message `b`: `Cedarx.Proto.request` decodes `b` to a
    request, and the request segment is packed from the three UIDs and the context fields of the
    message it reads, in this order, as `PackedRequest::repack` packs a request
    (`MainCrateRequest`). The extension strings are parsed by `cedar-common-kernel`'s parsers,
    which agree with Cedar's (`ext_agree`). The context of the request is canonical. -/
theorem load_request_ok_canon (hx : ExtAgree) {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (h : proto.load_request b = ok (.Ok (rq, vars))) :
    ∃ req : Cedar.Spec.Request, Cedarx.Proto.request (sBytes b) = .ok req ∧
      EndToEnd.MainCrateRequest req rq vars ∧ Cedarx.Packed.Canonical (.record req.context) := by
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.load_request at h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨x, hrun, pt, pe, at', ae, rt, re, ctx, b1, b2, b3, stk, stk', h1, h2, h3, h4, h5, h6,
    hctx, hp1, hp2, hp3, hp4⟩ := request_loop_ok b hx (Slice.len b) (by simp) b.length (by omega)
      (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) 0#usize 0#usize
      0#usize 0#usize 0#usize 0#usize false false false (alloc.vec.Vec.new Fld) 0#usize default rq vars
      (by simp) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)
      (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (ctxOf_empty rfl) h
  obtain ⟨vals, hvals, la, hpa, hsa, hra⟩ := hctx
  have va := vr_record (items := vals) hpa hsa hra
  have hreq := toRequest_eq x vals hvals
  have hrun' : Runs (@parseMessageHelper _ _ (Cedarx.Proto.requestMsg (b.length + 1))
      (sBytes b).size default) (sBytes b) 0 (sBytes b).size x := by
    rw [hsz]; simpa using hrun
  have hreq' : Cedarx.Proto.request (sBytes b) = .ok ⟨x.principal, x.action, x.resource,
      Cedar.Data.mapOfArray vals⟩ := by
    unfold Cedarx.Proto.request Cedarx.Proto.requestWith
    rw [hsz]
    rw [@interpret_of_runs _ _ (Cedarx.Proto.requestMsg (b.length + 1)) _ _ hrun']
    exact hreq
  refine ⟨_, hreq', ⟨pt, pe, at', ae, rt, re, ctx, b1, b2, b3, stk, stk',
    ⟨h1, h2, h3, h4, h5, h6, va.1, Cedarx.Packed.erase_canonical va.2.1⟩, hp1, hp2, hp3, hp4⟩, va.2.2⟩

/-- Soundness of `load_request`: if it returns `Ok`, `Cedarx.Proto.request` decodes the same bytes
    to a request that the packed request holds (`MainCrateRequest`). -/
theorem load_request_correct {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (h : proto.load_request b = ok (.Ok (rq, vars))) :
    ∃ req : Cedar.Spec.Request, Cedarx.Proto.request (sBytes b) = .ok req ∧
      EndToEnd.MainCrateRequest req rq vars := by
  obtain ⟨req, h1, h2, -⟩ := load_request_ok_canon b ext_agree h
  exact ⟨req, h1, h2⟩

/-- The request that `Cedarx.Proto.request` decodes from the bytes `b` that `load_request` loaded
    has a canonical context (sorted, duplicate-free maps, as `Map.make` builds them). -/
theorem load_request_canonical {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {req : Cedar.Spec.Request}
    (h : proto.load_request b = ok (.Ok (rq, vars)))
    (hr : Cedarx.Proto.request (sBytes b) = .ok req) :
    Cedarx.Packed.Canonical (.record req.context) := by
  obtain ⟨req', h1, -, h3⟩ := load_request_ok_canon b ext_agree h
  rw [h1] at hr
  cases hr
  exact h3

/-- A request that the packed request holds exists: the request `Cedarx.Proto.request` decodes
    from the bytes `b` that `load_request` loaded, with a canonical context. -/
theorem load_request_exists {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (h : proto.load_request b = ok (.Ok (rq, vars))) :
    ∃ req : Cedar.Spec.Request, Cedarx.Proto.request (sBytes b) = .ok req ∧
      Cedarx.Packed.Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars := by
  obtain ⟨req, h1, h2, h3⟩ := load_request_ok_canon b ext_agree h
  exact ⟨req, h1, h3, h2⟩

end

end KernelProofs.ProtoRequest
