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

import CedarxProofs.ProtoValues
import CedarxProofs.IndexBuild
import CedarxProto.Thm.Entity

/-!
# Entities in the protobuf loader

`entity`, `entities` and `load_entities` (`kernel/src/proto.rs`) against `CedarProto`'s `Entity`
and `Entities` messages and `toEntities` (restated in `Cedarx.Proto`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim Value Expr ExtFun Attr EntityUID EntityData)
open Cedar.Spec.Proto (ExprKind)

namespace CedarxProofs.ProtoEntity

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName CedarxProofs.ProtoValue
open CedarxProofs.ProtoExpr CedarxProofs.ProtoRec CedarxProofs.ProtoValues CedarxProofs.Pack
open private parseMessageHelper from Protobuf.Message

section
variable (b : Slice Std.U8)

/-- `map_entry` on an attribute or a tag of an entity, against the map entry of `Field Value`. -/
theorem map_entry_val_loop_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (m : Nat) (depth : Std.U32) (hd : depth.val ≤ 128)
    (hm : e.val - s.val ≤ m + 1) :
    ∀ (s1 s2 : Std.Usize) (kseen : Bool) (v : pack.PValue) (vseen : Bool) (p : Std.Usize)
      (acc : String × Value) (kv : Fld),
      p.val ≤ e.val → s.val ≤ p.val → s1.val ≤ s2.val → s2.val ≤ e.val →
      (kseen = false → acc.1 = "" ∧ s1 = s2) →
      (kseen = true → utf8 acc.1 = bs b s1.val s2.val) →
      (vseen = false → acc.2 = default) →
      (vseen = true → VRel acc.2 v) →
      proto.map_entry_loop b s e depth s1 s2 kseen v vseen p = ok (.Ok kv) →
      ∃ (k : String) (x : Value),
        Runs (forIn Lean.Loop.mk acc
          (@mapBody String Value _ (Cedarx.Proto.valueField (m + 1)) s.val (e.val - s.val)) :
            BParsec (String × Value))
          (sBytes b) p.val e.val (k, x) ∧
        kb kv.1 = utf8 k ∧ VRel x kv.2 := by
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
            obtain ⟨k, x, hfin, hkey, hv⟩ := map_entry_val_loop_ok hx s e hse he m depth hd hm i p1 true v
              vseen p1 (str, acc.2) kv hp1e (by omega) hip1 hp1e (fun h => by cases h)
              (fun _ => utf8_of_toUTF8 hstb) hvf hvt h
            have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
              rw [hw2]; rfl
            exact ⟨k, x, @runs_map_key String Value _ (Cedarx.Proto.valueField (m + 1)) _ _ _ _ _ _ _ _ _ _ _ hlt htg hfv (runs_guarded hw hst)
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
              · obtain ⟨ex, hex, val, hev, hvr⟩ := value_ok b hx o q2 hoq2 (by omega) m depth
                  (by omega) pv' hr2
                simp only [Std.bind_ok] at h
                obtain ⟨k, x, hfin, hkey, hv⟩ := map_entry_val_loop_ok hx s e hse he m depth hd hm s1 s2
                  kseen pv' true q2 (acc.1, val) kv hq2e (by omega) h12 h2e hkf hkt
                  (fun h => by cases h) (fun _ => hvr) h
                have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
                  rw [hw2]; rfl
                exact ⟨k, x, @runs_map_val String Value _ (Cedarx.Proto.valueField (m + 1)) _ _ _ _ _ _ _ _ _ _ _ hlt htg hfv
                  (@runs_guarded _ (Cedarx.Proto.valueField (m + 1)) _ _ _ _ _ hw
                    ((@runs_message _ _ (EM (m + 1)) _ _ _ _ _ _ hl hex).bind (by rw [hev]; exact Runs.ofExcept)))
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
      refine ⟨acc.1, acc.2, ?_, ?_, hvt rfl⟩
      · rw [hpe2]; exact @runs_map_done String Value _ (Cedarx.Proto.valueField (m + 1)) _ _ _ _ _ (by omega)
      · show key1.val.map toU8 = _
        rw [ek]
        cases kseen
        · obtain ⟨h1, h2⟩ := hkf rfl
          rw [h1, h2, bs_empty]; rfl
        · exact (hkt rfl).symm
termination_by _ _ _ _ _ p => (0, e.val - p.val)
decreasing_by all_goals simp_wf; all_goals omega

theorem map_entry_val_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (m : Nat) (hm : e.val - s.val ≤ m + 1) (kv : Fld)
    (h : proto.map_entry b s e 0#u32 = ok (.Ok kv)) :
    ∃ (k : String) (x : Value),
      Runs (forIn Lean.Loop.mk ((default : String), (default : Value))
        (@mapBody String Value _ (Cedarx.Proto.valueField (m + 1)) s.val (e.val - s.val)) :
          BParsec (String × Value))
        (sBytes b) s.val e.val (k, x) ∧
      kb kv.1 = utf8 k ∧ VRel x kv.2 := by
  unfold proto.map_entry at h
  exact map_entry_val_loop_ok b hx s e hse he m 0#u32 (by simp) hm s s false _ false s _ kv hse
    (le_refl _) (le_refl _) hse (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun _ => rfl)
    (fun h => by cases h) h

/-! ### Lists of keys -/

open CedarxProofs.Index (ukb)

/-- The keys of the UIDs `L`, one after the other (`uid_key`). -/
def kcat : List EntityUID → List UInt8
  | [] => []
  | u :: L => ukb u ++ kcat L

/-- The end offsets of the keys of `L` in `kcat L`, from `a`, after `a` itself. -/
def ends (a : Nat) : List EntityUID → List Nat
  | [] => [a]
  | u :: L => a :: ends (a + (ukb u).length) L

theorem kcat_append : ∀ (L1 L2 : List EntityUID), kcat (L1 ++ L2) = kcat L1 ++ kcat L2
  | [], _ => rfl
  | u :: L1, L2 => by simp [kcat, kcat_append L1 L2]

theorem ends_length : ∀ (a : Nat) (L : List EntityUID), (ends a L).length = L.length + 1
  | _, [] => rfl
  | a, _ :: L => by simp [ends, ends_length _ L]

theorem ends_snoc : ∀ (a : Nat) (L : List EntityUID) (u : EntityUID),
    ends a (L ++ [u]) = ends a L ++ [a + (kcat L).length + (ukb u).length]
  | a, [], u => by simp [ends, kcat]
  | a, v :: L, u => by
    simp only [List.cons_append, ends, ends_snoc _ L u, kcat, List.length_append]
    congr 3; omega

theorem ends_append : ∀ (a : Nat) (L1 L2 : List EntityUID),
    ends a (L1 ++ L2) = ends a L1 ++ (ends (a + (kcat L1).length) L2).tail
  | a, [], L2 => by cases L2 <;> simp [ends, kcat]
  | a, v :: L1, L2 => by
    simp only [List.cons_append, ends, ends_append _ L1 L2, kcat, List.length_append]
    congr 4; omega

theorem ends_getElem : ∀ (a : Nat) (L : List EntityUID) (k : Nat) (hk : k ≤ L.length),
    (ends a L)[k]'(by rw [ends_length]; omega) = a + (kcat (L.take k)).length
  | a, [], 0, _ => by simp [ends, kcat]
  | a, u :: L, 0, _ => by simp [ends, kcat]
  | a, u :: L, k + 1, hk => by
    simp only [ends, List.getElem_cons_succ, List.take_succ_cons, kcat, List.length_append]
    rw [ends_getElem _ L k (by simp at hk; omega)]; omega

theorem kcat_take_succ (L : List EntityUID) (k : Nat) (hk : k < L.length) :
    kcat (L.take (k + 1)) = kcat (L.take k) ++ ukb L[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, kcat_append]; simp [kcat]

theorem kcat_split (L : List EntityUID) (k : Nat) (hk : k < L.length) :
    kcat L = kcat (L.take k) ++ ukb L[k] ++ kcat (L.drop (k + 1)) := by
  rw [← kcat_take_succ L k hk, ← kcat_append, List.take_append_drop]

/-- Key `k` of a key buffer that starts with `kcat L`, with offsets that start with
    `ends 0 L`. -/
theorem ib_of_kcat {buf : alloc.vec.Vec Std.U8} {off : alloc.vec.Vec Std.U32} {L : List EntityUID}
    {S : List UInt8} {R : List Nat} (hb : buf.val.map toU8 = kcat L ++ S)
    (ho : off.val.map (·.val) = ends 0 L ++ R) (k : Nat) (hk : k < L.length) :
    IndexBuild.ib buf off k = ukb L[k] := by
  have hlen : off.val.length = L.length + 1 + R.length := by
    have := congrArg List.length ho; simp [ends_length] at this; omega
  have hg : ∀ j (hj : j ≤ L.length), IndexBuild.gv off j = (kcat (L.take j)).length := by
    intro j hj
    have hj' : j < off.val.length := by omega
    have := congrArg (·[j]?) ho
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some] at this
    rw [List.getElem?_append_left (by rw [ends_length]; omega), List.getElem?_eq_getElem
      (by rw [ends_length]; omega), ends_getElem 0 L j hj] at this
    simp only [Option.some.injEq] at this
    simp only [IndexBuild.gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
      Option.getD_some]
    omega
  simp only [IndexBuild.ib, hg k (by omega), hg (k + 1) (by omega), kcat_take_succ L k hk,
    List.length_append, Nat.add_sub_cancel_left, vbytes]
  rw [List.map_take, List.map_drop, hb, kcat_split L k hk, List.append_assoc, List.append_assoc,
    List.drop_left, List.take_left' rfl]

/-! ### The entity loop -/

/-- The key buffer `buf` and its offsets `off` hold the keys of `L` (`uid_key`, then the push of
    the end offset). -/
def KOf (buf : alloc.vec.Vec Std.U8) (off : alloc.vec.Vec Std.U32) (L : List EntityUID) : Prop :=
  buf.val.map toU8 = kcat L ∧ off.val.map (·.val) = ends 0 L

/-- The kernel fields `fs` are related, strictly sorted by key, to a permutation of `a`. -/
def FieldsOf (a : Array (String × Value)) (fs : alloc.vec.Vec Fld) : Prop :=
  ∃ ls : List (Attr × Value), ls.Perm a.toList ∧ ls.Pairwise (fun x y => x.1 < y.1) ∧
    List.Forall₂ FRel ls fs.val

theorem fieldsOf_insert {a : Array (String × Value)} {fs fs' : alloc.vec.Vec Fld} {kv : Fld}
    {k : String} {v : Value} (h : FieldsOf a fs) (hk : kb kv.1 = utf8 k) (hv : VRel v kv.2)
    (hins : proto.insert_field fs kv = ok (true, fs')) : FieldsOf (a ++ #[(k, v)]) fs' := by
  obtain ⟨j, hj, hfs1, hprev, hnext⟩ := insert_field_ok hins
  obtain ⟨ls, hperm, hsorted, hrel⟩ := h
  have hlen : ls.length = fs.val.length := hrel.length_eq
  refine ⟨ls.insertIdx j (k, v), ?_, pairwise_insert hrel hsorted hk hj hprev hnext, ?_⟩
  · simpa using (perm_insertIdx' ls j _ (by omega)).trans (hperm.append_right _)
  · rw [hfs1]; exact forall2_insertIdx j hrel ⟨hk, hv⟩ (by omega)

theorem cast_u32_val {i : Std.Usize} (h : i.val ≤ 4294967295) :
    (UScalar.cast .U32 i : Std.U32).val = i.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega

theorem kof_snoc {buf buf' : alloc.vec.Vec Std.U8} {off off' : alloc.vec.Vec Std.U32}
    {L : List EntityUID} {u : EntityUID} {x : Std.U32} (h : KOf buf off L)
    (hb : buf'.val.map toU8 = buf.val.map toU8 ++ ukb u) (hx : x.val = buf'.val.length)
    (ho : off'.val = off.val ++ [x]) : KOf buf' off' (L ++ [u]) := by
  refine ⟨by rw [hb, h.1, kcat_append]; simp [kcat], ?_⟩
  rw [ho, List.map_append, h.2, ends_snoc]
  have := congrArg List.length hb
  simp only [List.length_map, List.length_append] at this
  have h1 := congrArg List.length h.1
  simp only [List.length_map] at h1
  simp only [List.map_cons, List.map_nil, hx]
  congr 2; omega

/-- The entity data `toEntities` builds of a decoded entity. -/
def edata (x : Cedarx.Proto.Entity) : EntityData :=
  { attrs := Cedar.Data.mapOfArray x.attrs, ancestors := Cedar.Data.setOfArray x.ancestors,
    tags := Cedar.Data.mapOfArray x.tags }

open _root_.Proto in
/-- The loop of `entity`: the fields of the `Entity` message from `p`. -/
theorem entity_loop_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (m : Nat) (hm : b.length ≤ m + 1) (us ps : List EntityUID) :
    ∀ (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld) (uid : Bool) (p : Std.Usize)
      (acc : Cedarx.Proto.Entity) (bd' : proto.Builder) (attrs' tags' : alloc.vec.Vec Fld),
      p.val ≤ e.val → s.val ≤ p.val →
      (uid = false → acc.uid = default ∧ KOf bd.ekeys bd.eoff us) →
      (uid = true → KOf bd.ekeys bd.eoff (us ++ [acc.uid])) →
      KOf bd.pkeys bd.poff (ps ++ acc.ancestors.toList) →
      FieldsOf acc.attrs attrs → FieldsOf acc.tags tags →
      proto.entity_loop b s e bd attrs tags uid p = ok (.Ok (), bd', attrs', tags') →
      ∃ x : Cedarx.Proto.Entity,
        Runs (@parseMessageHelper _ _ (Cedarx.Proto.entityMsg (m + 1)) (e.val - p.val) acc)
          (sBytes b) p.val e.val x ∧
        KOf bd'.ekeys bd'.eoff (us ++ [x.uid]) ∧ KOf bd'.pkeys bd'.poff (ps ++ x.ancestors.toList) ∧
        FieldsOf x.attrs attrs' ∧ FieldsOf x.tags tags' ∧
        (∃ c : Std.U32, bd'.pcount.val = bd.pcount.val ++ [c] ∧
          c.val = (ps ++ x.ancestors.toList).length) ∧
        ∃ a1 b1 st1 a2, pack.pack_record_in bd.seg 0#u32 attrs' 0#u32 bd.st = ok (.Ok a1, b1, st1) ∧
          pack.pack_record_in b1 0#u32 tags' 0#u32 st1 = ok (.Ok a2, bd'.seg, bd'.st) ∧
          bd'.attrs.val = bd.attrs.val ++ [a1] ∧ bd'.tags.val = bd.tags.val ++ [a2] := by
  intro bd attrs tags uid p acc bd' attrs' tags' hpe hsp hu0 hu1 hpk ha ht h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.entity_loop at h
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
      · -- the UID
        rename_i hf1
        have hfv : f.val = 1 := by rw [hf1]; rfl
        cases uid
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hud, hk0⟩ := hu0 rfl
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨⟨r2, v, v1⟩, hr2, h⟩ := bind_eq_ok.mp h
            rcases r2 with _ | err
            · obtain ⟨u, hu, hkey⟩ := uid_key_ok b o q2 hoq2 (by omega) _ _ _ _ hr2
              simp only [uncurry_apply_pair] at h
              simp only [Std.bind_ok] at h
              split at h
              · simp at h
              rename_i hlen
              have hlen' : v.length ≤ 4294967295 := by
                simp only [GT.gt, not_lt] at hlen; scalar_tac
              obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
              obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
              have hi2' : i2.val = v.val.length := by
                rw [IndexBuild.lift_eq hi2, cast_u32_val (by simpa using hlen')]; simp
              have hk1 : KOf v v2 (us ++ [u]) := kof_snoc hk0 hkey hi2' (push_ok hv2)
              let acc' : Cedarx.Proto.Entity := { acc with uid := Field.merge acc.uid u }
              have hacc' : acc'.uid = u := by
                show Field.merge acc.uid u = u; rw [hud]; exact uid_merge_default u
              obtain ⟨x, hfin, R⟩ := entity_loop_ok hx s e hse he m hm us ps { bd with ekeys := v, eoff := v2, tmp := v1 } attrs tags true q2
                acc' bd' attrs' tags' hq2e (by omega) (fun h => by cases h)
                (fun _ => by rw [hacc']; exact hk1) hpk ha ht h
              have hpf := runs_entity_uid (n := m + 1) (d := sBytes b) hfv (hw hw2)
                (runs_message hl hu)
              exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
            · err_close h
          · err_close h
        · simp at h
      · rename_i hf1
        split at h
        · -- an attribute
          rename_i hf2
          have hfv : f.val = 2 := by rw [hf2]; rfl
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
            rcases r2 with kv | err
            · obtain ⟨k, val, hme, hkey, hvr⟩ := map_entry_val_ok b hx o q2 hoq2 (by omega) m
                (by omega) kv hr2
              simp only [Std.bind_ok] at h
              obtain ⟨⟨ok1, fs1⟩, hins, h⟩ := bind_eq_ok.mp h
              simp only [uncurry_apply_pair] at h
              split at h
              · rename_i hok
                subst hok
                obtain ⟨x, hfin, R⟩ := entity_loop_ok hx s e hse he m hm us ps bd fs1 tags uid q2
                  { acc with attrs := acc.attrs ++ #[(k, val)] } bd' attrs' tags' hq2e (by omega)
                  hu0 hu1 hpk (fieldsOf_insert ha hkey hvr hins) ht h
                have hme' : Runs (forIn Lean.Loop.mk ((default : String), (default : Value))
                    (@mapBody String Value _ (Cedarx.Proto.valueField (m + 1)) o.val (q2.val - o.val)) :
                      BParsec (String × Value))
                    (sBytes b) o.val (o.val + (q2.val - o.val)) (k, val) := by
                  rw [show o.val + (q2.val - o.val) = q2.val by omega]; exact hme
                have hmap := @runs_map String Value _ _ _ (Cedarx.Proto.valueField (m + 1)) _ _ _ _ _ hl hme'
                rw [show o.val + (q2.val - o.val) = q2.val by omega] at hmap
                have hpf := runs_entity_attr (n := m + 1) (d := sBytes b) hfv (hw hw2) hmap
                exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                  (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
              · simp at h
            · err_close h
          · err_close h
        · rename_i hf2
          split at h
          · -- a tag
            rename_i hf4
            have hfv : f.val = 4 := by rw [hf4]; rfl
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
              rcases r2 with kv | err
              · obtain ⟨k, val, hme, hkey, hvr⟩ := map_entry_val_ok b hx o q2 hoq2 (by omega) m
                  (by omega) kv hr2
                simp only [Std.bind_ok] at h
                obtain ⟨⟨ok1, fs1⟩, hins, h⟩ := bind_eq_ok.mp h
                simp only [uncurry_apply_pair] at h
                split at h
                · rename_i hok
                  subst hok
                  obtain ⟨x, hfin, R⟩ := entity_loop_ok hx s e hse he m hm us ps bd attrs fs1 uid q2
                    { acc with tags := acc.tags ++ #[(k, val)] } bd' attrs' tags' hq2e (by omega)
                    hu0 hu1 hpk ha (fieldsOf_insert ht hkey hvr hins) h
                  have hme' : Runs (forIn Lean.Loop.mk ((default : String), (default : Value))
                      (@mapBody String Value _ (Cedarx.Proto.valueField (m + 1)) o.val (q2.val - o.val)) :
                        BParsec (String × Value))
                      (sBytes b) o.val (o.val + (q2.val - o.val)) (k, val) := by
                    rw [show o.val + (q2.val - o.val) = q2.val by omega]; exact hme
                  have hmap := @runs_map String Value _ _ _ (Cedarx.Proto.valueField (m + 1)) _ _ _ _ _ hl hme'
                  rw [show o.val + (q2.val - o.val) = q2.val by omega] at hmap
                  have hpf := runs_entity_tag (n := m + 1) (d := sBytes b) hfv (hw hw2) hmap
                  exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                    (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
                · simp at h
              · err_close h
            · err_close h
          · rename_i hf4
            split at h
            · -- a parent
              rename_i hf3
              have hfv : f.val = 3 := by rw [hf3]; rfl
              obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
              rcases r1 with ⟨o, q2⟩ | err
              · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
                simp only [Std.bind_ok, uncurry_apply_pair] at h
                obtain ⟨⟨r2, v, v1⟩, hr2, h⟩ := bind_eq_ok.mp h
                rcases r2 with _ | err
                · obtain ⟨u, hu, hkey⟩ := uid_key_ok b o q2 hoq2 (by omega) _ _ _ _ hr2
                  simp only [uncurry_apply_pair] at h
                  simp only [Std.bind_ok] at h
                  split at h
                  · simp at h
                  rename_i hlen
                  have hlen' : v.length ≤ 4294967295 := by
                    simp only [GT.gt, not_lt] at hlen; scalar_tac
                  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
                  obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
                  have hi2' : i2.val = v.val.length := by
                    rw [IndexBuild.lift_eq hi2, cast_u32_val (by simpa using hlen')]; simp
                  have hk1 : KOf v v2 (ps ++ (acc.ancestors ++ #[u]).toList) := by
                    rw [Array.toList_append, ← List.append_assoc]
                    exact kof_snoc hpk hkey hi2' (push_ok hv2)
                  obtain ⟨x, hfin, R⟩ := entity_loop_ok hx s e hse he m hm us ps { bd with pkeys := v, poff := v2, tmp := v1 } attrs tags uid q2
                    { acc with ancestors := acc.ancestors ++ #[u] } bd' attrs' tags' hq2e (by omega)
                    hu0 hu1 hk1 ha ht h
                  have hpf := runs_entity_anc (n := m + 1) (d := sBytes b) hfv (hw hw2)
                    (runs_message hl hu)
                  exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                    (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
                · err_close h
              · err_close h
            · -- another field
              rename_i hf3
              obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
              rcases r1 with q3 | err
              · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
                simp only [Std.bind_ok] at h
                obtain ⟨x, hfin, R⟩ := entity_loop_ok hx s e hse he m hm us ps bd attrs tags uid q3
                  acc bd' attrs' tags' hq3e (by omega) hu0 hu1 hpk ha ht h
                have ne : ∀ c : Std.U32, ¬ f = c → f.val ≠ c.val := fun c hc e =>
                  hc (UScalar.eq_of_val_eq e)
                have hpf := runs_entity_skip (n := m + 1) (d := sBytes b)
                  (t := (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag))
                  (ne _ hf1) (ne _ hf2) (ne _ hf3) (ne _ hf4) hsk
                exact ⟨x, @runs_helper_step _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
                  (by omega) htg hpf runs_ignore (by omega) hq3e hfin, R⟩
              · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have hpe2 : p.val = e.val := by scalar_tac
    cases uid
    · simp at h
    simp only [↓reduceIte] at h
    obtain ⟨⟨r, v, v1⟩, hr, h⟩ := bind_eq_ok.mp h
    rcases r with a1 | err
    · obtain ⟨⟨r1, v2, v3⟩, hr1, h⟩ := bind_eq_ok.mp h
      rcases r1 with a2 | err
      · obtain ⟨v4, hv4, h⟩ := bind_eq_ok.mp h
        obtain ⟨v5, hv5, h⟩ := bind_eq_ok.mp h
        split at h
        · simp at h
        rename_i hnp
        obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
        have hi' := ok_of_spec (UScalar.sub_spec (by scalar_tac)) hi
        split at h
        · simp at h
        rename_i hi32
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
        obtain ⟨v6, hv6, h⟩ := bind_eq_ok.mp h
        have := ok_inj h
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl, rfl⟩ := this
        have hpo := congrArg List.length hpk.2
        simp only [List.length_map, ends_length] at hpo
        refine ⟨acc, by rw [hpe2, Nat.sub_self]; exact @runs_helper_done _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _, hu1 rfl, hpk, ha, ht,
          ⟨i1, push_ok hv6, ?_⟩, a1, v, v1, a2, hr, hr1, push_ok hv4, push_ok hv5⟩
        have hi32' : i.val ≤ 4294967295 := by simp only [GT.gt, not_lt] at hi32; scalar_tac
        rw [IndexBuild.lift_eq hi1, cast_u32_val hi32', hi'.1]
        simp only [alloc.vec.Vec.len_val]
        show bd.poff.val.length - 1 = _
        omega
      · err_close h
    · err_close h
termination_by _ _ _ _ p => e.val - p.val
decreasing_by all_goals omega

theorem fieldsOf_empty {fs : alloc.vec.Vec Fld} (h : fs.val = []) : FieldsOf #[] fs :=
  ⟨[], List.Perm.refl _, List.Pairwise.nil, by rw [h]; exact List.Forall₂.nil⟩

/-- `entity` on the `Entity` message at `s..e`. -/
theorem entity_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (m : Nat) (hm : b.length ≤ m + 1) (us ps : List EntityUID)
    (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld) (bd' : proto.Builder)
    (attrs' tags' : alloc.vec.Vec Fld) (hk : KOf bd.ekeys bd.eoff us) (hp : KOf bd.pkeys bd.poff ps)
    (h : proto.entity b s e bd attrs tags = ok (.Ok (), bd', attrs', tags')) :
    ∃ x : Cedarx.Proto.Entity,
      Runs (@parseMessageHelper _ _ (Cedarx.Proto.entityMsg (m + 1)) (e.val - s.val) default)
        (sBytes b) s.val e.val x ∧
      KOf bd'.ekeys bd'.eoff (us ++ [x.uid]) ∧ KOf bd'.pkeys bd'.poff (ps ++ x.ancestors.toList) ∧
      FieldsOf x.attrs attrs' ∧ FieldsOf x.tags tags' ∧
      (∃ c : Std.U32, bd'.pcount.val = bd.pcount.val ++ [c] ∧
        c.val = (ps ++ x.ancestors.toList).length) ∧
      ∃ a1 b1 st1 a2, pack.pack_record_in bd.seg 0#u32 attrs' 0#u32 bd.st = ok (.Ok a1, b1, st1) ∧
        pack.pack_record_in b1 0#u32 tags' 0#u32 st1 = ok (.Ok a2, bd'.seg, bd'.st) ∧
        bd'.attrs.val = bd.attrs.val ++ [a1] ∧ bd'.tags.val = bd.tags.val ++ [a2] := by
  unfold proto.entity at h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok.mp h
  have ha1' := ok_of_spec (P := fun v' : alloc.vec.Vec Fld => v'.val = [])
    (alloc.vec.Vec.clear_spec _ attrs) ha1
  obtain ⟨t1, ht1, h⟩ := bind_eq_ok.mp h
  have ht1' := ok_of_spec (P := fun v' : alloc.vec.Vec Fld => v'.val = [])
    (alloc.vec.Vec.clear_spec _ tags) ht1
  exact entity_loop_ok b hx s e hse he m hm us ps bd a1 t1 false s default bd' attrs' tags' hse
    (le_refl _) (fun _ => ⟨rfl, hk⟩) (fun h => by cases h)
    (by rw [show (default : Cedarx.Proto.Entity).ancestors.toList = [] from rfl, List.append_nil]; exact hp)
    (fieldsOf_empty ha1') (fieldsOf_empty ht1') h

/-! ### The entities loop -/

/-- The parent counts: `a`, then `a` plus the number of parents of each prefix of `L`. -/
def cnts (a : Nat) : List (List EntityUID) → List Nat
  | [] => [a]
  | l :: L => a :: cnts (a + l.length) L

theorem cnts_snoc : ∀ (a : Nat) (L : List (List EntityUID)) (l : List EntityUID),
    cnts a (L ++ [l]) = cnts a L ++ [a + L.flatten.length + l.length]
  | a, [], l => by simp [cnts]
  | a, l' :: L, l => by
    simp only [List.cons_append, cnts, cnts_snoc _ L l, List.flatten_cons, List.length_append]
    congr 3; omega

/-- What the builder holds after the entities `xs`: the keys of their UIDs, the keys of their
    parents, the parent counts, and the store segment packed from `items` at `addrs`. -/
structure BInv (bd : proto.Builder) (xs : List Cedarx.Proto.Entity)
    (items : List (alloc.vec.Vec Fld × alloc.vec.Vec Fld)) (addrs : List (Std.U32 × Std.U32)) :
    Prop where
  ek : KOf bd.ekeys bd.eoff (xs.map (·.uid))
  pk : KOf bd.pkeys bd.poff (xs.map (·.ancestors.toList)).flatten
  pc : bd.pcount.val.map (·.val) = cnts 0 (xs.map (·.ancestors.toList))
  pack : PackStore 0#u32 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U32) items bd.seg bd.st
    addrs
  args : List.Forall₂ EntArgs items (xs.map edata)
  atr : bd.attrs.val = addrs.map (·.1)
  tgs : bd.tags.val = addrs.map (·.2)
  canon : ∀ x ∈ xs, Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray x.attrs)) ∧
    Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray x.tags))

theorem packStore_snoc {seg : Std.U32} {buf : alloc.vec.Vec Std.U8} {st : alloc.vec.Vec Std.U32}
    {items bf stf addrs} (h : PackStore seg buf st items bf stf addrs) :
    ∀ {fa ft a1 b1 st1 a2 b2 st2},
    pack.pack_record_in bf seg fa 0#u32 stf = ok (.Ok a1, b1, st1) →
    pack.pack_record_in b1 seg ft 0#u32 st1 = ok (.Ok a2, b2, st2) →
    PackStore seg buf st (items ++ [(fa, ft)]) b2 st2 (addrs ++ [(a1, a2)]) := by
  induction h with
  | nil buf st => intro _ _ _ _ _ _ _ _ h1 h2; exact .cons h1 h2 (.nil _ _)
  | cons g1 g2 _ ih => intro _ _ _ _ _ _ _ _ h1 h2; exact .cons g1 g2 (ih h1 h2)

theorem packStore_length {seg : Std.U32} {buf : alloc.vec.Vec Std.U8} {st : alloc.vec.Vec Std.U32}
    {items bf stf addrs} (h : PackStore seg buf st items bf stf addrs) :
    items.length = addrs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem canonical_of_fieldsOf {a : Array (String × Value)} {fs : alloc.vec.Vec Fld}
    (h : FieldsOf a fs) : Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray a)) := by
  obtain ⟨ls, hp, hs, hr⟩ := h
  exact (vr_record (items := a) hp hs hr).2.2

theorem entArgs_of {it : alloc.vec.Vec Fld × alloc.vec.Vec Fld} {x : Cedarx.Proto.Entity}
    (ha : FieldsOf x.attrs it.1) (ht : FieldsOf x.tags it.2) : EntArgs it (edata x) := by
  obtain ⟨la, hpa, hsa, hra⟩ := ha
  obtain ⟨lt, hpt, hst, hrt⟩ := ht
  have va := vr_record (items := x.attrs) hpa hsa hra
  have vt := vr_record (items := x.tags) hpt hst hrt
  exact ⟨va.1, Cedarx.Packed.erase_canonical va.2.1, vt.1, Cedarx.Packed.erase_canonical vt.2.1⟩

theorem bInv_snoc {bd bd' : proto.Builder} {xs : List Cedarx.Proto.Entity} {items addrs}
    {x : Cedarx.Proto.Entity} {attrs' tags' : alloc.vec.Vec Fld} (I : BInv bd xs items addrs)
    (hk : KOf bd'.ekeys bd'.eoff (xs.map (·.uid) ++ [x.uid]))
    (hp : KOf bd'.pkeys bd'.poff ((xs.map (·.ancestors.toList)).flatten ++ x.ancestors.toList))
    (ha : FieldsOf x.attrs attrs') (ht : FieldsOf x.tags tags')
    (hc : ∃ c : Std.U32, bd'.pcount.val = bd.pcount.val ++ [c] ∧
      c.val = ((xs.map (·.ancestors.toList)).flatten ++ x.ancestors.toList).length)
    (hpk : ∃ a1 b1 st1 a2, pack.pack_record_in bd.seg 0#u32 attrs' 0#u32 bd.st = ok (.Ok a1, b1, st1) ∧
      pack.pack_record_in b1 0#u32 tags' 0#u32 st1 = ok (.Ok a2, bd'.seg, bd'.st) ∧
      bd'.attrs.val = bd.attrs.val ++ [a1] ∧ bd'.tags.val = bd.tags.val ++ [a2]) :
    ∃ ad, BInv bd' (xs ++ [x]) (items ++ [(attrs', tags')]) (addrs ++ [ad]) := by
  obtain ⟨c, hc1, hc2⟩ := hc
  obtain ⟨a1, b1, st1, a2, h1, h2, ha1, ht1⟩ := hpk
  refine ⟨(a1, a2), ⟨?_, ?_, ?_, packStore_snoc I.pack h1 h2, ?_, ?_, ?_, ?_⟩⟩
  · simpa using hk
  · simpa using hp
  · rw [hc1, List.map_append, I.pc, List.map_append, List.map_singleton, List.map_singleton, cnts_snoc,
      hc2]
    simp
  · simpa using List.rel_append I.args (List.Forall₂.cons (entArgs_of (it := (attrs', tags')) ha ht)
      List.Forall₂.nil)
  · rw [ha1, I.atr]; simp
  · rw [ht1, I.tgs]; simp
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact I.canon y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact ⟨canonical_of_fieldsOf ha, canonical_of_fieldsOf ht⟩

open _root_.Proto in
/-- The loop of `entities`: the fields of the `Entities` message from `p`. -/
theorem entities_loop_ok (hx : ExtAgree) (e : Std.Usize) (he : e.val ≤ b.length) (m : Nat)
    (hm : b.length ≤ m + 1) :
    ∀ (bd : proto.Builder) (attrs tags : alloc.vec.Vec Fld) (p : Std.Usize)
      (acc : Cedarx.Proto.Entities) (items addrs) (bd' : proto.Builder),
      p.val ≤ e.val → BInv bd acc.entities.toList items addrs →
      proto.entities_loop b bd attrs tags e p = ok (.Ok (), bd') →
      ∃ x : Cedarx.Proto.Entities,
        Runs (@parseMessageHelper _ _ (Cedarx.Proto.entitiesMsg (m + 1)) (e.val - p.val) acc)
          (sBytes b) p.val e.val x ∧
        ∃ items' addrs', BInv bd' x.entities.toList items' addrs' := by
  intro bd attrs tags p acc items addrs bd' hpe I h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.entities_loop at h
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
        rcases r1 with ⟨o, q2⟩ | err
        · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨⟨r2, bd1, attrs1, tags1⟩, hr2, h⟩ := bind_eq_ok.mp h
          rcases r2 with _ | err
          · obtain ⟨x, hrun, hk, hp, ha, ht, hc, hpk⟩ := entity_ok b hx o q2 hoq2 (by omega) m hm _ _
              bd attrs tags bd1 attrs1 tags1 I.ek I.pk hr2
            obtain ⟨ad, I'⟩ := bInv_snoc I hk hp ha ht hc hpk
            simp only [uncurry_apply_pair, Std.bind_ok] at h
            obtain ⟨y, hfin, R⟩ := entities_loop_ok hx e he m hm bd1 attrs1 tags1 q2
              { entities := acc.entities ++ #[x] } _ _ bd' hq2e (by simpa using I') h
            have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
              rw [hw2]; rfl
            have hpf := runs_entities_ent (n := m + 1) (d := sBytes b) hfv hw
              (@runs_message _ _ (Cedarx.Proto.entityMsg (m + 1)) _ _ _ _ _ _ hl hrun)
            exact ⟨y, @runs_helper_step _ _ (Cedarx.Proto.entitiesMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
              (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, R⟩
          · err_close h
        · err_close h
      · rename_i hf1
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          obtain ⟨y, hfin, R⟩ := entities_loop_ok hx e he m hm bd attrs tags q3 acc items addrs bd'
            hq3e I h
          have hne : f.val ≠ 1 := fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          have hpf := runs_entities_skip (n := m + 1) (d := sBytes b)
            (t := (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag)) hne hsk
          exact ⟨y, @runs_helper_step _ _ (Cedarx.Proto.entitiesMsg (m + 1)) _ _ _ _ _ _ _ _ _ _ _
            (by omega) htg hpf runs_ignore (by omega) hq3e hfin, R⟩
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have hpe2 : p.val = e.val := by scalar_tac
    have := ok_inj h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl⟩ := this
    exact ⟨acc, by rw [hpe2, Nat.sub_self]; exact @runs_helper_done _ _ (Cedarx.Proto.entitiesMsg (m + 1)) _ _ _,
      items, addrs, I⟩
termination_by _ _ _ p => e.val - p.val
decreasing_by all_goals omega

/-! ### `load_entities` -/

theorem ends_shift : ∀ (a : Nat) (L : List EntityUID), ends a L = (ends 0 L).map (· + a)
  | a, [] => by simp [ends]
  | a, u :: L => by
    simp only [ends, List.map_cons, Nat.zero_add]
    rw [ends_shift (a + _) L, ends_shift (ukb u).length L, List.map_map]
    congr 2; funext y; simp only [Function.comp]; omega

theorem cnts_shift : ∀ (a : Nat) (L : List (List EntityUID)), cnts a L = (cnts 0 L).map (· + a)
  | a, [] => by simp [cnts]
  | a, l :: L => by
    simp only [cnts, List.map_cons, Nat.zero_add]
    rw [cnts_shift (a + _) L, cnts_shift l.length L, List.map_map]
    congr 2; funext y; simp only [Function.comp]; omega

theorem push_shifted_loop_ok (v : alloc.vec.Vec Std.U32) (d : Std.U32) :
    ∀ (out : alloc.vec.Vec Std.U32) (i : Std.Usize) (ok1 : Bool) (out' : alloc.vec.Vec Std.U32),
      proto.push_shifted_loop out v d i ok1 = ok (true, out') →
      ok1 = true ∧ out'.val.map (·.val) = out.val.map (·.val) ++ (v.val.drop i.val).map (·.val + d.val) := by
  intro out i ok1 out' h
  unfold proto.push_shifted_loop at h
  dsimp only at h
  split at h
  · rename_i hi
    have hiv : i.val < v.val.length := by scalar_tac
    obtain ⟨i2, hi2, h'⟩ := bind_eq_ok.mp h
    clear h; rename' h' => h
    have hi2' := ok_of_spec (alloc.vec.Vec.index_usize_spec v i (by scalar_tac)) hi2
    obtain ⟨i3, hi3, h'⟩ := bind_eq_ok.mp h
    clear h; rename' h' => h
    obtain ⟨i4, hi4, h'⟩ := bind_eq_ok.mp h
    clear h; rename' h' => h
    have h3 : i3.val = i2.val := by
      rw [IndexBuild.lift_eq hi3, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
    have h4 : i4.val = d.val := by
      rw [IndexBuild.lift_eq hi4, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
    obtain ⟨x, hxa, h'⟩ := bind_eq_ok.mp h
    clear h; rename' h' => h
    have hx := ok_of_spec (UScalar.add_spec (by scalar_tac)) hxa
    have hxv : x.val = i2.val + d.val := by omega
    have hdrop : v.val.drop i.val = i2 :: v.val.drop (i.val + 1) := by
      have hvi : v.val[i.val] = i2 := by rw [hi2']
      rw [List.drop_eq_getElem_cons hiv, hvi]
    clear hi2'
    split at h
    · obtain ⟨⟨out1, ok2⟩, hp, h'⟩ := bind_eq_ok.mp h
      clear h; rename' h' => h
      have := ok_inj hp
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      simp only [uncurry_apply_pair] at h
      obtain ⟨i5, hi5, h'⟩ := bind_eq_ok.mp h
      clear h; rename' h' => h
      have hi5' := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)) hi5
      have hi5'' : i5.val = i.val + 1 := by scalar_tac
      obtain ⟨hf, -⟩ := push_shifted_loop_ok v d out i5 false out' h
      cases hf
    · rename_i hle
      obtain ⟨⟨out1, ok2⟩, hp, h'⟩ := bind_eq_ok.mp h
      clear h; rename' h' => h
      obtain ⟨i5, hi5, hp⟩ := bind_eq_ok.mp hp
      obtain ⟨out2, ho2, hp⟩ := bind_eq_ok.mp hp
      have := ok_inj hp
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨i6, hi6, h'⟩ := bind_eq_ok.mp h
      clear h; rename' h' => h
      have hi6' := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)) hi6
      have hi6'' : i6.val = i.val + 1 := by scalar_tac
      obtain ⟨hok, hrest⟩ := push_shifted_loop_ok v d out2 i6 ok1 out' h
      refine ⟨hok, ?_⟩
      have hx32 : x.val ≤ 4294967295 := by simp only [GT.gt, not_lt] at hle; scalar_tac
      have hi5v : i5.val = x.val := by
        rw [IndexBuild.lift_eq hi5, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      rw [hrest, push_ok ho2, hdrop, hi6'']
      simp [hi5v, hxv]
  · have := ok_inj h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨rfl, ?_⟩
    have : v.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by _ i => v.val.length - i.val
decreasing_by all_goals omega

theorem push_shifted_ok {out v out' : alloc.vec.Vec Std.U32} {i : Std.Usize} {d : Std.U32}
    (h : proto.push_shifted out v i d = ok (true, out')) :
    out'.val.map (·.val) = out.val.map (·.val) ++ (v.val.drop i.val).map (·.val + d.val) :=
  (push_shifted_loop_ok v d out i true out' h).2

/-- `load_entities` on the protobuf `Entities` message `b`: `Cedarx.Proto.entities` decodes `b`
    to the entities of a message `x`; the store segment is packed from the fields of the
    entities of `x`, in order, and the `KEntities` holds their keys, then the keys of their
    parents, and the parent ranges. -/
theorem load_entities_ok_canon (hx : ExtAgree) {seg : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (h : proto.load_entities b = ok (.Ok (seg, fe))) :
    ∃ x : Cedarx.Proto.Entities, Cedarx.Proto.entities (sBytes b) = .ok x.toEntities ∧
      ∃ items addrs stf,
        PackStore 0#u32 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U32) items seg stf addrs ∧
        List.Forall₂ EntArgs items (x.entities.toList.map edata) ∧
        fe.attrs.val = addrs.map (·.1) ∧ fe.tags.val = addrs.map (·.2) ∧
        fe.buf.val.map toU8 = kcat (x.entities.toList.map (·.uid) ++
          (x.entities.toList.map (·.ancestors.toList)).flatten) ∧
        fe.off.val.map (·.val) = ends 0 (x.entities.toList.map (·.uid) ++
          (x.entities.toList.map (·.ancestors.toList)).flatten) ∧
        fe.pst.val.map (·.val) = cnts x.entities.size (x.entities.toList.map (·.ancestors.toList)) ∧
        ∀ e ∈ x.entities.toList, Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray e.attrs)) ∧
          Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray e.tags)) := by
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.load_entities at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hlen
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  have hv' := push_ok hv
  obtain ⟨⟨r, bd⟩, hr, h⟩ := bind_eq_ok.mp h
  rcases r with _ | err
  · unfold proto.entities at hr
    have I0 : BInv ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, v, alloc.vec.Vec.new Std.U8, v, v,
        alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
        alloc.vec.Vec.new Std.U8⟩ (default : Cedarx.Proto.Entities).entities.toList [] [] := by
      have hv0 : v.val.map (·.val) = [0] := by rw [hv']; rfl
      exact ⟨⟨rfl, hv0⟩, ⟨rfl, hv0⟩, hv0, .nil _ _, .nil, rfl, rfl, fun x hx => absurd hx List.not_mem_nil⟩
    obtain ⟨x, hrun, items, addrs, I⟩ := entities_loop_ok b hx (Slice.len b) (by simp) b.length
      (by omega) _ _ _ 0#usize default [] [] bd (by simp) I0 hr
    have hent : Cedarx.Proto.entities (sBytes b) = .ok x.toEntities := by
      unfold Cedarx.Proto.entities
      rw [hsz]
      have hrun' : Runs (@parseMessageHelper _ _ (Cedarx.Proto.entitiesMsg (b.length + 1))
          (sBytes b).size default) (sBytes b) 0 (sBytes b).size x := by
        rw [hsz]; simpa using hrun
      rw [@interpret_of_runs _ _ (Cedarx.Proto.entitiesMsg (b.length + 1)) _ _ hrun']
      rfl
    refine ⟨x, hent, ?_⟩
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
    split at h
    · simp at h
    rename_i hne
    split at h
    · simp at h
    rename_i hsh
    obtain ⟨buf, hbuf, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨b1, off⟩, hoff, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    split at h
    · rename_i hb1
      subst hb1
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨b2, pst⟩, hpst, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hb2
        subst hb2
        have := ok_inj h
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        refine ⟨items, addrs, bd.st, I.pack, I.args, I.atr, I.tgs, ?_, ?_, ?_, I.canon⟩
        · show buf.val.map toU8 = _
          have hp := ProtoName.push_range_ok (b := bd.pkeys.deref) (o := 0#usize) (by simp)
            (by simp [alloc.vec.Vec.deref]) hbuf
          rw [hp, I.ek.1, kcat_append, ← I.pk.1]
          simp [ProtoWire.bs, alloc.vec.Vec.deref, List.slice]
        · show off.val.map (·.val) = _
          have hshv : (alloc.vec.Vec.len bd.ekeys).val ≤ 4294967295 := by
            simp only [GT.gt, not_lt] at hsh; scalar_tac
          have hi2v : i2.val = bd.ekeys.val.length := by
            rw [IndexBuild.lift_eq hi2, cast_u32_val hshv]; simp
          have hdr : List.map (fun x => x.val + i2.val) (List.drop (1#usize).val bd.poff.val) =
              ((bd.poff.val.map (·.val)).drop 1).map (· + i2.val) := by
            simp [Function.comp_def]
          have hk := congrArg List.length I.ek.1
          simp only [List.length_map] at hk
          rw [push_shifted_ok hoff, I.ek.2, hdr, I.pk.2, ends_append, ends_shift (0 + _), hi2v, hk]
          simp
        · show pst.val.map (·.val) = _
          have hnev : (alloc.vec.Vec.len bd.attrs).val ≤ 4294967295 := by
            simp only [GT.gt, not_lt] at hne; scalar_tac
          have hi3v : i3.val = bd.attrs.val.length := by
            rw [IndexBuild.lift_eq hi3, cast_u32_val hnev]; simp
          have hdr : List.map (fun x => x.val + i3.val) (List.drop (0#usize).val bd.pcount.val) =
              (bd.pcount.val.map (·.val)).map (· + i3.val) := by
            simp
          rw [push_shifted_ok hpst, hdr, I.pc, hi3v, I.atr]
          have hl := packStore_length I.pack
          have hl2 := I.args.length_eq
          simp only [List.length_map, Array.length_toList] at hl2
          simp only [alloc.vec.Vec.new, List.length_map, ← hl, hl2,
            Array.size_eq_length_toList]
          exact (cnts_shift _ _).symm
      · simp at h
    · simp at h
  · err_close h


/-- `load_entities` on the protobuf `Entities` message `b`: `Cedarx.Proto.entities` decodes `b`
    to the entities of a message `x`; the store segment is packed from the fields of the
    entities of `x`, in order, and the `KEntities` holds their keys, then the keys of their
    parents, and the parent ranges. -/
theorem load_entities_ok (hx : ExtAgree) {seg : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (h : proto.load_entities b = ok (.Ok (seg, fe))) :
    ∃ x : Cedarx.Proto.Entities, Cedarx.Proto.entities (sBytes b) = .ok x.toEntities ∧
      ∃ items addrs stf,
        PackStore 0#u32 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U32) items seg stf addrs ∧
        List.Forall₂ EntArgs items (x.entities.toList.map edata) ∧
        fe.attrs.val = addrs.map (·.1) ∧ fe.tags.val = addrs.map (·.2) ∧
        fe.buf.val.map toU8 = kcat (x.entities.toList.map (·.uid) ++
          (x.entities.toList.map (·.ancestors.toList)).flatten) ∧
        fe.off.val.map (·.val) = ends 0 (x.entities.toList.map (·.uid) ++
          (x.entities.toList.map (·.ancestors.toList)).flatten) ∧
        fe.pst.val.map (·.val) = cnts x.entities.size (x.entities.toList.map (·.ancestors.toList)) := by
  obtain ⟨x, hx1, items, addrs, stf, h1, h2, h3, h4, h5, h6, h7, -⟩ := load_entities_ok_canon b hx h
  exact ⟨x, hx1, items, addrs, stf, h1, h2, h3, h4, h5, h6, h7⟩

end

end CedarxProofs.ProtoEntity
