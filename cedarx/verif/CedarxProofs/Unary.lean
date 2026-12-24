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

import CedarxProofs.Step
import CedarxProofs.Ip

/-!
# One-operand instructions on values held by address

`IsEmpty`, `IsType`, `IpV4`, `IpV6`, `IpLoopback` and `IpMulticast` read their operand with
`exec.val_of`, which checks the tag of the cell and returns the segment and offset of the
value. `stepSim_val1` is the simulation of such an instruction, given what the Rust computes
from the segment and offset (`K`) and what the abstract instruction does.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec

namespace CedarxProofs

open Cedarx.Simulate (erase_prim)

theorem val_of_spec (st rq li wk : alloc.vec.Vec Std.U8) (c : prog.Cell) (t : Std.U8) :
    exec.val_of st rq li wk c t ⦃ r =>
      (c.tag = t → ∃ o : Std.Usize, o.val = (UScalar.cast .U32 c.pay).val % 2^30 ∧
        r = .Ok (segOf st rq li wk (UScalar.cast .U32 c.pay), o)) ∧
      (¬ c.tag = t → r = .Err (.Vm .Fault)) ⦄ := by
  unfold exec.val_of
  by_cases h : c.tag = t
  · simp only [h, ↓reduceIte, exec.addr_of, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    exact ⟨⟨o, ho, by rw [hs]⟩, fun h' => absurd trivial h'⟩
  · simp only [h, ↓reduceIte, exec.fault, WP.spec_ok]
    exact ⟨fun h' => h'.elim, fun _ => trivial⟩

/-- The address in a cell holding a value other than a boolean or a number. -/
theorem CellR.addr {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c) (hb : valTag v ≠ 0)
    (hi : isNum (valTag v) = false) :
    toU8 c.tag = valTag v ∧ MCorr m v (toU32 (UScalar.cast .U32 c.pay)) := by
  obtain ⟨hlt, ht, hm⟩ := (cellR_ref hb hi).mp h
  refine ⟨ht, ?_⟩
  rw [← toU32_eq_toUInt32]
  have : (UScalar.cast .U32 c.pay).val = c.pay.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt hlt
  rw [this]; exact hm

/-- `exec_step` on a one-operand instruction that reads a value of tag `t` by address, and
    computes `K s o` from its segment `s` and offset `o`. -/
def val1Step (st rq li wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (pc sp : Std.Usize) (t : Std.U8)
    (K : alloc.vec.Vec Std.U8 → Std.Usize → Std.Result (core.result.Result prog.Cell exec.Stop)) :
    Std.Result (exec.Next × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec prog.Cell) ×
      (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Std.U32 × Std.U32))) := do
  let i ← sp - 1#usize
  let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
  let r ← exec.val_of st rq li wk c t
  match r with
  | core.result.Result.Ok p1 =>
    let (s, o) := p1
    let r1 ← K s o
    let (n, stack1) ← exec.put1 stack sp pc r1
    ok (n, wk, stack1, refs, fields)
  | core.result.Result.Err e =>
    let (n, stack1) ← exec.put1 stack sp pc (core.result.Result.Err e)
    ok (n, wk, stack1, refs, fields)

/-- The simulation of a one-operand instruction that reads a value of tag `t` by address. -/
theorem stepSim_val1 (i : Cedarx.Instr) (op : prog.Op) (t : Std.U8)
    (htb : toU8 t ≠ 0) (hti : isNum (toU8 t) = false)
    (K : alloc.vec.Vec Std.U8 → Std.Usize → Std.Result (core.result.Result prog.Cell exec.Stop))
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp =
        val1Step st rq p.lits wk stack refs fields pc sp t K)
    (heff : prog.effect op = ok (1#u32, 1#u32))
    (hsem : ∀ env (s : Cedarx.InstrSem.State) v rest
      (st rq li wk : alloc.vec.Vec Std.U8) (x : Std.U32) (o : Std.Usize),
      s.stack = v :: rest → valTag v = toU8 t → MCorr (Mem.ofVecs st rq li wk) v (toU32 x) →
      o.val = x.val % 2^30 →
      ∃ R, Cedarx.InstrSem.exec1 env s i =
          Cedarx.InstrSem.finish s rest R ∧
        K (segOf st rq li wk x) o ⦃ r => ResO (Mem.ofVecs st rq li wk) R r ⦄)
    (herr : ∀ env (s : Cedarx.InstrSem.State) v rest,
      s.stack = v :: rest → valTag v ≠ toU8 t →
      Cedarx.InstrSem.exec1 env s i = .halt .fault) :
    StepSim i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  unfold val1Step
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  have hpcl := pc_lt_max hop
  refine read1 stack sp _ c0 (by omega) hrel.hle hc0 ?_
  refine WP.spec_bind (val_of_spec st rq p.lits wk c0 t) ?_
  intro r ⟨hok, herr'⟩
  by_cases ht : c0.tag = t
  · obtain ⟨o, ho, rfl⟩ := hok ht
    have htag : toU8 c0.tag = toU8 t := by rw [ht]
    have hvt : valTag v = toU8 t := by
      apply UInt8.toNat_inj.mp; rw [← hcv.cellR.tag_val, ← toU8_toNat, htag]
    obtain ⟨_, hm⟩ := hcv.cellR.addr (by rw [hvt]; exact htb) (by rw [hvt]; exact hti)
    obtain ⟨R, habs, hK⟩ := hsem env s v rest st rq p.lits wk _ o hs hvt hm ho
    simp only [Std.uncurry_apply_pair]
    rw [habs]
    refine WP.spec_bind hK ?_
    intro r1 hr1
    exact put1_frame hr1 hrest hsp hrel.hle hrel.hpc hpcl
  · rw [herr' ht]
    simp only
    have hvt : valTag v ≠ toU8 t := by
      intro e; apply ht; apply toU8_inj
      apply UInt8.toNat_inj.mp; rw [← e, toU8_toNat, hcv.cellR.tag_val]
    rw [herr env s v rest hs hvt]
    exact put1_frame (R := .error .typeError) (by simp [ResO]) hrest hsp hrel.hle hrel.hpc hpcl

theorem bind_uncurry {α β γ δ : Type} (f : α → β → Std.Result γ) (x : α × β)
    (k : γ → Std.Result δ) :
    Std.bind (Std.uncurry f x) k = Std.uncurry (fun a b => Std.bind (f a b) k) x := by
  cases x; rfl

theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : Std.Result α)
    (k : α → Std.Result β) :
    Std.bind (if c then a else b) k = if c then Std.bind a k else Std.bind b k := by
  split <;> rfl

/-- A boolean result. -/
theorem cbool_res (m : Mem) (b b' : Bool) (h : b = b') :
    (do let c ← exec.cbool b; ok (core.result.Result.Ok c)) ⦃ r =>
      ResO m (.ok (.prim (.bool b'))) r ⦄ := by
  refine WP.spec_bind (cbool_ocorr m b b' h) ?_
  intro c hc
  simp only [WP.spec_ok, ResO, erase_prim]
  exact ⟨hc, canonical_prim _⟩

/-! ### `IsEmpty` -/

theorem stepSim_isEmpty : StepSim .isEmpty .IsEmpty := by
  refine stepSim_val1 .isEmpty .IsEmpty mem.TAG_SET (by rw [toU8_TAG_SET]; decide)
    (by rw [toU8_TAG_SET]; decide)
    (fun s o => do
      let i1 ← mem.count s o
      let c1 ← exec.cbool (i1 = 0#u32)
      ok (core.result.Result.Ok c1)) ?_ rfl ?_ ?_
  · intro E EI p st rq wk stack refs fields vars ents pc sp hop
    simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
      Std.bind_assoc]
    rfl
  · intro env s v rest st rq li wk x o hs hvt hm ho
    have hts : valTag v = TAG_SET := by rw [hvt, toU8_TAG_SET]
    obtain ⟨vs, rfl⟩ := valTag_set hts
    refine ⟨.ok (.prim (.bool (Cedar.Data.Set.mk vs).isEmpty)), by
      simp [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs,
        apply₁], ?_⟩
    simp only [MCorr, Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at hm
    obtain ⟨_, hsz, hcnt, _⟩ := hm
    have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    step as ⟨n, hn⟩
    have hn' : n.val = vs.length := by
      rw [← hcnt, ← toU32_toNat, hn (by rw [ho]; omega), ho]
    refine cbool_res _ _ _ ?_
    cases vs with
    | nil =>
      have : n = 0#u32 := (UScalar.eq_equiv _ _).mpr (by rw [hn']; rfl)
      simp [this, Cedar.Data.Set.isEmpty, Cedar.Data.Set.empty]
    | cons a l =>
      have : ¬ n = 0#u32 := fun e => by
        have := (UScalar.eq_equiv _ _).mp e; rw [hn'] at this; simp at this
      simp [this, Cedar.Data.Set.isEmpty, Cedar.Data.Set.empty]
  · intro env s v rest hs hvt
    simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs]
    rw [toU8_TAG_SET] at hvt
    have : apply₁ .isEmpty v = .error .typeError := by
      unfold apply₁; split <;> simp_all [valTag]
    rw [this]; rfl

/-! ### `IsType` -/

theorem uid_ty_spec (s : alloc.vec.Vec Std.U8) (o : Std.Usize) (h : o.val < 2^30) :
    mem.uid_ty s o ⦃ r => r.1.val = o.val + 5 ∧
      (o.val + 5 ≤ s.length → r.2.val = (readU32 (toBytes s) (o.val + 1)).toNat) ⦄ := by
  unfold mem.uid_ty
  step*
  refine ⟨i_post, fun h5 => ?_⟩
  rw [i3_post, U32.cast_Usize_val_eq, ← toU32_toNat, i2_post (by omega), i1_post]

/-- The type bytes of a UID: the `tl` bytes after its type length. -/
theorem uid_ty_bytes (l : List Std.U8) (p K : Nat) (ty eid : String)
    (hK : 4 + (utf8 ty).length ≤ K)
    (h : ((l.drop (p + 1)).take K).map toU8 = uidKeyBytes ty eid) :
    ((l.drop (p + 5)).take (utf8 ty).length).map toU8 = utf8 ty := by
  have e : (l.drop (p + 5)).take (utf8 ty).length =
      (((l.drop (p + 1)).take K).drop 4).take (utf8 ty).length := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    rw [show p + 1 + 4 = p + 5 by omega, Nat.min_eq_left (by omega)]
  rw [e, List.map_take, List.map_drop, h]
  simp only [uidKeyBytes, List.append_assoc]
  rw [List.drop_left' (by simp [le32]), List.take_left' rfl]

theorem stepSim_isType (ety : EntityType) (bs : alloc.vec.Vec Std.U8)
    (hety : bs.val.map toU8 = utf8 (encName ety)) :
    StepSim (.isType ety) (.IsType bs) := by
  refine stepSim_val1 (.isType ety) (.IsType bs) mem.TAG_UID (by rw [toU8_TAG_UID]; decide)
    (by rw [toU8_TAG_UID]; decide)
    (fun s o => do
      let (q, n) ← mem.uid_ty s o
      let i1 := alloc.vec.Vec.len bs
      if n = i1 then do
        let b ← mem.bytes_eq s q bs 0#usize n
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1)
      else do
        let c1 ← exec.cbool false
        ok (core.result.Result.Ok c1)) ?_ rfl ?_ ?_
  · intro E EI p st rq wk stack refs fields vars ents pc sp hop
    simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
      Std.bind_assoc, bind_uncurry, ite_bind_eq]
    rfl
  · intro env s v rest st rq li wk x o hs hvt hm ho
    obtain ⟨u, rfl⟩ := valTag_uid (by rw [hvt, toU8_TAG_UID])
    refine ⟨.ok (.prim (.bool (ety == u.ty))), by
      simp [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs,
        apply₁], ?_⟩
    simp only [MCorr, MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32,
      size_ofVecs, bytesAt_toBytes, ← ho] at hm
    obtain ⟨_, hsz, htl, hel, hbytes⟩ := hm
    have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    refine WP.spec_bind (uid_ty_spec _ o hob) ?_
    rintro ⟨q, n⟩ ⟨hq, hn⟩
    have hn' : n.val = (utf8 (encName u.ty)).length := by rw [hn (by omega), htl]
    simp only [Std.uncurry_apply_pair]
    have hty := uid_ty_bytes _ o.val _ _ _ (by omega) hbytes
    have hiff : ety = u.ty ↔ (utf8 (encName u.ty)).length = bs.length ∧
        ((segOf st rq li wk x).val.drop (o.val + 5)).take (utf8 (encName u.ty)).length = bs.val := by
      constructor
      · rintro rfl
        have hl := congrArg List.length hety
        rw [List.length_map] at hl
        refine ⟨hl.symm, map_toU8_inj ?_⟩
        rw [hty, hety]
      · rintro ⟨_, he⟩
        have := congrArg (List.map toU8) he
        rw [hty, hety] at this
        exact (encName_eq_iff.mp (utf8_inj this)).symm
    by_cases hlen : n = alloc.vec.Vec.len bs
    · have hlv : n.val = bs.length := by rw [hlen]; simp
      simp only [hlen, ↓reduceIte]
      refine WP.spec_bind (bytes_eq_spec _ q bs 0#usize (alloc.vec.Vec.len bs)) ?_
      intro b hb
      refine cbool_res _ _ _ ?_
      have hlen' : (alloc.vec.Vec.len bs).val = bs.length := by simp
      have h0 : (0#usize).val = 0 := by simp
      simp only [hlen', h0, hq, Nat.zero_add, List.drop_zero, List.take_length, le_refl,
        true_and] at hb
      rw [Bool.eq_iff_iff, hb, beq_iff_eq, hiff, ← hn', hlv]
      constructor
      · rintro ⟨_, he⟩; exact ⟨rfl, he⟩
      · rintro ⟨_, he⟩; exact ⟨by omega, he⟩
    · simp only [hlen, ↓reduceIte]
      refine cbool_res _ _ _ ?_
      symm
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, hiff]
      rintro ⟨hl, _⟩
      apply hlen; apply (UScalar.eq_equiv _ _).mpr; rw [hn', hl]; simp
  · intro env s v rest hs hvt
    simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs]
    rw [toU8_TAG_UID] at hvt
    have : apply₁ (.is ety) v = .error .typeError := by
      unfold apply₁; split <;> simp_all [valTag]
    rw [this]; rfl

/-! ### The IP tests -/

theorem ip_fields_corr (st rq li wk : alloc.vec.Vec Std.U8) (x : Std.U32) (o : Std.Usize)
    (ip : IPAddr) (hm : MCorr (Mem.ofVecs st rq li wk) (.ext (.ipaddr ip)) (toU32 x))
    (ho : o.val = x.val % 2^30) :
    mem.ip_fields (segOf st rq li wk x) o ⦃ r => fieldsL r = ipFields ip ⦄ := by
  have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
  simp only [MCorr, Mem.ipIsV6, Mem.ipPre, Mem.ipHi, Mem.ipLo, seg_ofVecs, off_toU32,
    size_ofVecs, ← ho] at hm
  obtain ⟨_, hsz, hf⟩ := hm
  refine WP.spec_mono (ip_fields_spec _ o hob) ?_
  rintro r hr
  obtain ⟨h1, h2, h3, h4⟩ := hr hsz
  rw [← hf, fieldsL, h1, h2, h3, h4]

/-- The value of an IP test on a cell holding an IP value. -/
theorem ip_test (st rq li wk : alloc.vec.Vec Std.U8) (x : Std.U32) (o : Std.Usize)
    (ip : IPAddr) (hm : MCorr (Mem.ofVecs st rq li wk) (.ext (.ipaddr ip)) (toU32 x))
    (ho : o.val = x.val % 2^30) (f : Bool × Std.U8 × Std.U64 × Std.U64 → Std.Result Bool)
    (b : Bool) (hf : ∀ t, fieldsL t = ipFields ip → f t ⦃ r => r = b ⦄) :
    (do
      let t ← mem.ip_fields (segOf st rq li wk x) o
      let b ← f t
      let c1 ← exec.cbool b
      ok (core.result.Result.Ok c1)) ⦃ r => ResO (Mem.ofVecs st rq li wk) (.ok (.prim (.bool b))) r ⦄ := by
  refine WP.spec_bind (ip_fields_corr st rq li wk x o ip hm ho) ?_
  intro t ht
  refine WP.spec_bind (hf t ht) ?_
  intro r hr
  exact cbool_res _ _ _ hr

theorem call_ip_err {cf : ExtFun} {v : Value} (hv : valTag v ≠ TAG_IP)
    (hcf : cf = .isIpv4 ∨ cf = .isIpv6 ∨ cf = .isLoopback ∨ cf = .isMulticast) :
    call cf [v] = .error .typeError := by
  have : ∀ ip, v ≠ .ext (.ipaddr ip) := by rintro x rfl; exact hv rfl
  rcases hcf with rfl | rfl | rfl | rfl <;> (simp only [call]; split <;> simp_all)

/-- The simulation of an IP test: `f` computes `sem ip` from the fields of `ip`, and the
    abstract instruction is Cedar's `cf`. -/
theorem stepSim_ip1 (eop : Cedarx.ExtOp) (op : prog.Op) (cf : ExtFun)
    (hcf : cf = .isIpv4 ∨ cf = .isIpv6 ∨ cf = .isLoopback ∨ cf = .isMulticast)
    (hext : ∀ v, Cedarx.InstrSem.extCall eop [v] = call cf [v])
    (har : Cedarx.InstrSem.extArity eop = 1)
    (sem : IPAddr → Bool)
    (hcall : ∀ ip, call cf [.ext (.ipaddr ip)] = .ok (.prim (.bool (sem ip))))
    (f : Bool × Std.U8 × Std.U64 × Std.U64 → Std.Result Bool)
    (hf : ∀ ip t, fieldsL t = ipFields ip → f t ⦃ r => r = sem ip ⦄)
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp =
        val1Step st rq p.lits wk stack refs fields pc sp mem.TAG_IP (fun s o => do
          let t ← mem.ip_fields s o
          let b ← f t
          let c1 ← exec.cbool b
          ok (core.result.Result.Ok c1)))
    (heff : prog.effect op = ok (1#u32, 1#u32)) :
    StepSim (.ext eop) op := by
  have key := stepSim_val1 (.ext eop) op mem.TAG_IP (by rw [toU8_TAG_IP]; decide)
    (by rw [toU8_TAG_IP]; decide) _ @hstep heff
  intro E EI env0 la s0 p st0 rq0 wk0 stack refs fields vars ents pc sp hW henv hop' hwf hrel hnf
  refine key ?_ ?_ EI env0 la s0 p st0 rq0 wk0 stack refs fields vars ents pc sp hW henv hop' hwf hrel
    hnf
  · intro env s v rest st rq li wk x o hs hvt hm ho
    obtain ⟨ip, rfl⟩ := valTag_ip (by rw [hvt, toU8_TAG_IP])
    refine ⟨.ok (.prim (.bool (sem ip))), ?_, ip_test st rq li wk x o ip hm ho f _ (hf ip)⟩
    have hp : Cedarx.InstrSem.popN 1 s.stack = some ([.ext (.ipaddr ip)], rest) := by
      simp [Cedarx.InstrSem.popN, hs]
    simp only [Cedarx.InstrSem.exec1, har, hp]
    rw [hext, hcall]
  · intro env s v rest hs hvt
    rw [toU8_TAG_IP] at hvt
    have hp : Cedarx.InstrSem.popN 1 s.stack = some ([v], rest) := by
      simp [Cedarx.InstrSem.popN, hs]
    simp only [Cedarx.InstrSem.exec1, har, hp, hext, call_ip_err hvt hcf]
    rfl

theorem stepSim_isIpv4 : StepSim (.ext .isIpv4) .IpV4 := by
  refine stepSim_ip1 .isIpv4 .IpV4 .isIpv4 (.inl rfl) (fun _ => rfl) rfl (fun ip => ip.isV4)
    (fun ip => rfl)
    (fun t => ok (¬ t.1)) ?_ ?_ rfl
  · intro ip t ht
    have := congrArg Prod.fst ht
    simp only [fieldsL] at this
    simp only [WP.spec_ok, this]
    cases ip <;> rfl
  · intro E EI p st rq wk stack refs fields vars ents pc sp hop
    simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
      Std.bind_assoc]
    rfl

theorem stepSim_isIpv6 : StepSim (.ext .isIpv6) .IpV6 := by
  refine stepSim_ip1 .isIpv6 .IpV6 .isIpv6 (.inr (.inl rfl)) (fun _ => rfl) rfl (fun ip => ip.isV6)
    (fun ip => rfl)
    (fun t => ok t.1) ?_ ?_ rfl
  · intro ip t ht
    have := congrArg Prod.fst ht
    simp only [fieldsL] at this
    simp only [WP.spec_ok, this]
    cases ip <;> rfl
  · intro E EI p st rq wk stack refs fields vars ents pc sp hop
    simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
      Std.bind_assoc]
    rfl

theorem stepSim_isLoopback : StepSim (.ext .isLoopback) .IpLoopback := by
  refine stepSim_ip1 .isLoopback .IpLoopback .isLoopback (.inr (.inr (.inl rfl))) (fun _ => rfl) rfl
    (fun ip => ip.isLoopback)
    (fun ip => rfl) ext.ip_is_loopback (fun ip t ht => ip_is_loopback_corr t ip ht) ?_ rfl
  intro E EI p st rq wk stack refs fields vars ents pc sp hop
  simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
    Std.bind_assoc]
  rfl

theorem stepSim_isMulticast : StepSim (.ext .isMulticast) .IpMulticast := by
  refine stepSim_ip1 .isMulticast .IpMulticast .isMulticast (.inr (.inr (.inr rfl))) (fun _ => rfl) rfl
    (fun ip => ip.isMulticast)
    (fun ip => rfl) ext.ip_is_multicast (fun ip t ht => ip_is_multicast_corr t ip ht) ?_ rfl
  intro E EI p st rq wk stack refs fields vars ents pc sp hop
  simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
    Std.bind_assoc]
  rfl

end CedarxProofs
