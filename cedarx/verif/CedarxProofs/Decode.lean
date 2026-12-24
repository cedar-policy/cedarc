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

import CedarxProofs.DecodeLits
import CedarxProofs.DecodeInstr
import CedarxProofs.Final
import CedarcSpec.Thm.Compiler.CompileRun
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.OptPassesBytecode

/-!
# The kernel decoder on the encoded compiled policy set

`DecodeInstr.decode_program_enc` takes two hypotheses, `MkRecHyp` (the literal-arena side of
`mkrec_`) and `RefOk` (literal indices are in the table). This file proves both and combines
the result with `DecodeLits` (the seeded literal arena) and `Policy.lean`:

* `mkRecHyp`: `rd_mkrec` on the operands `optStrs` writes for `.mkRecord ks`. Its termination
  needs a bound on the arena that `rd_mkrec_term` (DecodeLits) does not give for large
  inputs: the arena grows by at most the operand bytes of the instruction (`rd_mkrec_room`,
  from `push_keys_loop_room` and `ksum_le`), so the decode loop keeps `lits.length ≤ pos`.
* `compile_litKind`: every `pushStr l`/`pushUid l`/`pushIp l` of a compiled program names a
  literal `c.lits[l]` of the same kind (`LitKind`), so `RefOk` holds (`compile_refOk`).
  `assemble_litKind` is the same for an assembled program (`asmX_litKind`, by induction on
  the structured code).
* `decode_correct`: decoding the bytes of `encodeProgram` of a compiled program returns a
  program that is `WfP`, pairs with `c` (`ProgSim`), holds every literal of `c.lits` at its
  table address in every memory whose literal segment is `rp.lits` (`LitsEnv`).
* `ReqEnvR`, `envR_of`: `EnvR` is that literal part and the request part.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace CedarxProofs.Decode

open CedarxProofs
open CedarxProofs.DecodeLits

/-! ### `rd_mkrec` grows the arena by at most its operand bytes -/

/-- The bytes `push_keys` appends for the keys `l`: a tag, a length and the key bytes each. -/
def ksum (l : List Key) : Nat := (l.map (fun x => 5 + x.2.1.val)).sum

theorem ksum_cons (x : Key) (l : List Key) : ksum (x :: l) = 5 + x.2.1.val + ksum l := by
  simp [ksum]

theorem push_bytes_room (dst src : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (hr : o.val + n.val ≤ src.length) (h : dst.val.length + n.val ≤ Usize.max) :
    decode.push_bytes dst src o n ⦃ r => r.val.length = dst.val.length + n.val ⦄ := by
  apply WP.spec_mono (DecodeInstr.push_bytes_spec dst src o n hr h)
  intro r hr'
  rw [hr']
  simp only [List.length_append, List.length_take, List.length_drop]
  simp only [alloc.vec.Vec.length] at hr
  omega

theorem push_keys_loop_room (b : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Key)
    (hk : ∀ x ∈ keys.val, InR b x) :
    ∀ lits v v1 j, j.val ≤ keys.val.length → v.val.length = j.val → v1.val.length = j.val →
    lits.val.length + ksum (keys.val.drop j.val) ≤ Usize.max →
    decode.push_keys_loop b keys lits v v1 j ⦃ r =>
      r.1.val.length = lits.val.length + ksum (keys.val.drop j.val) ⦄ := by
  intro lits v v1 j hj hv hv1 hl
  rw [decode.push_keys_loop.eq_1]
  split
  · rename_i hlt
    have hj' : j.val < keys.val.length := by scalar_tac
    have hdrop := List.drop_eq_getElem_cons hj'
    have hin := hk _ (List.getElem_mem hj')
    rw [idx_some (List.getElem?_eq_getElem hj'), bind_ok]
    revert hdrop hin
    generalize keys.val[j.val] = x
    rintro hdrop hin
    obtain ⟨o, len, i1⟩ := x
    simp only [InR] at hin
    have hc : ksum (keys.val.drop j.val) = 5 + len.val + ksum (keys.val.drop (j.val + 1)) := by
      rw [hdrop, ksum_cons]
    simp only [uncurry_apply_pair]
    obtain ⟨i2, hi2, _⟩ := of_spec seg_lits_spec
    rw [hi2, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨l1, hl1, hl1'⟩ := push_ex lits mem.TAG_STR (by show lits.val.length < Usize.max; omega)
    rw [hl1, bind_ok]
    obtain ⟨l2, hl2, xs, hl2', hxs⟩ := of_spec (push_u32_spec l1 (UScalar.cast .U32
      (len &&& 4294967295#usize)) (by show l1.val.length + 4 ≤ Usize.max; rw [hl1']; simp; omega))
    have hxl : xs.length = 4 := by have := congrArg List.length hxs; simpa [le32] using this
    rw [hl2, bind_ok]
    obtain ⟨l3, hl3, hl3'⟩ := of_spec (push_bytes_room l2 b o len hin
      (by rw [hl2', hl1']; simp; omega))
    rw [hl3, bind_ok]
    obtain ⟨v2, hv2, hv2'⟩ := push_ex v (i2 ||| UScalar.cast .U32 (alloc.vec.Vec.len lits &&&
      1073741823#usize)) (by show v.val.length < Usize.max; have := keys.property; scalar_tac)
    obtain ⟨v3, hv3, hv3'⟩ := push_ex v1 i1 (by show v1.val.length < Usize.max; have := keys.property; scalar_tac)
    obtain ⟨j1, hj1, hj1'⟩ := add1_ex j (by have := keys.property; scalar_tac)
    rw [hv2, bind_ok, hv3, bind_ok, hj1, bind_ok]
    have hl3e : l3.val.length = lits.val.length + 5 + len.val := by
      rw [hl3', hl2', hl1']; simp; omega
    apply WP.spec_mono (push_keys_loop_room b keys hk l3 v2 v3 j1 (by omega)
      (by rw [hv2']; simp; omega) (by rw [hv3']; simp; omega) (by rw [hj1']; omega))
    intro r hr
    rw [hr, hl3e, hj1', hc]; omega
  · rename_i hge
    have : keys.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, ksum]
termination_by _lits _v _v1 j => keys.val.length - j.val
decreasing_by scalar_tac

theorem length_optKeyBytes_some (s : String) :
    (optKeyBytes (some s)).length = 5 + (utf8 s).length := by
  simp [optKeyBytes, le32_length]; omega

/-- The keys `rd_keys` read take at most the bytes of their operands. -/
theorem ksum_le {b : alloc.vec.Vec Std.U8} {opts : List (Option String)} {keys : List Key}
    (hI : KeysInv b opts keys opts.length) : ksum keys ≤ (opts.flatMap optKeyBytes).length := by
  let w : Nat → Nat := fun j => (optKeyBytes (opts[j]?.getD none)).length
  have hw : ∀ x ∈ keys, 5 + x.2.1.val = w x.2.2.val := by
    intro x hx
    obtain ⟨hin, _, s, hs, hkb⟩ := hI.good x hx
    simp only [w, hs, Option.getD_some]
    rw [length_optKeyBytes_some, ← hkb]
    simp only [kb]
    rw [vbytes_len hin]
  have hsum : ksum keys = ((keys.map (fun x => x.2.2.val)).map w).sum := by
    simp only [ksum, List.map_map]
    congr 1
    exact List.map_congr_left (fun x hx => hw x hx)
  have hnd : (keys.map (fun x => x.2.2.val)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hI.dist.imp_of_mem (fun {x y} hx hy hne he => hne ?_)
    obtain ⟨_, _, s, hs, hkb⟩ := hI.good x hx
    obtain ⟨_, _, t, ht, hkt⟩ := hI.good y hy
    rw [he, ht] at hs
    simp only [Option.some.injEq] at hs
    rw [hkb, hkt, hs]
  have hsub : keys.map (fun x => x.2.2.val) ⊆ List.range opts.length := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (hI.good x hx).2.1
  obtain ⟨l', hperm, hsl⟩ := hnd.subperm hsub
  have hrange : (List.range opts.length).map w = opts.map (fun o => (optKeyBytes o).length) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, w]
    simp at h2
    rw [List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hsum, ← (hperm.map w).sum_eq, List.length_flatMap]
  calc (l'.map w).sum ≤ ((List.range opts.length).map w).sum :=
        (hsl.map w).sum_le_sum (fun _ _ => Nat.zero_le _)
    _ = _ := by rw [hrange]

/-! ### `MkRecHyp` -/

/-- The bytes of `optL`: the flag and `str` of each optional key. -/
theorem optL_bytes : ∀ {c c' : ByteArray} {opts : List (Option String)},
    DecodeInstr.optL c opts = .ok c' →
    c'.data.toList = c.data.toList ++ opts.flatMap optKeyBytes ∧
      ∀ s, some s ∈ opts → (utf8 s).length < 2^32
  | c, c', [], h => by cases h; simp
  | c, c', none :: opts, h => by
    obtain ⟨h1, h2⟩ := optL_bytes (opts := opts) h
    refine ⟨?_, fun s hs => h2 s (by simpa using hs)⟩
    rw [h1, show (pushU8 c 0).data.toList = c.data.toList ++ [0] from push_toList c 0]
    simp [optKeyBytes]
  | c, c', some s :: opts, h => by
    obtain ⟨c1, hc1, hr⟩ := DecodeInstr.except_bind_ok h
    obtain ⟨hlt, rfl⟩ := DecodeInstr.str_ok hc1
    obtain ⟨h1, h2⟩ := optL_bytes hr
    refine ⟨?_, fun t ht => ?_⟩
    · rw [h1, pushBytes_toList, pushU32_toList,
        show (pushU8 c 1).data.toList = c.data.toList ++ [1] from push_toList c 1]
      simp only [optKeyBytes, List.flatMap_cons, utf8]
      simp
    · rcases List.mem_cons.mp ht with he | ht
      · simp only [Option.some.injEq] at he; subst he; rw [utf8_length]; exact hlt
      · exact h2 t ht

/-- `rd_mkrec` returns on the operands of `.mkRecord ks` when the arena has room for the
    operand bytes; on success it ends at the end of the operands and grows the arena by at
    most the operand bytes. -/
theorem rd_mkrec_room {b b' : ByteArray} {ks : List Attr}
    (henc : (wire% optStrs) b (keepFirst [] ks) = .ok b') {v : alloc.vec.Vec Std.U8}
    (h : DecodeInstr.Pre b' v) (pos : Std.Usize) (hp : pos.val = b.size)
    (lits : alloc.vec.Vec Std.U8) (hroom : lits.val.length + (b'.size - b.size) ≤ Usize.max) :
    decode.rd_mkrec v pos lits ⦃ x => ∀ mk p, x.1 = .Ok (mk, p) → p.val = b'.size ∧
      x.2.val.length ≤ lits.val.length + (b'.size - b.size) ⦄ := by
  set opts := keepFirst [] ks with hopts
  have hol : opts.length = ks.length := length_keepFirst [] ks
  have henc' := henc
  rw [DecodeInstr.optStrs_eq] at henc'
  obtain ⟨b1, hb1, hr⟩ := DecodeInstr.except_bind_ok henc'
  obtain ⟨hlt, rfl⟩ := DecodeInstr.u32_ok hb1
  rw [hol] at hlt
  obtain ⟨hbytes, hs32'⟩ := optL_bytes hr
  obtain ⟨R, hR⟩ := h
  have hb : (v.val.map toU8).drop pos.val =
      le32 ks.length.toUInt32 ++ (opts.flatMap optKeyBytes ++ R) := by
    rw [← hR, hbytes, pushU32_toList, hp, size_eq_length b, hol]; simp
  have hsize : b'.size = b.size + 4 + (opts.flatMap optKeyBytes).length := by
    rw [size_eq_length b', hbytes, pushU32_toList, size_eq_length b]; simp [le32_length]; omega
  unfold decode.rd_mkrec
  obtain ⟨r0, hr0, _⟩ := of_spec (rd_count_term v pos)
  rw [hr0, bind_ok]
  cases r0 with
  | Err e => qgoal; simp
  | Ok v0 =>
    obtain ⟨k, p0⟩ := v0
    qgoal
    obtain ⟨_, hk, hp0⟩ := rd_count_ok hr0
    rw [readU32_of_drop hb, toUInt32_toNat_of_lt hlt] at hk
    obtain ⟨r1, hr1, hp1⟩ := of_spec (DecodeInstr.rd_keys_loop_enc v opts [] _ b'
      (alloc.vec.Vec.new Key) p0 0#usize k hr ⟨R, hR⟩ (by rw [hp0, size_pushU32, hp])
      (by simp [hk, hol]) (by simp) (by rw [hk]; exact hlt)
      (by simpa using (DecodeInstr.keepFirst_nodup [] ks).1) (by simp [DecodeInstr.presentFrom]))
    rw [show decode.rd_keys v p0 k = decode.rd_keys_loop v k (alloc.vec.Vec.new Key) p0 0#usize
      from rfl, hr1, bind_ok]
    cases r1 with
    | Err e => qgoal; simp
    | Ok v1 =>
      obtain ⟨keys, p1⟩ := v1
      qgoal
      have hp1' := (hp1 keys p1 rfl).2
      have hB0 : (v.val.map toU8).drop p0.val =
          (opts.drop (0#usize : Std.Usize).val).flatMap optKeyBytes ++ R := by
        have := drop_add_of hb
        rw [hp0]; simpa [le32_length] using this
      have hI0 : KeysInv v opts (alloc.vec.Vec.new Key).val (0#usize : Std.Usize).val :=
        ⟨by simp, by simp, fun j hj => by simp at hj, by simp⟩
      obtain ⟨hI, _⟩ := rd_keys_loop_ok v k opts R (by rw [hk, hol]) (by rw [hk]; exact hlt)
        hs32' _ _ _ _ hr1 keys p1 rfl hI0 (by simp) hB0
      have hin : ∀ x ∈ keys.val, InR v x := fun x hx => (hI.good x hx).1
      have h1p : (keys.val.take (1#usize : Std.Usize).val).Pairwise
          (fun x y => kb v x < kb v y) := by
        rw [show (1#usize : Std.Usize).val = 1 from rfl]
        rcases keys.val with _ | ⟨x, t⟩
        · simp
        · simp
      obtain ⟨keys1, hks1, _⟩ := of_spec (sort_keys_loop_term v keys 1#usize)
      obtain ⟨hperm, _⟩ := sort_keys_loop_ok v keys 1#usize keys1 hks1 hin hI.dist h1p
      have hin1 : ∀ x ∈ keys1.val, InR v x := fun x hx => hin x (hperm.mem_iff.mp hx)
      have hsum : ksum keys1.val ≤ (opts.flatMap optKeyBytes).length := by
        have : ksum keys1.val = ksum keys.val := by
          simp only [ksum]; exact (hperm.map _).sum_eq
        rw [this]; exact ksum_le hI
      rw [show decode.sort_keys v keys = decode.sort_keys_loop v keys 1#usize from rfl, hks1,
        bind_ok]
      simp only [lift, bind_ok]
      unfold decode.push_keys
      obtain ⟨r2, hr2, hr2'⟩ := of_spec (push_keys_loop_room v keys1 hin1 lits
        (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U32) 0#usize (by simp) (by simp)
        (by simp) (by rw [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero]; omega))
      rw [hr2, bind_ok]
      obtain ⟨l, x, y⟩ := r2
      rw [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] at hr2'
      simp only at hr2'
      simp
      exact ⟨hp1', by omega⟩

/-- `MkRecHyp` (DecodeInstr.lean) holds. -/
theorem mkRecHyp : DecodeInstr.MkRecHyp := by
  intro b b' ks henc v h pos hp lits hroom
  obtain ⟨⟨r, lits'⟩, hx, hpost⟩ := of_spec (rd_mkrec_room henc h pos hp lits hroom)
  rw [hx]
  simp only [WP.spec_ok]
  intro m q hq
  subst hq
  obtain ⟨hq, hlen⟩ := hpost m q rfl
  -- the operand bytes, for `rd_mkrec_ok`
  set opts := keepFirst [] ks with hopts
  have hol : opts.length = ks.length := length_keepFirst [] ks
  have henc' := henc
  rw [DecodeInstr.optStrs_eq] at henc'
  obtain ⟨b1, hb1, hr⟩ := DecodeInstr.except_bind_ok henc'
  obtain ⟨hlt, rfl⟩ := DecodeInstr.u32_ok hb1
  rw [hol] at hlt
  obtain ⟨hbytes, hs32'⟩ := optL_bytes hr
  obtain ⟨R, hR⟩ := h
  have hb : (v.val.map toU8).drop pos.val =
      le32 ks.length.toUInt32 ++ (opts.flatMap optKeyBytes ++ R) := by
    rw [← hR, hbytes, pushU32_toList, hp, size_eq_length b, hol]; simp
  have hs32 : ∀ s ∈ ks, (utf8 s).length < 2^32 := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨j0, _, hj0⟩ := keepFirst_cover ks j hj
    exact hs32' _ (List.mem_of_getElem? hj0)
  obtain ⟨⟨xs, hxs⟩, _, hli⟩ := rd_mkrec_ok ks R hb hlt hs32 hx
  exact ⟨hq, ⟨⟨xs, hxs.symm⟩, hlen⟩, fun li h1 h2 => hli li h1 h2⟩

/-! ### Literal indices of a compiled program -/

/-- `pushStr l`, `pushUid l` and `pushIp l` name a literal of the same kind in `lits`. -/
def LitKind (lits : Array Lit) : Instr → Prop
  | .pushStr l => ∃ s, lits[l]? = some (.str s)
  | .pushUid l => ∃ u, lits[l]? = some (.uid u)
  | .pushIp l => ∃ n, lits[l]? = some (.ip n)
  | .jmpAct _ tbl _ => ∀ e ∈ tbl, ∃ u, lits[e.1]? = some (.uid u)
  | _ => True

theorem LitKind.mono {l1 l2 : Array Lit} (h : l1.toList <+: l2.toList) {i : Instr}
    (hi : LitKind l1 i) : LitKind l2 i := by
  cases i <;> simp only [LitKind] at hi ⊢ <;>
    first
      | (obtain ⟨s, hs⟩ := hi; exact ⟨s, Cedarc.Compiler.lit_of_prefix hs h⟩)
      | (intro e he; obtain ⟨u, hu⟩ := hi e he; exact ⟨u, Cedarc.Compiler.lit_of_prefix hu h⟩)

open Cedar.Validation in
theorem compileListL_litKind :
    ∀ {xs : List Merged.MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : Compiler.SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base ctx lits' code,
        Cedarc.Compiler.compileAtL lits base x ctx = .ok (lits', code) → ∀ i ∈ code, LitKind lits' i) →
      Cedarc.Compiler.compileListL xs base lits ctx = .ok (bodies, base', lits') →
      ∀ i ∈ bodies.flatten, LitKind lits' i
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [Cedarc.Compiler.compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := Cedarc.Compiler.compileListL_cons_ok.1 h
    have p₂ := (Cedarc.Compiler.compileListL_state h₂).2.1
    intro i hi
    rw [List.flatten_cons, List.mem_append] at hi
    rcases hi with hi | hi
    · exact (hx x (by simp) _ _ _ _ _ h₁ i hi).mono p₂
    · exact compileListL_litKind (fun y hy => hx y (by simp [hy])) h₂ i hi

theorem extOps_litKind {lits : Array Lit} {xfn : ExtFun} {n : Nat} {ops : List Instr}
    (h : Cedarc.Compiler.extOps xfn n = some ops) : ∀ i ∈ ops, LitKind lits i := by
  cases xfn <;> simp only [Cedarc.Compiler.extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [LitKind]

section
open Cedar.Validation

mutual

theorem compileAtL_litKind :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : Compiler.SCtx} {lits' : Array Lit}
      {code : List Instr},
      Cedarc.Compiler.compileAtL lits base m ctx = .ok (lits', code) → ∀ i ∈ code, LitKind lits' i
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [Cedarc.Compiler.compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [LitKind]
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [Cedarc.Compiler.compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [LitKind]
    | none =>
    cases hl : Compiler.lookupS ctx (Merged.MTypedExpr.untyped m) with
    | some k =>
      rw [Cedarc.Compiler.compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [LitKind]
    | none =>
      rw [Cedarc.Compiler.compileAtL_miss hd hf hl] at h
      exact bindThenL_litKind (fun s hs => Compiler.leftPath_lt (Cedarc.Compiler.candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

/-- The jumping code of a condition (`condAtL`), with any jump target, holds literals of their
    kind: it is value code and jumps. -/
theorem condAtL_litKind :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : Compiler.SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Compiler.Slot},
      Cedarc.Compiler.condAtL lits base m ctx on = .ok (lits', code) →
        ∀ l, ∀ i ∈ Compiler.fill l code, LitKind lits' i
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases Cedarc.Compiler.condAtL_and_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have p₂ := Cedarc.Compiler.condAtL_lits_prefix h₂
        intro l i hi
        have hfill : Compiler.fill l (if on then (Compiler.fill (base + ai.length + bi.length) ai).map
              .ins ++ bi else ai ++ bi) =
            Compiler.fill (if on then base + ai.length + bi.length else l) ai ++ Compiler.fill l bi := by
          cases on <;> simp [Cedarc.Compiler.fill_append, Cedarc.Compiler.fill_ins]
        rw [hfill, List.mem_append] at hi
        rcases hi with hi | hi
        · exact (condAtL_litKind h₁ _ i hi).mono p₂
        · exact condAtL_litKind h₂ l i hi
      · intro l i hi
        rw [Cedarc.Compiler.fill_condLeaf, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact compileAtL_litKind h₁ i hi
        · cases on <;> trivial
    | .or a b _, h =>
      rcases Cedarc.Compiler.condAtL_or_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have p₂ := Cedarc.Compiler.condAtL_lits_prefix h₂
        intro l i hi
        have hfill : Compiler.fill l (if on then ai ++ bi else
              (Compiler.fill (base + ai.length + bi.length) ai).map .ins ++ bi) =
            Compiler.fill (if on then l else base + ai.length + bi.length) ai ++ Compiler.fill l bi := by
          cases on <;> simp [Cedarc.Compiler.fill_append, Cedarc.Compiler.fill_ins]
        rw [hfill, List.mem_append] at hi
        rcases hi with hi | hi
        · exact (condAtL_litKind h₁ _ i hi).mono p₂
        · exact condAtL_litKind h₂ l i hi
      · intro l i hi
        rw [Cedarc.Compiler.fill_condLeaf, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact compileAtL_litKind h₁ i hi
        · cases on <;> trivial
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨mi, h₁, rfl⟩ := (Cedarc.Compiler.condAtL_leaf_ok
        (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      intro l i hi
      rw [Cedarc.Compiler.fill_condLeaf, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_litKind h₁ i hi
      · cases on <;> trivial
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

theorem bindThenL_litKind :
    ∀ {cs : List Merged.MTypedExpr} {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat}
      {ctx : Compiler.SCtx} {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      Cedarc.Compiler.bindThenL cs lits base m ctx = .ok (lits', code) → ∀ i ∈ code, LitKind lits' i
  | [], m, lits, base, ctx, lits', code, _, h => by
    rw [Cedarc.Compiler.bindThenL_nil] at h
    exact nodeL_litKind h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h => by
    obtain ⟨_, _, h₁, _, h₂, rfl⟩ := Cedarc.Compiler.bindThenL_cons_ok.1 h
    have p₂ := Cedarc.Compiler.bindThenL_lits_prefix (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact (compileAtL_litKind h₁ i hi).mono p₂
    · exact bindThenL_litKind (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂ i hi
    · trivial
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

theorem nodeL_litKind :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : Compiler.SCtx} {lits' : Array Lit}
      {code : List Instr},
      Cedarc.Compiler.nodeL lits base m ctx = .ok (lits', code) → ∀ i ∈ code, LitKind lits' i
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [LitKind]
    | .lit (.int _) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [LitKind]
    | .lit (.string s) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_singleton, forall_eq, LitKind]
      exact ⟨s, (Cedarc.Compiler.internLitL_spec rfl).1⟩
    | .lit (.entityUID u) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_singleton, forall_eq, LitKind]
      exact ⟨u, (Cedarc.Compiler.internLitL_spec rfl).1⟩
    | .var _ _, h =>
      rw [Cedarc.Compiler.nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [LitKind]
    | .ite a b d _, h =>
      rcases Cedarc.Compiler.nodeL_ite_ok.1 h with ⟨-, h₁⟩ | ⟨-, -, h₁⟩ |
        ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · exact compileAtL_litKind h₁
      · exact compileAtL_litKind h₁
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      have p₃ := Cedarc.Compiler.compileAtL_lits_prefix h₃
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | hi
      · exact ((condAtL_litKind h₁ _ i hi).mono p₂).mono p₃
      · exact (compileAtL_litKind h₂ i hi).mono p₃
      · trivial
      · exact compileAtL_litKind h₃ i hi
    | .and a b _, h =>
      rcases Cedarc.Compiler.nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact compileAtL_litKind h₂
      · exact compileAtL_litKind h₁
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | rfl
      · exact (condAtL_litKind h₁ _ i hi).mono p₂
      · exact compileAtL_litKind h₂ i hi
      · trivial
      · trivial
    | .or a b _, h =>
      rcases Cedarc.Compiler.nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ |
        ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact compileAtL_litKind h₂
      · exact compileAtL_litKind h₁
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | rfl
      · exact (condAtL_litKind h₁ _ i hi).mono p₂
      · exact compileAtL_litKind h₂ i hi
      · trivial
      · trivial
    | .unaryApp op e _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_unaryApp_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_litKind h₁ i hi
      · cases op <;> simp [Cedarc.Compiler.unaryOp, LitKind]
    | .binaryApp op a b _, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := Cedarc.Compiler.nodeL_binaryApp_ok.1 h
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | hi) | rfl
      · exact (compileAtL_litKind h₁ i hi).mono p₂
      · exact compileAtL_litKind h₂ i hi
      · cases op <;> simp [Cedarc.Compiler.binaryOp, LitKind]
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_getAttr_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_litKind h₁ i hi
      · trivial
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_hasAttr_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_litKind h₁ i hi
      · trivial
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_extHasAttr_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_litKind h₁ i hi
      · trivial
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := Cedarc.Compiler.nodeL_set_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileListL_litKind (fun x hx _ _ _ _ _ hc => compileAtL_litKind hc) h₁ i hi
      · trivial
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := Cedarc.Compiler.nodeL_record_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · refine compileListL_litKind (fun x hx _ _ _ _ _ hc => ?_) h₁ i hi
        obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact compileAtL_litKind hc
      · trivial
    | .call xfn args _, h =>
      cases hops : Cedarc.Compiler.extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (Cedarc.Compiler.nodeL_call_ext_ok hops).1 h
        intro i hi
        rw [List.mem_append] at hi
        rcases hi with hi | hi
        · exact compileListL_litKind (fun x hx _ _ _ _ _ hc => compileAtL_litKind hc) h₁ i hi
        · exact extOps_litKind hops i hi
      | none =>
        obtain ⟨s, ty', rfl⟩ := Cedarc.Compiler.nodeL_call_ctor_args hops h
        cases xfn <;> simp only [Cedarc.Compiler.extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_decimal_ok.1 h; simp [LitKind])
          | (obtain ⟨_, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_datetime_ok.1 h; simp [LitKind])
          | (obtain ⟨_, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_duration_ok.1 h; simp [LitKind])
          | (obtain ⟨ip, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_ip_ok.1 h
             simp only [List.mem_singleton, forall_eq, LitKind]
             exact ⟨ip, (Cedarc.Compiler.internLitL_spec rfl).1⟩)
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hp
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

end

/-- Every literal instruction of a compiled program names a literal of its kind. -/
theorem compile_litKind {m : Merged.MTypedExpr}
    {c : Compiled} (hc : compile m = .ok c) : ∀ i ∈ c.instrs.toList, LitKind c.lits i := by
  obtain ⟨lits', body, h, hi, hl⟩ := Cedarc.Compiler.compile_spec hc
  rw [hi, hl]
  intro i hm
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact compileAtL_litKind h i hm
  · trivial

/-- The literals of a table: every entry names a UID. -/
def TblKind (lits : Array Lit) (tbl : List (Nat × Nat)) : Prop :=
  ∀ e ∈ tbl, ∃ u, lits[e.1]? = some (.uid u)

theorem TblKind.mono {l1 l2 : Array Lit} (h : l1.toList <+: l2.toList) {tbl : List (Nat × Nat)}
    (ht : TblKind l1 tbl) : TblKind l2 tbl := fun e he => by
  obtain ⟨u, hu⟩ := ht e he; exact ⟨u, Cedarc.Compiler.lit_of_prefix hu h⟩

/-- The head `withHead` puts in front of a body names literals of their kinds. -/
theorem withHead_litKind {c : IR.Code} {lits : Array Lit} {tbl : List (Nat × Nat)} {d : Nat}
    {body : List Instr} (hb : ∀ i ∈ body, LitKind lits i) (ht : TblKind lits tbl) :
    ∀ i ∈ IR.withHead lits c tbl d body, LitKind lits i := by
  cases c
  case uidIn v us t e =>
    intro i hi
    simp only [IR.withHead, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact fun x hx => ht x (IR.mem_canonTbl hx)
    · exact hb i hi
  all_goals exact hb

/-- Every literal instruction the assembler writes names a literal of its kind, and so does
    every entry of the table of a body (`asmX`): the expressions are compiled by `compileAt`
    (`compileAtL_litKind`), and `actionEq` and `actionIn` intern the UIDs they push. -/
theorem asmX_litKind :
    ∀ (c : IR.Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      IR.asmX lits b c = .ok (lits', tbl, d, body) →
        (∀ i ∈ body, LitKind lits' i) ∧ TblKind lits' tbl
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨compileAtL_litKind (m := m) h₁, by simp [TblKind]⟩
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hl := (Cedarc.Compiler.internLitL_spec (lits' := (Cedarc.Compiler.internLitL lits (.uid uid)).1)
      (r := (Cedarc.Compiler.internLitL lits (.uid uid)).2) rfl).1
    refine ⟨?_, by simp [TblKind]⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · trivial
    · exact ⟨uid, hl⟩
    · trivial
  | .lit _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [IR.asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by simp [LitKind], by simp [TblKind]⟩
  | .seq x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hp := IR.asmX_lits_prefix y h₂
    obtain ⟨kx, tx⟩ := asmX_litKind x h₁
    obtain ⟨ky, ty⟩ := asmX_litKind y h₂
    refine ⟨?_, by simp [TblKind]⟩
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (withHead_litKind kx tx i hi).mono hp
    · exact withHead_litKind ky ty i hi
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    by_cases hj : (IR.headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hp := (IR.asmX_lits_prefix t h₁).trans (IR.asmX_lits_prefix e h₂)
      obtain ⟨kt, tt'⟩ := asmX_litKind t h₁
      obtain ⟨ke, te⟩ := asmX_litKind e h₂
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (hi | rfl) | hi
        · exact (withHead_litKind kt tt' i hi).mono (IR.asmX_lits_prefix e h₂)
        · trivial
        · exact ke i hi
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          exact LitKind.mono (i := .pushUid r) hp
            (IR.internUids_mem (lits' := (IR.internUids lits us).1) rfl hr)
        · exact te x hx
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hp := (IR.asmX_lits_prefix t h₁).trans (IR.asmX_lits_prefix e h₂)
      obtain ⟨kt, tt'⟩ := asmX_litKind t h₁
      obtain ⟨ke, te⟩ := asmX_litKind e h₂
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (hi | rfl) | hi
        · exact (withHead_litKind kt tt' i hi).mono (IR.asmX_lits_prefix e h₂)
        · trivial
        · exact withHead_litKind ke te i hi
      · intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact LitKind.mono (i := .pushUid r) hp
          (IR.internUids_mem (lits' := (IR.internUids lits us).1) rfl hr)
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, ci⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hp := IR.asmX_lits_prefix t h₂
    obtain ⟨kt, tt'⟩ := asmX_litKind t h₂
    refine ⟨?_, by simp [TblKind]⟩
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | rfl) | hi
    · exact (compileAtL_litKind (m := m) h₁ i hi).mono hp
    · trivial
    · exact withHead_litKind kt tt' i hi
  | .cond x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨kx, tx⟩ := asmX_litKind x h₁
    obtain ⟨ky, ty⟩ := asmX_litKind y h₂
    refine ⟨?_, by simp [TblKind]⟩
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with ((rfl | hi) | rfl) | hi
    · trivial
    · exact (withHead_litKind kx tx i hi).mono (IR.asmX_lits_prefix y h₂)
    · trivial
    · exact withHead_litKind ky ty i hi
  | .typeIs _ _ x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨kx, tx⟩ := asmX_litKind x h₁
    obtain ⟨ky, ty⟩ := asmX_litKind y h₂
    refine ⟨?_, by simp [TblKind]⟩
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((rfl | rfl | rfl) | hi) | rfl) | hi
    · trivial
    · trivial
    · trivial
    · exact (withHead_litKind kx tx i hi).mono (IR.asmX_lits_prefix y h₂)
    · trivial
    · exact withHead_litKind ky ty i hi
  | .handle x y, lits, b, lits', tbl, d, body, h => by
    simp only [IR.asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨kx, tx⟩ := asmX_litKind x h₁
    obtain ⟨ky, ty⟩ := asmX_litKind y h₂
    refine ⟨?_, by simp [TblKind]⟩
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    rcases hi with ((rfl | hi) | (rfl | rfl)) | hi
    · trivial
    · exact (withHead_litKind kx tx i hi).mono (IR.asmX_lits_prefix y h₂)
    · trivial
    · trivial
    · exact withHead_litKind ky ty i hi

/-- Every literal instruction the assembler writes names a literal of its kind. -/
theorem asm_litKind (c : IR.Code) {lits : Array Lit} {base : Nat} {lits' : Array Lit}
    {code : List Instr} (h : IR.asm lits base c = .ok (lits', code)) : ∀ i ∈ code, LitKind lits' i := by
  simp only [IR.asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨kb, kt⟩ := asmX_litKind c h₁
  exact withHead_litKind kb kt

/-- `resolveHints` changes only the hints of `getAttr`, which `LitKind` does not look at. -/
theorem resolveHints_litKind {ets : Cedar.Validation.EntitySchema} {cp : CompiledProg}
    (h : ∀ i ∈ cp.instrs.toList, LitKind cp.lits i) :
    ∀ i ∈ (Cedarc.resolveHints ets cp).instrs.toList, LitKind (Cedarc.resolveHints ets cp).lits i := by
  intro i hi
  simp only [Cedarc.resolveHints, Array.toList_map, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hk := h j hj
  unfold Cedarc.resolveHint
  split
  · simp [LitKind]
  · exact hk

/-- Every literal instruction of an assembled program names a literal of its kind. -/
theorem assemble_litKind {c : IR.Code} {nres : Nat} {cp : CompiledProg}
    (h : IR.assemble nres c = .ok cp) : ∀ i ∈ cp.instrs.toList, LitKind cp.lits i := by
  simp only [IR.assemble] at h
  obtain ⟨⟨lits, code⟩, h₁, h⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  simpa using asm_litKind c h₁

/-- The level 4 steps remap targets only, which `LitKind` does not look at. -/
theorem remapInstr_litKind {lits : Array Lit} {f : Nat → Nat} {i : Instr} (h : LitKind lits i) :
    LitKind lits (Steps.remapInstr f i) := by
  cases i <;> simp only [Steps.remapInstr] <;> try exact h
  case jmpAct v tbl d =>
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact h x hx

/-- Every instruction of the program `deleteAt` keeps is one of the program, remapped. -/
theorem deleteAt_litKind {del : Nat → Bool} {cp : CompiledProg}
    (h : ∀ i ∈ cp.instrs.toList, LitKind cp.lits i) :
    ∀ i ∈ (Steps.deleteAt del cp).instrs.toList, LitKind (Steps.deleteAt del cp).lits i := by
  intro i hi
  simp only [Steps.deleteAt, Steps.keptList, List.toList_toArray, List.mem_filterMap,
    List.mem_range] at hi
  obtain ⟨p, hp, hpi⟩ := hi
  split at hpi
  · cases hpi
    apply remapInstr_litKind
    apply h
    simp [Array.getD, hp]
  · cases hpi

/-- Every literal instruction of the program of `compileProg` names a literal of its kind. -/
theorem assembleProg_litKind {c : IR.Code} {nres : Nat} {cp : CompiledProg}
    (h : Cedarc.assembleProg nres c = .ok cp) : ∀ i ∈ cp.instrs.toList, LitKind cp.lits i := by
  obtain ⟨cp₀, ha, rfl⟩ := OptPasses.assembleProg_inv h
  exact deleteAt_litKind (assemble_litKind ha)

/-- `RefOk` (DecodeInstr.lean) holds for a program whose literal instructions name literals of
    their kind. -/
theorem refOk_of_litKind {c : Compiled} (hk : ∀ i ∈ c.instrs.toList, LitKind c.lits i) :
    ∀ i ∈ c.instrs.toList, DecodeInstr.RefOk (seedLits c.lits).2 i := by
  intro i hi
  have hk := hk i hi
  have hsz : (seedLits c.lits).2.size = c.lits.size := seedLits_size c.lits rfl
  cases i <;> simp only [DecodeInstr.RefOk, LitKind] at hk ⊢
  case jmpAct v tbl d =>
    intro e he
    obtain ⟨_, hs⟩ := hk e he
    rw [hsz]; exact (Array.getElem?_eq_some_iff.mp hs).1
  all_goals
    obtain ⟨_, hs⟩ := hk
    rw [hsz]; exact (Array.getElem?_eq_some_iff.mp hs).1

/-! ### The seeded arena: tag bytes -/

/-! ### Decoding the encoded program -/

/-- The literal part of `EnvR` (Step.lean): every literal `lits[l]` is held, as `OCorr`, at the
    table address `la[l]`. -/
def LitsEnv (m : Mem) (lits : Array Lit) (la : Array UInt32) : Prop :=
  ∀ (l : Nat) (lit : Lit), lits[l]? = some lit →
    ∃ a, la[l]? = some a ∧ OCorr m (Cedarx.Simulate.litValue lit) a

theorem toPacked_arena (c : Compiled) : (toPacked c).2 = (seedLits c.lits).1 := rfl

/-- The decoder inverts `encodeProgram` on a compiled program whose literal instructions name
    literals of their kind (`LitKind`; `compile_litKind`, `assemble_litKind`): if
    `decode_program` accepts the bytes of `encodeProgram b (toPacked c).1 (toPacked c).2` (at the
    position after `b`), it ends at the end of those bytes, and the program `rp` it returns is `WfP`, pairs with `c` (`ProgSim`) for
    the literal table `litAddrs (seedLits c.lits).2`, holds the literals of `c` at that table in
    every memory with literal segment `rp.lits` (`LitsEnv`). -/
theorem decode_correct (hplat : System.Platform.numBits = 64) {c : Compiled} (hk : ∀ i ∈ c.instrs.toList, LitKind c.lits i)
    {b b' : ByteArray}
    (henc : Wire.encodeProgram b (toPacked c).1 (toPacked c).2 = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : DecodeInstr.Pre b' v) (pos : Std.Usize)
    (hp : pos.val = b.size) :
    decode.decode_program v pos ⦃ r => ∀ rp q, r = .Ok (rp, q) →
      q.val = b'.size ∧ Heights.WfP rp ∧
      ProgSim c rp (DecodeInstr.litAddrs (seedLits c.lits).2) ∧
      (∀ st rq wk : alloc.vec.Vec Std.U8, LitsEnv (Mem.ofVecs st rq rp.lits wk) c.lits
        (DecodeInstr.litAddrs (seedLits c.lits).2)) ⦄ := by
  apply WP.spec_mono (DecodeInstr.decode_program_enc hplat mkRecHyp c (refOk_of_litKind hk) henc h
    pos hp)
  intro r H rp q hr
  obtain ⟨e1, hwf, hsim, hpre, hlen⟩ := H rp q hr
  rw [toPacked_arena] at hpre
  have hsz : (seedLits c.lits).1.data.size ≤ 2^30 := by
    obtain ⟨more, hmore⟩ := hpre
    have := congrArg List.length hmore
    simp only [List.length_append, List.length_map] at this
    have : rp.lits.length = rp.lits.val.length := rfl
    rw [size_eq_length]; omega
  refine ⟨e1, hwf, hsim, ?_⟩
  intro st rq wk l lit hl
  obtain ⟨more, hmore⟩ := hpre
  have hli : (Mem.ofVecs st rq rp.lits wk).li.data.toList =
      (seedLits c.lits).1.data.data.toList ++ more := by
    show (toBytes rp.lits).data.toList = _
    rw [toBytes_toList]; exact hmore.symm
  obtain ⟨r, hr, -, hoc⟩ := seedLits_ocorr c.lits (arena := (seedLits c.lits).1)
    (refs := (seedLits c.lits).2) rfl hsz hli hl
  refine ⟨litAddr r, ?_, hoc⟩
  rw [DecodeInstr.litAddrs, Array.getElem?_map, hr]
  rfl

/-! ### The request part of `EnvR` -/

/-- The request part of `EnvR` (Step.lean): the four request variables are held at the
    addresses of `vars`, and the context is `Canonical`. -/
structure ReqEnvR (m : Mem) (req : Request) (vars : exec.Vars) : Prop where
  principal : OCorr m (.prim (.entityUID req.principal)) (toU32 vars.principal)
  action : OCorr m (.prim (.entityUID req.action)) (toU32 vars.action)
  resource : OCorr m (.prim (.entityUID req.resource)) (toU32 vars.resource)
  context : OCorr m (Cedarx.InstrSem.erase (.record req.context))
    (toU32 vars.context)
  ctxCanon : Canonical (Cedarx.InstrSem.erase (.record req.context))

/-- `EnvR` is its literal part and its request part. -/
theorem envR_of {E : Type} {m : Mem} {c : Compiled} {req : Request} {es : Entities}
    {la : Array UInt32} {EI : exec.Entities E} {vars : exec.Vars} {ents : E}
    (hl : LitsEnv m c.lits la) (hr : ReqEnvR m req vars) :
    EnvR m (InstrSem.Env.of c req es) la EI vars ents :=
  ⟨hl, hr.principal, hr.action, hr.resource, hr.context, hr.ctxCanon⟩

/-! ### `exec_correct` from `WfP` -/

end CedarxProofs.Decode
