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

import CedarxProofs.Authz

/-!
# The kernel's run of several full programs

`authz.is_authorized_many` (`kernel/src/authz.rs`) runs `authz.is_authorized` on each program
of a `Parts` instance, in order, and appends the vectors of program `i`, with their indices
offset by the number of policies of the programs before it, to the three output vectors. This
file proves that the output is what `is_authorized` returns on the concatenation of the policy
lists (`Authz.RunPost` of `pss.flatten`), given that each program, run alone, gives `RunPost` of
its own list (`PartRun`).

* `push_off_spec`, `push_off_err_spec`: the vector after is the one before followed by the
  source, offset (`sh`, `shE`).
* `filter_sat_append`, `filterMap_err_append`: the indices of `Q ++ ps` that are satisfied
  (or erroring) are those of `Q` followed by those of `ps`, offset by `Q.length`.
* `run_part_spec`: one program.
* `is_authorized_many_run`: the whole loop, `ManyPost pss.flatten`.
* `authzPost_of_many`, `orderedPost_of_many`: `ManyPost` read as Cedar's response, through
  `Authz.authzPost_of_run` and `Authz.orderedPost_of_run`.

`CorrectOnBytes`'s per-artifact hypotheses give `PartRun` (`CorrectOnBytesMany.lean`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedar.Spec Cedar.Data

namespace CedarxProofs.Many

open CedarxProofs.Authz (satWith errOf idxs RunPost AuthzOut AuthzPost OrderedPost)

/-- What `Parts::part` returns: the full program, the links, the index of the links and the
    effect bytes of one policy set. -/
abbrev Part := prog.Program × links.KLinks × links.KLinkIndex × alloc.vec.Vec Std.U8

/-- What `is_authorized_many` (and `run_part`, with a `Usize` result) returns: the result, the
    scratch vectors of `is_authorized` (`wk`, `stack`, `refs`, `fields`, `res`, `tres`), the
    scratch vectors of one program (`pp`, `pf`, `pe`) and the three result vectors. -/
abbrev ManyOutOf (T : Type) := core.result.Result T exec.VmFailure ×
  alloc.vec.Vec Std.U8 × alloc.vec.Vec prog.Cell × alloc.vec.Vec Std.U32 ×
  alloc.vec.Vec (Std.U32 × Std.U32) × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
  alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × prog.CedarError) ×
  alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × prog.CedarError)

abbrev ManyOut := ManyOutOf Bool

/-- The output of `is_authorized_many` without the scratch vectors of one program, in the
    shape of the output of `is_authorized`. -/
def toAuthzOut : ManyOut → AuthzOut
  | (r, wk, stack, refs, fields, res, tres, _, _, _, P, F, Er) =>
    (r, wk, stack, refs, fields, res, tres, P, F, Er)

/-- The postcondition of `is_authorized_many`: `RunPost` of the concatenated list `ps`. -/
def ManyPost (ps : List Policy) (req : Request) (es : Entities) (out : ManyOut) : Prop :=
  RunPost ps req es (toAuthzOut out)

/-- `k + o` as a `U32` index. -/
def sh (o : Nat) (k : Std.U32) : Std.U32 := ⟨BitVec.ofNat 32 (o + k.val)⟩

/-- `sh` on the index of an erroring policy. -/
def shE (o : Nat) (x : Std.U32 × prog.CedarError) : Std.U32 × prog.CedarError := (sh o x.1, x.2)

theorem sh_val {o : Nat} {k : Std.U32} (h : o + k.val < 2^32) : (sh o k).val = o + k.val :=
  Authz.u32_val_ofNat _ h

/-! ### `push_off` and `push_off_err` -/

theorem push_off_loop_spec (src : alloc.vec.Vec Std.U32) (off : Std.U32) (n : Std.Usize)
    (hn : n.val = src.length) (hb : ∀ k ∈ src.val, off.val + k.val ≤ U32.max) :
    ∀ (m : Nat) (j : Std.Usize) (dst : alloc.vec.Vec Std.U32), n.val - j.val ≤ m →
      j.val ≤ n.val → dst.length + (n.val - j.val) ≤ U32.max →
      authz.push_off_loop src off dst n j ⦃ r =>
        r.val = dst.val ++ (src.val.drop j.val).map (sh off.val) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro j dst hm hj _
    rw [authz.push_off_loop]
    have : ¬ (j < n) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  | succ m ih =>
    intro j dst hm hj hl
    rw [authz.push_off_loop]
    by_cases hlt : j < n
    swap
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    simp only [hlt, ↓reduceIte]
    have hjl : j.val < src.val.length := by scalar_tac
    have hbk := hb src.val[j.val] (List.getElem_mem hjl)
    step as ⟨k, hk⟩
    step as ⟨z, hz⟩
    step as ⟨dst1, hd1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (ih j1 dst1 (by scalar_tac) (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hd1, List.length_append] at hl ⊢; simp; scalar_tac))
    intro r hr
    rw [hr, hd1, List.drop_eq_getElem_cons hjl, hj1]
    subst hk
    have hzs : z = sh off.val src.val[j.val] := by
      apply UScalar.eq_of_val_eq; rw [sh_val (by scalar_tac)]; scalar_tac
    simp only [hzs, List.map_cons, List.append_assoc, List.singleton_append]

theorem push_off_spec (src : alloc.vec.Vec Std.U32) (off : Std.U32) (dst : alloc.vec.Vec Std.U32)
    (hb : ∀ k ∈ src.val, off.val + k.val ≤ U32.max) (hl : dst.length + src.length ≤ U32.max) :
    authz.push_off src off dst ⦃ r => r.val = dst.val ++ src.val.map (sh off.val) ⦄ := by
  unfold authz.push_off
  have h := push_off_loop_spec src off (alloc.vec.Vec.len src) (by simp) hb src.length 0#usize dst
    (by simp) (by simp) (by simpa using hl)
  simpa using h

theorem push_off_err_loop_spec (src : alloc.vec.Vec (Std.U32 × prog.CedarError)) (off : Std.U32)
    (n : Std.Usize) (hn : n.val = src.length) (hb : ∀ x ∈ src.val, off.val + x.1.val ≤ U32.max) :
    ∀ (m : Nat) (j : Std.Usize) (dst : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      n.val - j.val ≤ m → j.val ≤ n.val → dst.length + (n.val - j.val) ≤ U32.max →
      authz.push_off_err_loop src off dst n j ⦃ r =>
        r.val = dst.val ++ (src.val.drop j.val).map (shE off.val) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro j dst hm hj _
    rw [authz.push_off_err_loop]
    have : ¬ (j < n) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  | succ m ih =>
    intro j dst hm hj hl
    rw [authz.push_off_err_loop]
    by_cases hlt : j < n
    swap
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    simp only [hlt, ↓reduceIte]
    have hjl : j.val < src.val.length := by scalar_tac
    have hbk := hb src.val[j.val] (List.getElem_mem hjl)
    step as ⟨k, e, hx⟩
    rw [← hx] at hbk
    step as ⟨z, hz⟩
    step as ⟨dst1, hd1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (ih j1 dst1 (by scalar_tac) (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hd1, List.length_append] at hl ⊢; simp; scalar_tac))
    intro r hr
    rw [hr, hd1, List.drop_eq_getElem_cons hjl, hj1, ← hx]
    have hzs : z = sh off.val k := by
      apply UScalar.eq_of_val_eq; rw [sh_val (by simp at hbk; scalar_tac)]; scalar_tac
    simp [hzs, shE]

theorem push_off_err_spec (src : alloc.vec.Vec (Std.U32 × prog.CedarError)) (off : Std.U32)
    (dst : alloc.vec.Vec (Std.U32 × prog.CedarError))
    (hb : ∀ x ∈ src.val, off.val + x.1.val ≤ U32.max) (hl : dst.length + src.length ≤ U32.max) :
    authz.push_off_err src off dst ⦃ r => r.val = dst.val ++ src.val.map (shE off.val) ⦄ := by
  unfold authz.push_off_err
  have h := push_off_err_loop_spec src off (alloc.vec.Vec.len src) (by simp) hb src.length
    0#usize dst (by simp) (by simp) (by simpa using hl)
  simpa using h

/-! ### Indices of a concatenation -/

theorem length_idxs (i n : Nat) : (idxs i n).length = n - i := by simp [idxs]

theorem mem_idxs {n : Nat} (hn : n ≤ 2^32) {k : Std.U32} (hk : k ∈ idxs 0 n) : k.val < n := by
  have : k.val ∈ (idxs 0 n).map (·.val) := List.mem_map_of_mem hk
  rw [Authz.idxs_val hn] at this
  simpa using this

theorem idxs_split (a b : Nat) (h : a + b ≤ 2^32) :
    idxs 0 (a + b) = idxs 0 a ++ (idxs 0 b).map (sh a) := by
  unfold idxs
  simp only [Nat.sub_zero]
  rw [← List.range'_append (s := 0) (m := a) (n := b), List.map_append, Nat.zero_add]
  congr 1
  rw [Nat.one_mul, List.range'_eq_map_range, ← List.range_eq_range', List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  simp only [Function.comp, sh]
  congr 2
  rw [Authz.u32_val_ofNat k (by omega)]

theorem getElem!_append_left {A B : List Policy} {k : Nat} (h : k < A.length) :
    (A ++ B)[k]! = A[k]! := by
  rw [getElem!_pos (A ++ B) k (by simp; omega), getElem!_pos A k h, List.getElem_append_left h]

theorem getElem!_append_right {A B : List Policy} {k : Nat} (h : k < B.length) :
    (A ++ B)[A.length + k]! = B[k]! := by
  rw [getElem!_pos (A ++ B) (A.length + k) (by simp; omega), getElem!_pos B k h,
    List.getElem_append_right (by omega)]
  simp

theorem satWith_left {A B : List Policy} {req : Request} {es : Entities} {eff : Effect}
    {k : Std.U32} (h : k.val < A.length) : satWith (A ++ B) req es eff k = satWith A req es eff k := by
  simp only [satWith, getElem!_append_left h]

theorem satWith_right {A B : List Policy} {req : Request} {es : Entities} {eff : Effect}
    {k : Std.U32} (h : k.val < B.length) (hmax : A.length + B.length ≤ 2^32) :
    satWith (A ++ B) req es eff (sh A.length k) = satWith B req es eff k := by
  simp only [satWith, sh_val (show A.length + k.val < 2^32 by omega), getElem!_append_right h]

theorem errOf_left {A B : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    (h : k.val < A.length) : errOf (A ++ B) req es k = errOf A req es k := by
  simp only [errOf, getElem!_append_left h]

theorem errOf_right {A B : List Policy} {req : Request} {es : Entities} {k : Std.U32}
    (h : k.val < B.length) (hmax : A.length + B.length ≤ 2^32) :
    errOf (A ++ B) req es (sh A.length k) = (errOf B req es k).map (shE A.length) := by
  simp only [errOf, sh_val (show A.length + k.val < 2^32 by omega), getElem!_append_right h]
  split <;> rfl

/-- The satisfied policies of `Q ++ ps` with effect `eff`, as indices: those of `Q`, then those
    of `ps` offset by `Q.length`. -/
theorem filter_sat_append (Q ps : List Policy) (req : Request) (es : Entities) (eff : Effect)
    (hmax : Q.length + ps.length ≤ 2^32) :
    (idxs 0 (Q ++ ps).length).filter (satWith (Q ++ ps) req es eff) =
      (idxs 0 Q.length).filter (satWith Q req es eff) ++
        ((idxs 0 ps.length).filter (satWith ps req es eff)).map (sh Q.length) := by
  rw [List.length_append, idxs_split _ _ hmax, List.filter_append, List.filter_map]
  congr 1
  · apply List.filter_congr
    intro k hk
    exact satWith_left (mem_idxs (by omega) hk)
  · congr 1
    apply List.filter_congr
    intro k hk
    exact satWith_right (mem_idxs (by omega) hk) hmax

/-- The erroring policies of `Q ++ ps`, as indices: those of `Q`, then those of `ps` offset by
    `Q.length`. -/
theorem filterMap_err_append (Q ps : List Policy) (req : Request) (es : Entities)
    (hmax : Q.length + ps.length ≤ 2^32) :
    (idxs 0 (Q ++ ps).length).filterMap (errOf (Q ++ ps) req es) =
      (idxs 0 Q.length).filterMap (errOf Q req es) ++
        ((idxs 0 ps.length).filterMap (errOf ps req es)).map (shE Q.length) := by
  rw [List.length_append, idxs_split _ _ hmax, List.filterMap_append, List.filterMap_map,
    List.map_filterMap]
  congr 1
  · apply List.filterMap_congr
    intro k hk
    exact errOf_left (mem_idxs (by omega) hk)
  · apply List.filterMap_congr
    intro k hk
    exact errOf_right (mem_idxs (by omega) hk) hmax

/-! ### One program -/

/-- The three vectors hold the satisfied permits, the satisfied forbids and the erroring
    policies of `Q`, as indices into `Q`, in index order. -/
def Acc (Q : List Policy) (req : Request) (es : Entities) (P F : alloc.vec.Vec Std.U32)
    (Er : alloc.vec.Vec (Std.U32 × prog.CedarError)) : Prop :=
  P.val = (idxs 0 Q.length).filter (satWith Q req es .permit) ∧
  F.val = (idxs 0 Q.length).filter (satWith Q req es .forbid) ∧
  Er.val = (idxs 0 Q.length).filterMap (errOf Q req es)

theorem acc_nil (req : Request) (es : Entities) :
    Acc [] req es (Authz.empty _) (Authz.empty _) (Authz.empty _) := by
  simp [Acc, idxs, Authz.empty]

theorem acc_lengths {Q : List Policy} {req : Request} {es : Entities}
    {P F : alloc.vec.Vec Std.U32} {Er : alloc.vec.Vec (Std.U32 × prog.CedarError)}
    (h : Acc Q req es P F Er) :
    P.length ≤ Q.length ∧ F.length ≤ Q.length ∧ Er.length ≤ Q.length := by
  obtain ⟨hP, hF, hE⟩ := h
  have a := length_idxs 0 Q.length
  simp only [alloc.vec.Vec.length, hP, hF, hE]
  refine ⟨?_, ?_, ?_⟩
  · have := List.length_filter_le (satWith Q req es .permit) (idxs 0 Q.length); omega
  · have := List.length_filter_le (satWith Q req es .forbid) (idxs 0 Q.length); omega
  · have := List.length_filterMap_le (errOf Q req es) (idxs 0 Q.length); omega

/-- A program, run alone by `is_authorized` on the store `st`, the request `rq`, `vars` and the
    entities `ents`, gives `RunPost ps`, and it has one effect byte per policy of `ps`. -/
def PartRun {E : Type} (EI : exec.Entities E) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ents : E) (req : Request) (es : Entities) (p : Part) (ps : List Policy) : Prop :=
  p.2.2.2.length = ps.length ∧
  ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
    authz.is_authorized EI p.1 p.2.1 p.2.2.1 p.2.2.2 st rq vars ents wk stack refs fields res tres
      permits forbids erroring ⦃ RunPost ps req es ⦄

/-- The postcondition of `run_part` on the vectors of `Q`, for the program of `ps`: every VM
    failure is `OutOfMemory`, and on `Ok o`, `o` is the length of `Q ++ ps` and the vectors are
    those of `Q ++ ps`. -/
def PartPost (Q ps : List Policy) (req : Request) (es : Entities) : ManyOutOf Std.Usize → Prop
  | (r, _, _, _, _, _, _, _, _, _, P, F, Er) =>
    (∀ f, r = .Err f → f = .OutOfMemory) ∧
    (∀ o, r = .Ok o → o.val = (Q ++ ps).length ∧ Acc (Q ++ ps) req es P F Er)

theorem run_part_spec {E S : Type} (EI : exec.Entities E) (PI : authz.Parts S) (s : S)
    (i off : Std.Usize) {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E}
    {req : Request} {es : Entities} {p : Part} {ps Q : List Policy}
    (hp : PI.part s i = Result.ok (some p)) (hrun : PartRun EI st rq vars ents req es p ps)
    (hoff : off.val = Q.length) (htot : Q.length + ps.length < 2^32)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (pp pf : alloc.vec.Vec Std.U32) (pe : alloc.vec.Vec (Std.U32 × prog.CedarError))
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError))
    (hacc : Acc Q req es permits forbids erroring) :
    authz.run_part EI PI s i off st rq vars ents wk stack refs fields res tres pp pf pe permits
      forbids erroring ⦃ PartPost Q ps req es ⦄ := by
  obtain ⟨fp, lk, lx, effects⟩ := p
  obtain ⟨helen, hrun⟩ := hrun
  simp only at helen hrun
  unfold authz.run_part
  simp only [hp, Std.bind_ok]
  apply WP.spec_bind (hrun wk stack refs fields res tres pp pf pe)
  rintro ⟨r, wk1, stack1, refs1, fields1, res1, tres1, pp1, pf1, pe1⟩ ⟨hfail, hok⟩
  cases r with
  | Err f =>
    have := hfail f rfl
    subst this
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, PartPost]
  | Ok allow =>
    obtain ⟨hP, hF, hE, -⟩ := hok allow rfl
    obtain ⟨aP, aF, aE⟩ := hacc
    obtain ⟨lP, lF, lE⟩ := acc_lengths ⟨aP, aF, aE⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
    have hmaxc : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
      rw [U32.cast_Usize_val_eq]; rfl
    simp only [lift, Std.bind_ok]
    step as ⟨i2, hi2⟩
    have hn : ¬ (alloc.vec.Vec.len effects > i2) := by
      have : (alloc.vec.Vec.len effects).val = ps.length := by simp [helen]
      scalar_tac
    simp only [hn, ↓reduceIte]
    have hov : (UScalar.cast .U32 off : Std.U32).val = Q.length := by
      rw [UScalar.cast_val_eq, hoff]; exact Nat.mod_eq_of_lt (by simp; omega)
    have lpp : pp1.length ≤ ps.length := by
      have := List.length_filter_le (satWith ps req es .permit) (idxs 0 ps.length)
      simp only [alloc.vec.Vec.length, hP, length_idxs] at this ⊢; omega
    have lpf : pf1.length ≤ ps.length := by
      have := List.length_filter_le (satWith ps req es .forbid) (idxs 0 ps.length)
      simp only [alloc.vec.Vec.length, hF, length_idxs] at this ⊢; omega
    have lpe : pe1.length ≤ ps.length := by
      have := List.length_filterMap_le (errOf ps req es) (idxs 0 ps.length)
      simp only [alloc.vec.Vec.length, hE, length_idxs] at this ⊢; omega
    have bP : ∀ k ∈ pp1.val, (UScalar.cast .U32 off : Std.U32).val + k.val ≤ U32.max := by
      intro k hk
      have := mem_idxs (n := ps.length) (by omega) (by rw [hP] at hk; exact List.mem_of_mem_filter hk)
      rw [hov]; scalar_tac
    have bF : ∀ k ∈ pf1.val, (UScalar.cast .U32 off : Std.U32).val + k.val ≤ U32.max := by
      intro k hk
      have := mem_idxs (n := ps.length) (by omega) (by rw [hF] at hk; exact List.mem_of_mem_filter hk)
      rw [hov]; scalar_tac
    have bE : ∀ x ∈ pe1.val, (UScalar.cast .U32 off : Std.U32).val + x.1.val ≤ U32.max := by
      intro x hx
      rw [hE] at hx
      obtain ⟨k, hk, hkx⟩ := List.mem_filterMap.mp hx
      have hx1 : x.1 = k := by
        unfold errOf at hkx; split at hkx <;> simp_all; rw [← hkx]
      have := mem_idxs (n := ps.length) (by omega) hk
      rw [hov, hx1]; scalar_tac
    step with push_off_spec pp1 _ permits bP (by scalar_tac) as ⟨permits1, hp1⟩
    step with push_off_spec pf1 _ forbids bF (by scalar_tac) as ⟨forbids1, hf1⟩
    step with push_off_err_spec pe1 _ erroring bE (by scalar_tac) as ⟨erroring1, he1⟩
    step as ⟨i3, hi3⟩
    have hmax : Q.length + ps.length ≤ 2^32 := by omega
    simp only [PartPost]
    refine ⟨fun f h => (by cases h), fun o ho => ?_⟩
    simp only [core.result.Result.Ok.injEq] at ho
    subst ho
    refine ⟨by simp [hi3, hoff, helen], ?_, ?_, ?_⟩
    · rw [hp1, filter_sat_append Q ps req es .permit hmax, hov, aP, hP]
    · rw [hf1, filter_sat_append Q ps req es .forbid hmax, hov, aF, hF]
    · rw [he1, filterMap_err_append Q ps req es hmax, hov, aE, hE]

/-! ### The loop over the programs -/

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) :
    ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i] := by
  induction h with
  | nil => intro i h₁; simp at h₁
  | cons hab _ ih =>
    intro i h₁ h₂
    cases i with
    | zero => exact hab
    | succ i => exact ih i (by simpa using h₁) (by simpa using h₂)

theorem take_succ_flatten {pss : List (List Policy)} {i : Nat} (h : i < pss.length) :
    (pss.take (i + 1)).flatten = (pss.take i).flatten ++ pss[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

theorem length_take_flatten_le (pss : List (List Policy)) (i : Nat) :
    (pss.take i).flatten.length ≤ pss.flatten.length := by
  conv => rhs; rw [← List.take_append_drop i pss]
  rw [List.flatten_append, List.length_append]; omega

/-- The loop of `is_authorized_many` from program `i`, with the vectors of the programs before
    `i` and `off` the number of their policies, gives `ManyPost` of all the programs. -/
theorem is_authorized_many_loop_spec {E S : Type} (EI : exec.Entities E) (PI : authz.Parts S)
    (s : S) {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E}
    {req : Request} {es : Entities} (parts : List Part) (pss : List (List Policy))
    (hlen : parts.length = pss.length)
    (hruns : ∀ i (h₁ : i < parts.length) (h₂ : i < pss.length),
      PartRun EI st rq vars ents req es parts[i] pss[i])
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (htot : pss.flatten.length < 2^32) (n : Std.Usize) (hn : n.val = parts.length) :
    ∀ (m : Nat) (i off : Std.Usize) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      n.val - i.val ≤ m → i.val ≤ n.val → off.val = (pss.take i.val).flatten.length →
      Acc (pss.take i.val).flatten req es permits forbids erroring →
      authz.is_authorized_many_loop EI PI s st rq vars ents wk stack refs fields res tres pp pf pe
        permits forbids erroring n i off ⦃ ManyPost pss.flatten req es ⦄ := by
  have hdone : ∀ (i off : Std.Usize) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      i >= n → i.val ≤ n.val →
      Acc (pss.take i.val).flatten req es permits forbids erroring →
      authz.is_authorized_many_loop EI PI s st rq vars ents wk stack refs fields res tres pp pf pe
        permits forbids erroring n i off ⦃ ManyPost pss.flatten req es ⦄ := by
    intro i off wk stack refs fields res tres pp pf pe permits forbids erroring hge hi hacc
    have hin : i.val = pss.length := by scalar_tac
    rw [hin, List.take_length] at hacc
    obtain ⟨aP, aF, aE⟩ := hacc
    rw [authz.is_authorized_many_loop]
    simp only [hge, ↓reduceIte]
    split
    · next hf =>
      have hf' : forbids.val = [] := by
        have : forbids.val.length = 0 := by simp only [alloc.vec.Vec.len] at hf; scalar_tac
        exact List.length_eq_zero_iff.mp this
      rw [WP.spec_ok]
      refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
      simp only [core.result.Result.Ok.injEq] at h
      subst h
      refine ⟨aP, aF, aE, ?_⟩
      have hlen : (alloc.vec.Vec.len permits).val = permits.val.length := rfl
      simp only [hf', true_and, decide_eq_true_eq, gt_iff_lt, ne_eq]
      constructor
      · intro h hp
        have : (alloc.vec.Vec.len permits).val = 0 := by rw [hlen, hp]; rfl
        scalar_tac
      · intro h
        have : permits.val.length ≠ 0 := fun h0 => h (List.length_eq_zero_iff.mp h0)
        scalar_tac
    · next hf =>
      have hf' : forbids.val ≠ [] := by
        intro h0; apply hf; simp only [alloc.vec.Vec.len]
        apply UScalar.eq_of_val_eq; simp [h0]
      rw [WP.spec_ok]
      refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
      simp only [core.result.Result.Ok.injEq] at h
      subst h
      exact ⟨aP, aF, aE, by simp [hf']⟩
  intro m
  induction m with
  | zero =>
    intro i off wk stack refs fields res tres pp pf pe permits forbids erroring hm hi _ hacc
    exact hdone i off wk stack refs fields res tres pp pf pe permits forbids erroring
      (by scalar_tac) hi hacc
  | succ m ih =>
    intro i off wk stack refs fields res tres pp pf pe permits forbids erroring hm hi hoff hacc
    by_cases hge : i >= n
    · exact hdone i off wk stack refs fields res tres pp pf pe permits forbids erroring hge hi hacc
    have hil : i.val < parts.length := by scalar_tac
    have hil' : i.val < pss.length := by omega
    rw [authz.is_authorized_many_loop]
    simp only [hge, ↓reduceIte]
    have htot' : (pss.take i.val).flatten.length + pss[i.val].length < 2^32 := by
      have := length_take_flatten_le pss (i.val + 1)
      rw [take_succ_flatten hil', List.length_append] at this
      omega
    apply WP.spec_bind (run_part_spec EI PI s i off (hpart i hil) (hruns i.val hil hil') hoff htot'
      wk stack refs fields res tres pp pf pe permits forbids erroring hacc)
    rintro ⟨r, wk1, stack1, refs1, fields1, res1, tres1, pp1, pf1, pe1, permits1, forbids1,
      erroring1⟩ ⟨hfail, hok⟩
    cases r with
    | Err f =>
      have := hfail f rfl
      subst this
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, ManyPost, toAuthzOut, RunPost]
    | Ok o =>
      obtain ⟨ho, hacc1⟩ := hok o rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨i1, hi1⟩
      rw [← take_succ_flatten hil'] at ho hacc1
      have hi1' : i1.val = i.val + 1 := by scalar_tac
      rw [← hi1'] at ho hacc1
      exact ih i1 o wk1 stack1 refs1 fields1 res1 tres1 pp1 pf1 pe1 permits1 forbids1 erroring1
        (by scalar_tac) (by scalar_tac) ho hacc1

/-- **`is_authorized_many` on several programs.** If `count` returns the number of programs
    `parts`, `part i` returns program `i`, and each program, run alone, gives `RunPost` of its
    list of policies (`PartRun`), and the lists have fewer than `2^32` policies together, then
    `is_authorized_many` gives `RunPost` of their concatenation (`ManyPost`): every VM failure is
    `OutOfMemory`, and on `Ok allow` the three vectors hold the satisfied permits, the satisfied
    forbids and the erroring policies of `pss.flatten`, as indices into it, in index order. -/
theorem is_authorized_many_run {E S : Type} (EI : exec.Entities E) (PI : authz.Parts S)
    (s : S) {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E}
    {req : Request} {es : Entities} (parts : List Part) (pss : List (List Policy))
    (hcount : ∃ n : Std.Usize, PI.count s = Result.ok n ∧ n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hruns : List.Forall₂ (PartRun EI st rq vars ents req es) parts pss)
    (htot : pss.flatten.length < 2^32)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (pp pf : alloc.vec.Vec Std.U32) (pe : alloc.vec.Vec (Std.U32 × prog.CedarError))
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized_many EI PI s st rq vars ents wk stack refs fields res tres pp pf pe
      permits forbids erroring ⦃ ManyPost pss.flatten req es ⦄ := by
  obtain ⟨n, hc, hn⟩ := hcount
  unfold authz.is_authorized_many
  simp only [Authz.clear_eq, Std.bind_ok, hc]
  exact is_authorized_many_loop_spec EI PI s parts pss hruns.length_eq
    (forall₂_getElem hruns) hpart htot n hn n.val 0#usize 0#usize wk stack refs fields res tres
    pp pf pe _ _ _ (by simp) (by simp) (by simp) (by simpa using acc_nil req es)

/-- `ManyPost` gives `AuthzPost` of the output read as the output of `is_authorized`. -/
theorem authzPost_of_many {ps : List Policy} {req : Request} {es : Entities}
    (hmax : ps.length < 2^32) (out : ManyOut) (h : ManyPost ps req es out) :
    AuthzPost ps req es (toAuthzOut out) :=
  Authz.authzPost_of_run hmax _ h

/-- `ManyPost` gives `OrderedPost` of the output read as the output of `is_authorized`. -/
theorem orderedPost_of_many {ps : List Policy} {req : Request} {es : Entities}
    (hmax : ps.length < 2^32) (out : ManyOut) (h : ManyPost ps req es out) :
    OrderedPost ps req es (toAuthzOut out) :=
  Authz.orderedPost_of_run hmax _ h

end CedarxProofs.Many
