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

import CedarxProofs.Unary
import CedarxProofs.Store
import CedarxProofs.Build
import CedarxProofs.Like

/-!
# The instructions that read the store, build values, or match patterns

`StepSimS W i op` is `StepSimW W i op` under the store relation `StoreR` of Store.lean, for
the memory of the step. The instructions that read the entity store (`In`, `HasTag`, `GetTag`,
`GetAttr`, `HasAttr`, `HasAttrs`) are simulated from the theorems of Store.lean, `Like` from
`Like.wildcard_spec`, `MkSet` and `MkRec` from `op_mkset_spec` and `op_mkrec_spec`
(Build.lean), and `IpRange` from `ip_in_range_corr` (Ip.lean).

The Rust relations of Rec.lean and Store.lean (`GetR`, `HasR`) relate Cedar's `typeError` to
any Rust result. `StepSimS` assumes that the abstract step does not fault, and
`InstrSem.finish` maps `typeError` to a fault, so `typeError` does not occur in these
simulations (`finish_ne_typeError`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs

/-- `StepSimW` under the store relation `StoreR` on the memory of the step. -/
def StepSimS (W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop) (i : Cedarx.Instr) (op : prog.Op) : Prop :=
  ∀ {E : Type} (EI : exec.Entities E) (env : Cedarx.InstrSem.Env)
    (la : Array UInt32) (s : Cedarx.InstrSem.State) (p : prog.Program)
    (st rq wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (vars : exec.Vars) (ents : E) (pc sp : Std.Usize),
    StoreR (Mem.ofVecs st rq p.lits wk) EI ents env.es →
    W p.lits la → EnvR (Mem.ofVecs st rq p.lits wk) env la EI vars ents →
    p.ops.val[pc.val]? = some op → WfAt op sp stack →
    RRel (Mem.ofVecs st rq p.lits wk) s stack pc sp →
    Cedarx.InstrSem.exec1 env s i ≠ .halt .fault →
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (Cedarx.InstrSem.exec1 env s i) r ∧ Grows wk stack r ⦄

theorem StepSimW.toS {W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop} {i : Cedarx.Instr}
    {op : prog.Op} (h : StepSimW W i op) : StepSimS W i op :=
  fun EI env la s p st rq wk stack refs fields vars ents pc sp _ hW henv hop hwf hrel hnf =>
    h EI env la s p st rq wk stack refs fields vars ents pc sp hW henv hop hwf hrel hnf

/-! ### Results of the store instructions -/

theorem finish_ne_typeError {s : Cedarx.InstrSem.State} {rest : List Value}
    {R : Cedar.Spec.Result Value} (h : Cedarx.InstrSem.finish s rest R ≠ .halt .fault) :
    R ≠ .error .typeError := by
  rintro rfl; exact h rfl

theorem HasR.boolR {R : Cedar.Spec.Result Value} {r : core.result.Result Bool exec.Stop}
    (h : HasR R r) (hne : R ≠ .error .typeError) : BoolR R r := by
  rcases R with e | v
  · cases e <;> simp_all [HasR]
  · rcases r with b | e <;> simp_all [HasR, BoolR]

theorem GetR.resO {m : Mem} {R : Cedar.Spec.Result Value}
    {r : core.result.Result prog.Cell exec.Stop} (h : GetR m R r) (hne : R ≠ .error .typeError) :
    ResO m R r := by
  rcases R with e | v
  · rcases r with c | (e' | f)
    · cases e <;> simp_all [GetR]
    · cases e <;> cases e' <;> simp_all [GetR, ResO, toCedarError]
    · cases e <;> simp_all [GetR]
  · rcases r with c | s
    · exact h
    · simp [GetR] at h

/-! ### Two-operand instructions that read the store -/

/-- The simulation of a two-operand instruction that computes a cell with `F` from the store,
    given that `F` computes Cedar's `sem` on canonical operands. -/
theorem stepSim_get2 (i : Cedarx.Instr) (op : prog.Op)
    (sem : Value → Value → Entities → Cedar.Spec.Result Value)
    (F : ∀ {E : Type}, exec.Entities E → E → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 →
      alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → prog.Cell → prog.Cell →
      Std.Result (core.result.Result prog.Cell exec.Stop))
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp = do
        let i ← sp - 2#usize
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
        let i1 ← sp - 1#usize
        let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i1
        let r ← F EI ents st rq p.lits wk c c1
        let (n, stack1) ← exec.put2 stack sp pc r
        ok (n, wk, stack1, refs, fields))
    (heff : prog.effect op = ok (2#u32, 1#u32))
    (habs : ∀ env (s : Cedarx.InstrSem.State) v1 v2 rest,
      s.stack = v2 :: v1 :: rest →
      Cedarx.InstrSem.exec1 env s i =
        Cedarx.InstrSem.finish s rest (sem v1 v2 env.es))
    (hF : ∀ {E : Type} (EI : exec.Entities E) (ents : E) (st rq li wk : alloc.vec.Vec Std.U8)
      (es : Entities) (v1 v2 : Value) (c1 c2 : prog.Cell),
      StoreR (Mem.ofVecs st rq li wk) EI ents es → Canonical v1 → Canonical v2 →
      CellO (Mem.ofVecs st rq li wk) v1 c1 → CellO (Mem.ofVecs st rq li wk) v2 c2 →
      F EI ents st rq li wk c1 c2 ⦃ r => GetR (Mem.ofVecs st rq li wk) (sem v1 v2 es) r ⦄) :
    StepSimS (fun _ _ => True) i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hS _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  obtain ⟨v2, v1, rest, hs⟩ := stack_cons2 s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩, hrest⟩ := hrel.top2 hs
  obtain ⟨k1, k2⟩ := hrel.canon2 hs
  rw [habs env s v1 v2 rest hs] at hnf ⊢
  refine read2 stack sp _ c1 c2 (by omega) hrel.hle e1 e2 ?_
  refine WP.spec_bind (hF EI ents st rq p.lits wk env.es v1 v2 c1 c2 hS k1 k2 h1 h2) ?_
  intro r hr
  exact put2_frame (hr.resO (finish_ne_typeError hnf)) hrest hsp hrel.hle hrel.hpc (pc_lt_max hop)

/-- The simulation of a two-operand instruction that computes a boolean with `F` from the
    store and stores it with `bool_res`, given that `F` computes Cedar's `sem` on canonical
    operands. -/
theorem stepSim_has2 (i : Cedarx.Instr) (op : prog.Op)
    (sem : Value → Value → Entities → Cedar.Spec.Result Value)
    (F : ∀ {E : Type}, exec.Entities E → E → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 →
      alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → prog.Cell → prog.Cell →
      Std.Result (core.result.Result Bool exec.Stop))
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp = do
        let i ← sp - 2#usize
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
        let i1 ← sp - 1#usize
        let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i1
        let r ← F EI ents st rq p.lits wk c c1
        let r1 ← exec.bool_res r
        let (n, stack1) ← exec.put2 stack sp pc r1
        ok (n, wk, stack1, refs, fields))
    (heff : prog.effect op = ok (2#u32, 1#u32))
    (habs : ∀ env (s : Cedarx.InstrSem.State) v1 v2 rest,
      s.stack = v2 :: v1 :: rest →
      Cedarx.InstrSem.exec1 env s i =
        Cedarx.InstrSem.finish s rest (sem v1 v2 env.es))
    (hF : ∀ {E : Type} (EI : exec.Entities E) (ents : E) (st rq li wk : alloc.vec.Vec Std.U8)
      (es : Entities) (v1 v2 : Value) (c1 c2 : prog.Cell),
      StoreR (Mem.ofVecs st rq li wk) EI ents es → Canonical v1 → Canonical v2 →
      CellO (Mem.ofVecs st rq li wk) v1 c1 → CellO (Mem.ofVecs st rq li wk) v2 c2 →
      F EI ents st rq li wk c1 c2 ⦃ r => HasR (sem v1 v2 es) r ⦄) :
    StepSimS (fun _ _ => True) i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hS _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  obtain ⟨v2, v1, rest, hs⟩ := stack_cons2 s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩, hrest⟩ := hrel.top2 hs
  obtain ⟨k1, k2⟩ := hrel.canon2 hs
  rw [habs env s v1 v2 rest hs] at hnf ⊢
  refine read2 stack sp _ c1 c2 (by omega) hrel.hle e1 e2 ?_
  refine WP.spec_bind (hF EI ents st rq p.lits wk env.es v1 v2 c1 c2 hS k1 k2 h1 h2) ?_
  intro r hr
  refine WP.spec_bind (bool_res_corr (Mem.ofVecs st rq p.lits wk)
    (hr.boolR (finish_ne_typeError hnf))) ?_
  intro r1 hr1
  exact put2_frame hr1 hrest hsp hrel.hle hrel.hpc (pc_lt_max hop)

theorem stepSim_in (hplat : System.Platform.numBits = 64) : StepSimS (fun _ _ => True) .mem .In :=
  stepSim_has2 .mem .In (fun v1 v2 es => apply₂ .mem v1 v2 es)
    (fun EI ents st rq li wk c1 c2 => exec.op_in EI st rq li wk ents c1 c2)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      simp only [exec.exec_step, idx_some hop, bind_ok])
    rfl
    (fun env s v1 v2 rest hs => by
      simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.binary, hs])
    (fun EI ents st rq li wk es v1 v2 c1 c2 hS _ k2 h1 h2 =>
      op_in_corr st rq li wk hplat EI ents es hS k2 h1 h2)

theorem stepSim_hasTag (hplat : System.Platform.numBits = 64) :
    StepSimS (fun _ _ => True) .hasTag .HasTag :=
  stepSim_get2 .hasTag .HasTag (fun v1 v2 es => apply₂ .hasTag v1 v2 es)
    (fun EI ents st rq li wk c1 c2 => exec.op_tag EI st rq li wk ents c1 c2 false)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      simp only [exec.exec_step, idx_some hop, bind_ok])
    rfl
    (fun env s v1 v2 rest hs => by
      simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.binary, hs])
    (fun EI ents st rq li wk es v1 v2 c1 c2 hS _ _ h1 h2 =>
      op_tag_corr st rq li wk hplat EI ents es hS h1 h2 false)

theorem stepSim_getTag (hplat : System.Platform.numBits = 64) :
    StepSimS (fun _ _ => True) .getTag .GetTag :=
  stepSim_get2 .getTag .GetTag (fun v1 v2 es => apply₂ .getTag v1 v2 es)
    (fun EI ents st rq li wk c1 c2 => exec.op_tag EI st rq li wk ents c1 c2 true)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      simp only [exec.exec_step, idx_some hop, bind_ok])
    rfl
    (fun env s v1 v2 rest hs => by
      simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.binary, hs])
    (fun EI ents st rq li wk es v1 v2 c1 c2 hS _ _ h1 h2 =>
      op_tag_corr st rq li wk hplat EI ents es hS h1 h2 true)

/-! ### One-operand instructions that read the store -/

/-- The simulation of a one-operand instruction that computes a cell with `F` from the store,
    given that `F` computes Cedar's `sem` on a canonical operand. -/
theorem stepSim_get1 (i : Cedarx.Instr) (op : prog.Op)
    (sem : Value → Entities → Cedar.Spec.Result Value)
    (F : ∀ {E : Type}, exec.Entities E → E → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 →
      alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → prog.Cell →
      Std.Result (core.result.Result prog.Cell exec.Stop))
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp = do
        let i ← sp - 1#usize
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
        let r ← F EI ents st rq p.lits wk c
        let (n, stack1) ← exec.put1 stack sp pc r
        ok (n, wk, stack1, refs, fields))
    (heff : prog.effect op = ok (1#u32, 1#u32))
    (habs : ∀ env (s : Cedarx.InstrSem.State) v rest, s.stack = v :: rest →
      Cedarx.InstrSem.exec1 env s i =
        Cedarx.InstrSem.finish s rest (sem v env.es))
    (hF : ∀ {E : Type} (EI : exec.Entities E) (ents : E) (st rq li wk : alloc.vec.Vec Std.U8)
      (es : Entities) (v : Value) (c : prog.Cell),
      StoreR (Mem.ofVecs st rq li wk) EI ents es → Canonical v →
      CellO (Mem.ofVecs st rq li wk) v c →
      F EI ents st rq li wk c ⦃ r => GetR (Mem.ofVecs st rq li wk) (sem v es) r ⦄) :
    StepSimS (fun _ _ => True) i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hS _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  rw [habs env s v rest hs] at hnf ⊢
  refine read1 stack sp _ c0 (by omega) hrel.hle hc0 ?_
  refine WP.spec_bind (hF EI ents st rq p.lits wk env.es v c0 hS (hrel.canon1 hs) hcv) ?_
  intro r hr
  exact put1_frame (hr.resO (finish_ne_typeError hnf)) hrest hsp hrel.hle hrel.hpc (pc_lt_max hop)

/-- The simulation of a one-operand instruction that computes a boolean with `F` from the
    store and stores it with `bool_res`. -/
theorem stepSim_has1 (i : Cedarx.Instr) (op : prog.Op)
    (sem : Value → Entities → Cedar.Spec.Result Value)
    (F : ∀ {E : Type}, exec.Entities E → E → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 →
      alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → prog.Cell →
      Std.Result (core.result.Result Bool exec.Stop))
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp = do
        let i ← sp - 1#usize
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
        let r ← F EI ents st rq p.lits wk c
        let r1 ← exec.bool_res r
        let (n, stack1) ← exec.put1 stack sp pc r1
        ok (n, wk, stack1, refs, fields))
    (heff : prog.effect op = ok (1#u32, 1#u32))
    (habs : ∀ env (s : Cedarx.InstrSem.State) v rest, s.stack = v :: rest →
      Cedarx.InstrSem.exec1 env s i =
        Cedarx.InstrSem.finish s rest (sem v env.es))
    (hF : ∀ {E : Type} (EI : exec.Entities E) (ents : E) (st rq li wk : alloc.vec.Vec Std.U8)
      (es : Entities) (v : Value) (c : prog.Cell),
      StoreR (Mem.ofVecs st rq li wk) EI ents es → Canonical v →
      CellO (Mem.ofVecs st rq li wk) v c →
      F EI ents st rq li wk c ⦃ r => HasR (sem v es) r ⦄) :
    StepSimS (fun _ _ => True) i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hS _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  rw [habs env s v rest hs] at hnf ⊢
  refine read1 stack sp _ c0 (by omega) hrel.hle hc0 ?_
  refine WP.spec_bind (hF EI ents st rq p.lits wk env.es v c0 hS (hrel.canon1 hs) hcv) ?_
  intro r hr
  refine WP.spec_bind (bool_res_corr (Mem.ofVecs st rq p.lits wk)
    (hr.boolR (finish_ne_typeError hnf))) ?_
  intro r1 hr1
  exact put1_frame hr1 hrest hsp hrel.hle hrel.hpc (pc_lt_max hop)

theorem stepSim_getAttr (hplat : System.Platform.numBits = 64) (a : Attr) (h : Cedarx.AttrHint)
    (bs : alloc.vec.Vec Std.U8) (g : Std.U32) (hbs : bs.val.map toU8 = utf8 a) :
    StepSimS (fun _ _ => True) (.getAttr a h) (.GetAttr bs g) :=
  stepSim_get1 (.getAttr a h) (.GetAttr bs g) (fun v es => getAttr v a es)
    (fun EI ents st rq li wk c => exec.op_get_attr EI st rq li wk ents c bs g)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl
    (fun env s v rest hs => by simp only [Cedarx.InstrSem.exec1, hs])
    (fun EI ents st rq li wk es v c hS hv hc =>
      op_get_attr_store st rq li wk hplat EI ents es hS c v bs g a hv hc hbs)

theorem stepSim_hasAttr (hplat : System.Platform.numBits = 64) (a : Attr)
    (bs : alloc.vec.Vec Std.U8) (hbs : bs.val.map toU8 = utf8 a) :
    StepSimS (fun _ _ => True) (.hasAttr a) (.HasAttr bs) :=
  stepSim_has1 (.hasAttr a) (.HasAttr bs) (fun v es => hasAttr v a es)
    (fun EI ents st rq li wk c => exec.op_has_attr EI st rq li wk ents c bs)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl
    (fun env s v rest hs => by simp only [Cedarx.InstrSem.exec1, hs])
    (fun EI ents st rq li wk es v c hS hv hc =>
      op_has_attr_store st rq li wk hplat EI ents es hS c v bs a hv hc hbs)

theorem stepSim_hasAttrs (hplat : System.Platform.numBits = 64) (a : Attr) (as' : List Attr)
    (chain : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (hch : chain.val.map (fun x => x.val.map toU8) = (a :: as').map utf8) :
    StepSimS (fun _ _ => True) (.hasAttrs a as') (.HasAttrs chain) :=
  stepSim_has1 (.hasAttrs a as') (.HasAttrs chain) (fun v es => Cedar.Spec.hasAttrs v a as' es)
    (fun EI ents st rq li wk c => exec.op_has_attrs EI st rq li wk ents c chain)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl
    (fun env s v rest hs => by simp only [Cedarx.InstrSem.exec1, hs])
    (fun EI ents st rq li wk es v c hS hv hc =>
      op_has_attrs_store st rq li wk hplat EI ents es hS c v hv hc chain a as' hch)

/-! ### `Like` -/

theorem apply₁_like_err {p : Pattern} {v : Value} (h : valTag v ≠ TAG_STR) :
    apply₁ (.like p) v = .error .typeError := by
  unfold apply₁; split <;> simp_all [valTag]

theorem stepSim_like (p : Pattern) (pat : alloc.vec.Vec prog.PatElem) (hp : Like.PatCorr pat p) :
    StepSim (.like p) (.Like pat) := by
  refine stepSim_val1 (.like p) (.Like pat) mem.TAG_STR (by rw [toU8_TAG_STR]; decide)
    (by rw [toU8_TAG_STR]; decide)
    (fun s o => do
      let (q, n) ← mem.str_view s o
      let b ← ext.wildcard s q n pat
      let c1 ← exec.cbool b
      ok (core.result.Result.Ok c1)) ?_ rfl ?_ ?_
  · intro E EI p st rq wk stack refs fields vars ents pc sp hop
    simp only [exec.exec_step, idx_some hop, bind_ok, val1Step,
      Std.bind_assoc, bind_uncurry]
    rfl
  · intro env s v rest st rq li wk x o hs hvt hm ho
    obtain ⟨t, rfl⟩ := valTag_str (by rw [hvt, toU8_TAG_STR])
    refine ⟨apply₁ (.like p) (.prim (.string t)), by
      simp [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs], ?_⟩
    simp only [MCorr, MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs, ← ho] at hm
    obtain ⟨_, hsz, hbytes⟩ := hm
    have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
    refine WP.spec_bind (str_view_spec _ o hob) ?_
    rintro ⟨q, n⟩ ⟨hq, hn⟩
    have hn' := hn (by omega)
    simp only [Std.uncurry_apply_pair]
    refine WP.spec_bind (Like.wildcard_apply₁ _ q n pat t p hp (by rw [hq, hn']; omega)
      (by rw [hq, hn']; exact hbytes)) ?_
    intro b hb
    rw [hb]
    exact cbool_res _ _ _ rfl
  · intro env s v rest hs hvt
    simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs]
    rw [toU8_TAG_STR] at hvt
    rw [apply₁_like_err hvt]; rfl

/-! ### `MkSet` and `MkRec` -/

theorem StackR.push_wk {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    (hw : wk'.val = wk.val ++ xs) {cells : List prog.Cell} :
    ∀ {vs : List Value}, StackR (Mem.ofVecs st rq li wk) cells vs →
      StackR (Mem.ofVecs st rq li wk') cells vs
  | [], _ => trivial
  | _ :: _, ⟨⟨c, h1, h2⟩, hk, h3⟩ => ⟨⟨c, h1, h2.push_wk hw⟩, hk, StackR.push_wk hw h3⟩

/-- The top `l1` of a related stack `l1 ++ l2`: its cells, in push order, are those above
    `l2`; its values are canonical. -/
theorem StackR.split {m : Mem} {cells : List prog.Cell} :
    ∀ (l1 : List Value) {l2 : List Value}, StackR m cells (l1 ++ l2) →
      List.Forall₂ (CellO m) l1.reverse ((cells.drop l2.length).take l1.length) ∧
      (∀ v ∈ l1, Canonical v) ∧ StackR m cells l2
  | [], _, h => ⟨by simp, by simp, h⟩
  | v :: l1, l2, ⟨⟨c, hc, hv⟩, hk, h⟩ => by
    obtain ⟨h1, h2, h3⟩ := StackR.split l1 h
    refine ⟨?_, ?_, h3⟩
    · have hc' : (cells.drop l2.length)[l1.length]? = some c := by
        rw [List.getElem?_drop]
        simpa [List.length_append, Nat.add_comm] using hc
      rw [List.reverse_cons, List.length_cons, List.take_add_one, hc']
      exact List.rel_append h1 (List.Forall₂.cons hv .nil)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact h2 x hx

/-- Writing at `base` the cell built by an instruction that may only run out of memory, for
    the abstract state that continues with `v` on `rest`. -/
theorem put_at_val {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {s : Cedarx.InstrSem.State}
    {rest : List Value} {v : Value} {r : core.result.Result prog.Cell exec.Stop}
    {base pc : Std.Usize}
    (hw : wk'.val = wk.val ++ xs)
    (hok : ∀ c, r = .Ok c → CellO (Mem.ofVecs st rq li wk') v c)
    (herr : ∀ e, r = .Err e → e = .Vm .OutOfMemory) (hcv : Canonical v)
    (hrest : StackR (Mem.ofVecs st rq li wk) stack.val rest) (hb : base.val = rest.length)
    (hbl : base.val < stack.length) (hpc : pc.val = s.pc) (hpcl : pc.val < Usize.max) :
    (do
      let (n, stack1) ← exec.put_at stack base pc r
      ok (n, wk', stack1, refs, fields)) ⦃ out =>
      StepR st rq li (.next { pc := s.pc + 1, stack := v :: rest }) out ∧ Grows wk stack out ⦄ := by
  unfold exec.put_at
  rcases r with c | (e | f)
  · have hc := hok c rfl
    step as ⟨x, hx1, hx2⟩
    rcases x with ⟨x1, back⟩
    simp only at hx2; subst hx2
    step*
    simp only [StepR]
    exact ⟨go_rel (hrest.push_wk hw) hc hcv hb hbl (by scalar_tac) (by scalar_tac), ⟨xs, hw⟩, by simp⟩
  · cases herr _ rfl
  · cases herr _ rfl
    simp [StepR, Grows, hw]

theorem popN_split (n : Nat) (stack : List Value) (h : n ≤ stack.length) :
    Cedarx.InstrSem.popN n stack = some ((stack.take n).reverse, stack.drop n) := by
  simp [Cedarx.InstrSem.popN, h]

/-- The cells `stack[base..sp]` of a related stack hold its top `sp - base` values, in push
    order, and those are canonical. -/
theorem RRel.cells {m : Mem} {s : Cedarx.InstrSem.State}
    {stack : alloc.vec.Vec prog.Cell} {pc sp base : Std.Usize} {n : Nat}
    (h : RRel m s stack pc sp) (hn : n ≤ sp.val) (hb : base.val = sp.val - n) :
    CellsO m (s.stack.take n).reverse stack base.val sp.val ∧
      (∀ v ∈ (s.stack.take n).reverse, Canonical v) ∧ StackR m stack.val (s.stack.drop n) ∧
      base.val = (s.stack.drop n).length := by
  have hsp := h.hsp
  have hst := h.hstack
  rw [← List.take_append_drop n s.stack] at hst
  obtain ⟨h1, h2, h3⟩ := StackR.split _ hst
  have hl1 : (s.stack.take n).length = n := by simp; omega
  have hl2 : (s.stack.drop n).length = base.val := by simp; omega
  refine ⟨?_, fun v hv => h2 v (List.mem_reverse.mp hv), h3, hl2.symm⟩
  simp only [CellsO]
  rw [hl1, hl2] at h1
  rw [show sp.val - base.val = n by omega]
  exact h1

theorem stepSim_mkSet (hplat : System.Platform.numBits = 64) (n : Std.U32) :
    StepSim (.mkSet n.val) (.MkSet n) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  obtain ⟨hpop, hcap⟩ := hwf.effect (a := n) (b := 1#u32) rfl
  rw [exec.exec_step, idx_some hop, bind_ok]
  have hsp := hrel.hsp
  simp only [Cedarx.InstrSem.exec1, popN_split n.val s.stack (by omega)]
  simp only [lift, bind_ok]
  step as ⟨base, hbase⟩
  have hbase' : base.val = sp.val - n.val := by rw [hbase]; simp
  obtain ⟨hc, hcv, hrest, hbl⟩ := hrel.cells (n := n.val) (by omega) hbase'
  step with op_mkset_spec hplat st rq p.lits wk stack base sp refs hrel.hle (by omega)
    (by rw [show sp.val - base.val = n.val by omega]; scalar_tac) hc hcv as ⟨r, wk1, refs1, xs, hw, hok, herr⟩
  exact put_at_val hw hok herr (Cedarc.Compiler.canonical_set_make hcv) hrest hbl
    (by simp only [alloc.vec.Vec.length] at hcap ⊢; simp at hcap; rw [hbase']; omega) hrel.hpc
    (pc_lt_max hop)

/-- The keys of `mk` are strings of the literal segment `li` (whatever the other segments), and
    `mk` is decoded from `.mkRecord ks`. -/
def MkRecW (ks : List Attr) (mk : prog.MkRec) (li : alloc.vec.Vec Std.U8) : Prop :=
  mk.n.val = ks.length ∧ ∀ st rq wk : alloc.vec.Vec Std.U8, MkRecR (Mem.ofVecs st rq li wk) ks mk

theorem stepSim_mkRecord (hplat : System.Platform.numBits = 64) (ks : List Attr)
    (mk : prog.MkRec) :
    StepSimW (fun li _ => MkRecW ks mk li) (.mkRecord ks) (.MkRec mk) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hW _ hop hwf hrel hnf
  obtain ⟨hn, hR⟩ := hW
  obtain ⟨hpop, hcap⟩ := hwf.effect (a := mk.n) (b := 1#u32) rfl
  rw [exec.exec_step, idx_some hop, bind_ok]
  have hsp := hrel.hsp
  simp only [Cedarx.InstrSem.exec1, popN_split ks.length s.stack (by omega)]
  simp only [lift, bind_ok]
  step as ⟨base, hbase⟩
  have hbase' : base.val = sp.val - ks.length := by rw [hbase, ← hn]; simp
  obtain ⟨hc, hcv, hrest, hbl⟩ := hrel.cells (n := ks.length) (by omega) hbase'
  step with op_mkrec_spec hplat st rq p.lits wk stack base sp mk fields hrel.hle (by omega)
    (by simp; omega) hc (hR st rq wk) as ⟨r, wk1, fields1, xs, hw, hok, herr⟩
  refine put_at_val hw hok herr ?_ hrest hbl
    (by simp only [alloc.vec.Vec.length] at hcap ⊢; simp at hcap; rw [hbase']; omega) hrel.hpc
    (pc_lt_max hop)
  apply canonical_make_rec
  intro kv hkv
  exact hcv _ (List.of_mem_zip hkv).2

/-! ### `IpRange` -/

/-- The IP value of a list of IP addresses. -/
def ipVal (a : IPAddr) : Value := .ext (.ipaddr a)

theorem ips_of : ∀ (vs : List Value), (∀ x ∈ vs, ∃ ip, x = ipVal ip) →
    ∃ ips : List IPAddr, vs = ips.map ipVal
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨ip, rfl⟩ := h v (List.mem_cons_self ..)
    obtain ⟨ips, rfl⟩ := ips_of vs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨ip :: ips, rfl⟩

theorem mapM_ipVal (g : Value → Cedar.Spec.Result IPAddr) (hg : ∀ a, g (ipVal a) = .ok a) :
    ∀ (rs : List IPAddr), (rs.map ipVal).mapM g = .ok rs
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.mapM_cons, hg, mapM_ipVal g hg rs]
    rfl

/-- The IP address of an IP value, as Cedar's `isInRange` reads it. -/
def asIp : Value → Cedar.Spec.Result IPAddr
  | .ext (.ipaddr a) => .ok a
  | _ => .error .typeError

theorem call_isInRange_eq (t r : Value) (rs : List Value) :
    call .isInRange (t :: r :: rs) = (do
      let t ← asIp t
      let rs ← (r :: rs).mapM asIp
      .ok (.prim (.bool (rs.any (t.inRange ·))))) := by
  rcases t with ⟨p⟩ | s | m | ⟨x⟩ <;> (try cases x) <;> rfl

/-- Cedar's `isInRange` on IP values. -/
theorem call_isInRange_ips (t r : IPAddr) (rs : List IPAddr) :
    call .isInRange ((t :: r :: rs).map ipVal) =
      .ok (.prim (.bool ((r :: rs).any (t.inRange ·)))) := by
  have := mapM_ipVal asIp (fun _ => rfl) (r :: rs)
  simp only [List.map_cons]
  rw [call_isInRange_eq, show (ipVal r :: List.map ipVal rs) = List.map ipVal (r :: rs) from rfl,
    this]
  rfl

theorem call_isInRange_one (t : Value) : call .isInRange [t] = .error .typeError := by
  simp [call]

theorem asIp_error {x : Value} {e : Cedar.Spec.Error} (h : asIp x = .error e) : e = .typeError := by
  unfold asIp at h; split at h <;> cases h; rfl

/-- Cedar's `isInRange` on values one of which is not an IP value is a type error. -/
theorem call_isInRange_nonip {vs : List Value} (h : ¬ ∀ x ∈ vs, ∃ ip, x = ipVal ip) :
    call .isInRange vs = .error .typeError := by
  rcases vs with _ | ⟨t, _ | ⟨r, rs⟩⟩
  · simp at h
  · exact call_isInRange_one t
  rw [call_isInRange_eq]
  cases ht : asIp t with
  | error e => rw [asIp_error ht]; rfl
  | ok ta =>
  cases hm : (r :: rs).mapM asIp with
  | error e =>
    obtain ⟨x, -, hx⟩ := List.mapM_error_implies_exists_error hm
    rw [asIp_error hx]; rfl
  | ok ras =>
  exfalso; apply h
  have hip : ∀ x, ∀ a, asIp x = .ok a → x = ipVal a := by
    intro x a hx; unfold asIp at hx; split at hx <;> cases hx; rfl
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨ta, hip _ _ ht⟩
  obtain ⟨y, -, hxy⟩ := List.mapM_ok_implies_all_ok hm x hx
  exact ⟨y, hip _ _ hxy⟩

/-- `all_ip_loop` from `i` decides whether the cells `stack[i..sp]` have the tag of IP values. -/
theorem all_ip_loop_spec (stack : alloc.vec.Vec prog.Cell) (sp : Std.Usize)
    (hsp : sp.val ≤ stack.length) (i : Std.Usize) (hi : i.val ≤ sp.val) :
    exec.all_ip_loop stack sp i ⦃ b => b = true ↔
      ∀ j, i.val ≤ j → j < sp.val → ∀ c, stack.val[j]? = some c → c.tag = mem.TAG_IP ⦄ := by
  rw [exec.all_ip_loop.eq_1]
  split
  · rename_i hlt
    step as ⟨c, hc⟩
    have hc' : stack.val[i.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
    split
    · rename_i hne
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall]
      refine ⟨i.val, le_refl _, hlt, c, hc', ?_⟩
      simpa using hne
    · rename_i htag
      have htag' : c.tag = mem.TAG_IP := by
        by_contra hne; exact htag (by simp [hne])
      step as ⟨i1, hi1⟩
      apply WP.spec_mono (all_ip_loop_spec stack sp hsp i1 (by scalar_tac))
      intro b hb
      rw [hb]
      constructor
      · intro h j hj hjs c' hc''
        rcases Nat.eq_or_lt_of_le hj with e | e
        · subst e; rw [hc'] at hc''; cases hc''; exact htag'
        · exact h j (by omega) hjs c' hc''
      · intro h j hj hjs c' hc''
        exact h j (by omega) hjs c' hc''
  · rename_i hge
    have : sp.val ≤ i.val := by scalar_tac
    simp only [WP.spec_ok, true_iff]
    intro j hj hjs; omega
termination_by sp.val - i.val
decreasing_by scalar_decr_tac

section IpRange
variable (st rq li wk : alloc.vec.Vec Std.U8)

/-- The fields of the IP value held by a cell, read by address. -/
theorem ip_fields_cell {α : Type} {P : α → Prop} (c : prog.Cell) (ip : IPAddr)
    (hc : CellO (Mem.ofVecs st rq li wk) (ipVal ip) c)
    (K : Bool × Std.U8 × Std.U64 × Std.U64 → Std.Result α)
    (hK : ∀ f, fieldsL f = ipFields ip → K f ⦃ P ⦄) :
    (do
      let a ← exec.addr_of c
      let v ← mem.seg st rq li wk a
      let i ← mem.off a
      let f ← mem.ip_fields v i
      K f) ⦃ P ⦄ := by
  obtain ⟨hp, ho⟩ := hc.ref (by simp only [ipVal, valTag]; decide)
    (by simp only [ipVal, valTag]; decide)
  rw [← toU32_addr hp] at ho
  simp only [exec.addr_of, bind_ok]
  step as ⟨v, hv⟩
  step as ⟨o, hoo⟩
  subst hv
  exact WP.spec_bind (ip_fields_corr st rq li wk _ o ip ho.mcorr hoo) hK

/-- `any_in_range_loop` from `j`: the cells `stack[j0..sp]` hold the IP values `ips`, and
    `target` holds the fields of `t`; it decides whether `t` is in one of the ranges from `j`. -/
theorem any_in_range_loop_spec (stack : alloc.vec.Vec prog.Cell) (sp : Std.Usize)
    (target : Bool × Std.U8 × Std.U64 × Std.U64) (t : IPAddr)
    (ht : fieldsL target = ipFields t) (ips : List IPAddr) (j0 : Nat)
    (hlen : j0 + ips.length = sp.val) (hsp : sp.val ≤ stack.length)
    (hc : ∀ k (hk : k < ips.length), ∃ c, stack.val[j0 + k]? = some c ∧
      CellO (Mem.ofVecs st rq li wk) (ipVal ips[k]) c)
    (j : Std.Usize) (hj : j0 ≤ j.val) (hjs : j.val ≤ sp.val) :
    exec.any_in_range_loop st rq li wk stack sp target j ⦃ b =>
      b = (ips.drop (j.val - j0)).any (t.inRange ·) ⦄ := by
  rw [exec.any_in_range_loop.eq_1]
  split
  · rename_i hlt
    have hlt' : j.val < sp.val := by scalar_tac
    have hk : j.val - j0 < ips.length := by omega
    obtain ⟨c0, hc0, hcv⟩ := hc (j.val - j0) hk
    rw [show j0 + (j.val - j0) = j.val by omega] at hc0
    step as ⟨c, hcc⟩
    have hc' : stack.val[j.val]? = some c := by rw [hcc]; exact List.getElem?_eq_getElem _
    rw [hc0] at hc'; cases hc'
    have hdrop : ips.drop (j.val - j0) = ips[j.val - j0] :: ips.drop (j.val - j0 + 1) :=
      List.drop_eq_getElem_cons hk
    rw [hdrop]
    refine ip_fields_cell st rq li wk _ _ hcv _ ?_
    intro f hf
    refine WP.spec_bind (ip_in_range_const target f t _ ht hf) ?_
    intro b hb
    subst hb
    split
    · rename_i hin
      simp only [WP.spec_ok, List.any_cons, hin, Bool.true_or]
    · rename_i hin
      simp only [Bool.not_eq_true] at hin
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (any_in_range_loop_spec stack sp target t ht ips j0 hlen hsp hc j1
        (by scalar_tac) (by scalar_tac))
      intro b hb
      rw [hb, show j1.val - j0 = j.val - j0 + 1 by scalar_tac, List.any_cons, hin, Bool.false_or]
  · rename_i hge
    have : sp.val ≤ j.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
termination_by sp.val - j.val
decreasing_by scalar_decr_tac

/-- `op_ip_range` on the cells `stack[base..sp]` holding `vs` (in push order) is Cedar's
    `isInRange` on `vs`. -/
theorem op_ip_range_spec (stack : alloc.vec.Vec prog.Cell) (base sp : Std.Usize)
    {vs : List Value} (hsp : sp.val ≤ stack.length) (hb : base.val ≤ sp.val)
    (hc : CellsO (Mem.ofVecs st rq li wk) vs stack base.val sp.val) :
    exec.op_ip_range st rq li wk stack base sp ⦃ r => HasR (call .isInRange vs) r ⦄ := by
  have hvl := hc.length_eq
  simp only [List.length_take, List.length_drop] at hvl
  have hsp' : sp.val ≤ stack.val.length := hsp
  replace hvl : vs.length = sp.val - base.val := by omega
  unfold exec.op_ip_range
  split
  · have : vs = [] := List.eq_nil_of_length_eq_zero (by simp at hsp; scalar_tac)
    subst this
    simp [exec.fault, HasR, call]
  rename_i hlt
  replace hlt : base.val < sp.val := by scalar_tac
  have hcell : ∀ k (hk : k < vs.length), ∃ c, stack.val[base.val + k]? = some c ∧
      CellO (Mem.ofVecs st rq li wk) vs[k] c := by
    intro k hk
    obtain ⟨hj, hs, h⟩ := hc.get hsp (base.val + k) (by omega) (by omega)
    refine ⟨_, List.getElem?_eq_getElem hs, ?_⟩
    simpa using h
  simp only [exec.all_ip]
  refine WP.spec_bind (all_ip_loop_spec stack sp hsp base hb) ?_
  intro b hb'
  cases b
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte, exec.fault, WP.spec_ok]
    have hn : ¬ ∀ x ∈ vs, ∃ ip, x = ipVal ip := by
      intro hall
      apply (show ¬ (false = true) by simp)
      apply hb'.mpr
      intro j hj hjs c hcj
      obtain ⟨c', hc', hco⟩ := hcell (j - base.val) (by omega)
      rw [show base.val + (j - base.val) = j by omega, hcj] at hc'
      cases hc'
      obtain ⟨ip, hip⟩ := hall (vs[j - base.val]'(by omega)) (List.getElem_mem _)
      rw [hip] at hco
      exact toU8_inj (hco.tag.trans toU8_TAG_IP.symm)
    rw [call_isInRange_nonip hn]
    trivial
  case true =>
    simp only [↓reduceIte]
    have hall : ∀ x ∈ vs, ∃ ip, x = ipVal ip := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨c, hc', hco⟩ := hcell k hk
      have htag := hb'.mp rfl (base.val + k) (by omega) (by omega) c hc'
      have hv : valTag vs[k] = TAG_IP := by rw [← hco.tag, htag, toU8_TAG_IP]
      obtain ⟨ip, hy⟩ := valTag_ip hv
      exact ⟨ip, hy⟩
    obtain ⟨ips, rfl⟩ := ips_of vs hall
    simp only [List.length_map] at hvl
    rcases ips with _ | ⟨t, rest⟩
    · simp at hvl; omega
    simp only [List.length_cons] at hvl
    obtain ⟨c0, hc0, hcv0⟩ := hcell 0 (by simp)
    simp only [Nat.add_zero] at hc0
    step as ⟨c, hcc⟩
    have hc' : stack.val[base.val]? = some c := by rw [hcc]; exact List.getElem?_eq_getElem _
    rw [hc0] at hc'; cases hc'
    refine ip_fields_cell st rq li wk c0 t (by simpa using hcv0) _ ?_
    intro f hf
    step as ⟨i1, hi1⟩
    simp only [exec.any_in_range]
    refine WP.spec_bind (any_in_range_loop_spec st rq li wk stack sp f t hf rest (base.val + 1)
      (by omega) hsp ?_ i1 (by omega) (by omega)) ?_
    · intro k hk
      obtain ⟨c, h1, h2⟩ := hcell (k + 1) (by simp; omega)
      exact ⟨c, by rw [← h1]; congr 1; omega, by simpa using h2⟩
    intro b1 hb1
    rw [hi1, Nat.sub_self, List.drop_zero] at hb1
    subst hb1
    simp only [WP.spec_ok]
    rcases rest with _ | ⟨r, rs⟩
    · rw [show List.map ipVal [t] = [ipVal t] from rfl, call_isInRange_one]; trivial
    · rw [call_isInRange_ips]; rfl
end IpRange

theorem stepSim_ipRange (n : Std.U32) : StepSim (.ext (.isInRange n.val)) (.IpRange n) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  obtain ⟨hpop, hcap⟩ := hwf.effect (a := n) (b := 1#u32) rfl
  rw [exec.exec_step, idx_some hop, bind_ok]
  have hsp := hrel.hsp
  simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.extArity,
    popN_split n.val s.stack (by omega), Cedarx.InstrSem.extCall] at hnf ⊢
  simp only [lift, bind_ok]
  step as ⟨base, hbase⟩
  have hbase' : base.val = sp.val - n.val := by rw [hbase]; simp
  obtain ⟨hc, hcv, hrest, hbl⟩ := hrel.cells (n := n.val) (by omega) hbase'
  refine WP.spec_bind (op_ip_range_spec st rq p.lits wk stack base sp hrel.hle (by omega) hc) ?_
  intro r hr
  refine WP.spec_bind (bool_res_corr (Mem.ofVecs st rq p.lits wk) (hr.boolR (finish_ne_typeError hnf))) ?_
  intro r1 hr1
  exact put_at_frame hr1 hrest hbl
    (by simp only [alloc.vec.Vec.length] at hcap ⊢; simp at hcap; rw [hbase']; omega) hrel.hpc
    (pc_lt_max hop)

end CedarxProofs
