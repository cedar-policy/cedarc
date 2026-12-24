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

import CedarzProofs.Intern
import CedarzSpec.Thm.Reduce

/-!
# The reducer

The kernel's `mk_not`, `mk_and`, `mk_or`, `mk_ite`, `mk_ands` and `facts_and` (`reduce.rs`)
build the terms of the Lean smart constructors `mkNot`, `mkAnd`, `mkOr`, `mkIte`, `mkAnds` and
`guardOf` (`CedarzSpec/Exec/Reduce.lean`). Each spec is about an arena that meets `ArenaOK`:
the invariant of `Intern.lean`, and ids 0 and 1 are `true` and `false`.

A function that returns an id and an arena `t'` is specified by `Built`: `t'` meets `ArenaOK`,
extends `t` (old ids keep their terms) and is full if `t` is; the id decodes in `t'`, and to the
Lean term unless `t'` is full. The arguments may decode to any terms, so the specs also cover
the steps the VM takes after the arena is full.

The Rust facts are oldest-first and the Lean facts newest-first: `facts_and` on facts that
decode to `lf` builds `mkAnds (lf.reverse.map factTerm)`.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-- The arena invariant, and `true` and `false` at ids 0 and 1. -/
structure ArenaOK (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) (t : term.Terms I) : Prop where
  arena : Arena inst view m wk t
  tt : TR (memOf m wk) t.nodes.val 0 (Term.bool true)
  ff : TR (memOf m wk) t.nodes.val 1 (Term.bool false)

/-- `t'` meets the invariant, extends `t` (old ids keep their terms), and is full if `t` is. -/
structure Grows (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) (t t' : term.Terms I) : Prop where
  ok : ArenaOK inst view m wk t'
  ext : ∃ more, t'.nodes.val = t.nodes.val ++ more
  full : t.full = true → t'.full = true

/-- `i` decodes in `t`, to `u` unless `t` is full. -/
def TRf (m : term.Mem) (wk : alloc.vec.Vec Std.U8) (t : term.Terms I) (i : Nat) (u : Term) :
    Prop :=
  ∃ v, TR (memOf m wk) t.nodes.val i v ∧ (t.full = false → v = u)

/-- The result of a function that builds a term: `t'` grows from `t`, and `r` decodes in `t'`,
    to `u` unless `t'` is full.

    The specs take arguments that decode to any terms, so that they also apply once the arena is
    full: the VM goes on running, on ids that no longer mean the terms of `runSym`, and `run_sym`
    fails at the end. -/
structure Built (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (wk : alloc.vec.Vec Std.U8) (t t' : term.Terms I) (r : Std.U32) (u : Term) : Prop where
  grows : Grows inst view m wk t t'
  dec : TRf m wk t' r.val u

theorem Grows.refl {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) : Grows inst view m wk t t :=
  ⟨hA, ⟨[], by simp⟩, id⟩

theorem Grows.trans {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t t' t'' : term.Terms I}
    (h1 : Grows inst view m wk t t') (h2 : Grows inst view m wk t' t'') :
    Grows inst view m wk t t'' := by
  refine ⟨h2.ok, ?_, fun h => h2.full (h1.full h)⟩
  obtain ⟨a, ha⟩ := h1.ext; obtain ⟨b, hb⟩ := h2.ext
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

/-- If the last arena is not full, neither is an earlier one. -/
theorem Grows.not_full {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t t' : term.Terms I}
    (h : Grows inst view m wk t t') (hf : t'.full = false) : t.full = false := by
  cases e : t.full
  · rfl
  · rw [h.full e] at hf; exact hf

theorem Built.refl {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {r : Std.U32}
    {u : Term} (hA : ArenaOK inst view m wk t) (h : TR (memOf m wk) t.nodes.val r.val u) :
    Built inst view m wk t t r u :=
  ⟨Grows.refl hA, u, h, fun _ => rfl⟩

/-- An id of `t` keeps its term in an arena that extends `t`. -/
theorem TR.ext {M : CedarxProofs.Mem} {nodes nodes' : List term.Node} {i : Nat} {u : Term}
    (h : TR M nodes i u) (he : ∃ more, nodes' = nodes ++ more) : TR M nodes' i u := by
  obtain ⟨more, rfl⟩ := he; exact h.append

theorem Grows.tr {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t t' : term.Terms I}
    (h : Grows inst view m wk t t') {i : Nat} {v : Term} (hi : TR (memOf m wk) t.nodes.val i v) :
    TR (memOf m wk) t'.nodes.val i v :=
  hi.ext h.ext

theorem ArenaOK.intern (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
    {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {n : term.Node} {u : Term}
    (hA : ArenaOK inst view m wk t) (hn : NodeR (memOf m wk) (TR (memOf m wk) t.nodes.val) n u)
    {k : Std.U32} {t' : term.Terms I} (h : term.intern inst m wk t n = ok (k, t')) :
    Built inst view m wk t t' k u := by
  obtain ⟨h1, h2, h3, h4⟩ := intern_spec hplat hS hA.arena hn h
  refine ⟨⟨⟨h2, hA.tt.ext h3, hA.ff.ext h3⟩, h3, h4⟩, ?_⟩
  rcases h1 with h1 | ⟨rfl, hf⟩
  · exact ⟨u, h1, fun _ => rfl⟩
  · exact ⟨_, by simpa [term.FALSE] using hA.ff.ext h3, fun e => by rw [hf] at e; cases e⟩

/-! ### Reading a node -/

theorem as_lit_some {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) :
    term.as_lit t x = ok (match t.nodes.val[x.val]'hx.lt with
      | .Lit c => some c
      | _ => none) := by
  unfold term.as_lit
  have hl := hx.lt
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte, index_cast_ok t.nodes _ hl]
  split <;> rename_i heq <;> simp [heq]

/-- `as_bool` is `Term.asBool?`. -/
theorem as_bool_eq {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {x : Std.U32}
    {u : Term} (hx : TR (memOf m wk) t.nodes.val x.val u) : term.as_bool t x = ok u.asBool? := by
  unfold term.as_bool
  rw [as_lit_some hx, bind_ok]
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn ⊢
  cases hn
  case lit c v h1 h2 =>
    simp only
    by_cases hb : valTag v = TAG_BOOL
    · obtain ⟨b, rfl⟩ := valTag_bool hb
      simp only [CellO, CellR] at h1
      have htag : c.tag = mem.TAG_BOOL := by
        apply UScalar.eq_of_val_eq; rw [h1.1]; simp [mem.TAG_BOOL]
      simp only [htag, ↓reduceIte, Term.asBool?]
      cases b <;> simp_all [bne, UScalar.eq_equiv]
    · have htag : c.tag ≠ mem.TAG_BOOL := by
        intro e; apply hb; rw [← h1.tag, e, toU8_TAG_BOOL]
      simp only [htag, ↓reduceIte]
      rcases v with ⟨⟨_⟩ | _ | _ | _⟩ | _ | _ | _ <;> simp_all [Term.asBool?, valTag]
  all_goals simp [Term.asBool?]

theorem term_beq_iff {a b : Term} : (a == b) = true ↔ a = b :=
  ⟨Cedarz.Thm.beq_eq, fun e => e ▸ Cedarz.Thm.Term.beq_refl a⟩

theorem term_beq_false {a b : Term} : (a == b) = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, term_beq_iff]

/-! ### Clones -/

theorem clone_vec_ok {T : Type} (ci : core.clone.Clone T) (hci : ∀ x, ci.clone x = ok x)
    {v w : alloc.vec.Vec T} (h : alloc.vec.CloneVec.clone ci v = ok w) : w = v := by
  unfold alloc.vec.CloneVec.clone Slice.clone at h
  obtain ⟨l, hl, hP⟩ := spec_exists (List.clone_spec (clone := ci.clone) (l := v.slice.val)
    (fun x _ => hci x))
  simp [hl] at h
  subst h
  apply alloc.vec.Vec.ext
  simp [hP.1]

theorem clone_sop_ok {o o' : term.SOp} (h : term.SOp.Insts.CoreCloneClone.clone o = ok o') :
    o' = o := by
  cases o <;> simp only [term.SOp.Insts.CoreCloneClone.clone, ok.injEq, lift, bind_ok] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
       simp only [ok.injEq] at h; subst h
       rw [clone_vec_ok _ (fun _ => rfl) hv])
    | (simp only [ok.injEq] at h; subst h; rfl)

/-! ### Reading a node -/

theorem is_lit_eq {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) : term.is_lit t x = ok u.isLit := by
  unfold term.is_lit
  rw [as_lit_some hx, bind_ok]
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn ⊢
  cases hn <;> rfl

/-- What `eq_args` reads from a node. -/
def eqArgsOf : term.Node → Option (Std.U32 × Std.U32)
  | .App .Eq ts => match ts.val with
    | [y, z] => some (y, z)
    | _ => none
  | _ => none

/-- What `not_arg` reads from a node. -/
def notArgOf : term.Node → Option Std.U32
  | .Not c => some c
  | _ => none

theorem eq_args_eq {t : term.Terms I} {x : Std.U32} (hl : x.val < t.nodes.val.length) :
    term.eq_args t x = ok (eqArgsOf (t.nodes.val[x.val]'hl)) := by
  unfold term.eq_args
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte, index_cast_ok t.nodes _ hl]
  generalize t.nodes.val[x.val]'hl = nd
  rcases nd with c | n | ⟨n, ty⟩ | ⟨n, fs⟩ | fs | ts | ⟨o, ts⟩ |
    ⟨o, ts, er⟩ | ⟨a, b, c⟩ | a | ⟨a, b⟩ | ⟨a, b⟩
  all_goals try rfl
  cases o
  all_goals try rfl
  simp only [eqArgsOf]
  split
  · rename_i h2
    have h2' : ts.val.length = 2 := by
      have := congrArg UScalar.val h2; simpa [alloc.vec.Vec.len_val] using this
    rw [index_ok ts _ (by simp; omega), bind_ok, index_ok ts _ (by simp; omega)]
    obtain ⟨y, z, hyz⟩ := List.length_eq_two.mp h2'
    simp [hyz]
  · rename_i h2
    rcases hts : ts.val with _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩ <;> try rfl
    exfalso; apply h2; apply UScalar.eq_of_val_eq; simp [hts]

theorem not_arg_eq {t : term.Terms I} {x : Std.U32} (hl : x.val < t.nodes.val.length) :
    term.not_arg t x = ok (notArgOf (t.nodes.val[x.val]'hl)) := by
  unfold term.not_arg
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte, index_cast_ok t.nodes _ hl]
  generalize t.nodes.val[x.val]'hl = nd
  rcases nd with c | n | ⟨n, ty⟩ | ⟨n, fs⟩ | fs | ts | ⟨o, ts⟩ |
    ⟨o, ts, er⟩ | ⟨a, b, c⟩ | a | ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

/-- `eq_args`: the two operands of an `==` term. -/
theorem eq_args_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option (Std.U32 × Std.U32)}
    (h : term.eq_args t x = ok r) :
    match (generalizing := false) r with
    | some (y, z) => ∃ ty tz, u = .app .eqcell [ty, tz] ∧ TR M t.nodes.val y.val ty ∧
        TR M t.nodes.val z.val tz
    | none => ∀ ty tz, u ≠ .app .eqcell [ty, tz] := by
  rw [eq_args_eq hx.lt, ok.injEq] at h
  subst h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn
  cases hn
  case app o lo ts lts ho hts =>
    cases ho
    case eq =>
      simp only [eqArgsOf]
      match hts' : ts.val, lts, hts with
      | [y, z], [ty, tz], .cons hy (.cons hz .nil) => exact ⟨ty, tz, rfl, hy, hz⟩
      | [], [], _ => intro ty tz e; cases e
      | [_], [_], _ => intro ty tz e; cases e
      | _ :: _ :: _ :: _, _ :: _ :: _ :: _, _ => intro ty tz e; cases e
    all_goals (intro ty tz e; cases e)
  all_goals (intro ty tz e; cases e)

/-- `not_arg`: the operand of a `!` term. -/
theorem not_arg_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option Std.U32} (h : term.not_arg t x = ok r) :
    match (generalizing := false) r with
    | some c => ∃ tc, u = .not tc ∧ TR M t.nodes.val c.val tc
    | none => ∀ tc, u ≠ .not tc := by
  rw [not_arg_eq hx.lt, ok.injEq] at h
  subst h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn
  cases hn
  case not c tc hc => exact ⟨tc, rfl, hc⟩
  all_goals (intro tc e; cases e)

/-! ### The nodes the reducer reads -/

theorem and_args_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option (Std.U32 × Std.U32)}
    (h : reduce.and_args t x = ok r) :
    match (generalizing := false) r with
    | some (y, z) => ∃ ty tz, u = .and ty tz ∧ TR M t.nodes.val y.val ty ∧
        TR M t.nodes.val z.val tz
    | none => ∀ ty tz, u ≠ .and ty tz := by
  have hl := hx.lt
  unfold reduce.and_args at h
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn <;> simp only [ok.injEq] at h <;> subst h
  case and a b ta tb ha hb => exact ⟨ta, tb, rfl, ha, hb⟩
  all_goals (intro ty tz e; cases e)

theorem or_args_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option (Std.U32 × Std.U32)}
    (h : reduce.or_args t x = ok r) :
    match (generalizing := false) r with
    | some (y, z) => ∃ ty tz, u = .or ty tz ∧ TR M t.nodes.val y.val ty ∧
        TR M t.nodes.val z.val tz
    | none => ∀ ty tz, u ≠ .or ty tz := by
  have hl := hx.lt
  unfold reduce.or_args at h
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn <;> simp only [ok.injEq] at h <;> subst h
  case or a b ta tb ha hb => exact ⟨ta, tb, rfl, ha, hb⟩
  all_goals (intro ty tz e; cases e)

theorem ite_args_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option (Std.U32 × Std.U32 × Std.U32)}
    (h : reduce.ite_args t x = ok r) :
    match (generalizing := false) r with
    | some (c, y, z) => ∃ tc ty tz, u = .ite tc ty tz ∧ TR M t.nodes.val c.val tc ∧
        TR M t.nodes.val y.val ty ∧ TR M t.nodes.val z.val tz
    | none => ∀ tc ty tz, u ≠ .ite tc ty tz := by
  have hl := hx.lt
  unfold reduce.ite_args at h
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn <;> simp only [ok.injEq] at h <;> subst h
  case ite a b c ta tb tc ha hb hc => exact ⟨ta, tb, tc, rfl, ha, hb, hc⟩
  all_goals (intro tc ty tz e; cases e)

theorem app_not_arg_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option Std.U32} (h : reduce.app_not_arg t x = ok r) :
    match (generalizing := false) r with
    | some y => ∃ ty, u = .app .notbol [ty] ∧ TR M t.nodes.val y.val ty
    | none => ∀ ty, u ≠ .app .notbol [ty] := by
  have hl := hx.lt
  unfold reduce.app_not_arg at h
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn
  case app o lo ts lts ho hts =>
    cases ho
    case not =>
      simp only at h
      split at h
      · rename_i h1
        have h1' : ts.val.length = 1 := by
          have := congrArg UScalar.val h1; simpa [alloc.vec.Vec.len_val] using this
        rw [index_ok ts _ (by simp; omega), bind_ok, ok.injEq] at h
        subst h
        obtain ⟨y, hy1⟩ := List.length_eq_one_iff.mp h1'
        rw [hy1] at hts
        cases hts with
        | cons hy hrest =>
          cases hrest
          simp only [hy1]
          exact ⟨_, rfl, hy⟩
      · rename_i h1
        simp only [ok.injEq] at h; subst h
        intro ty e
        simp only [Term.app.injEq, true_and] at e; subst e
        apply h1; apply UScalar.eq_of_val_eq
        have := hts.length_eq; simp at this ⊢; omega
    all_goals (simp only [ok.injEq] at h; subst h; intro ty e; cases e)
  all_goals (simp only [ok.injEq] at h; subst h; intro ty e; cases e)

theorem fails_of_spec {t : term.Terms I} {x : Std.U32} {M : CedarxProofs.Mem} {u : Term}
    (hx : TR M t.nodes.val x.val u)
    {r : Option (term.SOp × alloc.vec.Vec Std.U32 × prog.CedarError)}
    (h : reduce.fails_of t x = ok r) :
    match (generalizing := false) r with
    | some (o, ts, e) => ∃ lo lts, u = .fails lo lts (toCedarError e) ∧ OpR o lo ∧
        IdsR (TR M t.nodes.val) ts.val lts
    | none => ∀ lo lts le, u ≠ .fails lo lts le := by
  have hl := hx.lt
  unfold reduce.fails_of at h
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl] at h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn h
  cases hn
  case fails o lo ts lts er ho hts =>
    obtain ⟨o', ho', h⟩ := bind_eq_ok.mp h
    obtain ⟨ts', hts', h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq] at h; subst h
    rw [clone_sop_ok ho', clone_vec_ok _ (fun _ => rfl) hts']
    exact ⟨lo, lts, rfl, ho, hts⟩
  all_goals (simp only [ok.injEq] at h; subst h; intro lo lts le e; cases e)

theorem op_bool_res_eq {o : term.SOp} {lo : Cedarz.Op} (h : OpR o lo) :
    reduce.op_bool_res o = ok lo.boolRes := by
  cases h <;> rfl

theorem is_bool_eq {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {x : Std.U32}
    {u : Term} (hx : TR (memOf m wk) t.nodes.val x.val u) : reduce.is_bool t x = ok u.isBool := by
  have hl := hx.lt
  unfold reduce.is_bool
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl]
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn ⊢
  cases hn
  case lit c v h1 h2 =>
    simp only
    by_cases hb : valTag v = TAG_BOOL
    · obtain ⟨b, rfl⟩ := valTag_bool hb
      simp only [CellO, CellR] at h1
      have htag : c.tag = mem.TAG_BOOL := by
        apply UScalar.eq_of_val_eq; rw [h1.1]; simp [mem.TAG_BOOL]
      simp [htag, Cedarz.Term.isBool]
    · have htag : c.tag ≠ mem.TAG_BOOL := by
        intro e; apply hb; rw [← h1.tag, e, toU8_TAG_BOOL]
      simp only [htag, decide_false]
      rcases v with ⟨⟨_⟩ | _ | _ | _⟩ | _ | _ | _ <;> simp_all [Cedarz.Term.isBool, valTag]
  case app o lo ts lts ho _ => simp [op_bool_res_eq ho, Cedarz.Term.isBool]
  all_goals rfl

/-- `a` and the term of `b`: an option of an id and an option of a term. -/
def OptR (C : Nat → Term → Prop) : Option Std.U32 → Option Term → Prop
  | some y, some v => C y.val v
  | none, none => True
  | _, _ => False

theorem negOf?_eqcell_false (a : Term) :
    (Term.app .eqcell [a, Term.bool false]).negOf? = if a.isBool then some a else none := by
  simp [Cedarz.Term.negOf?, Term.bool]

theorem negOf?_eqcell_ne {a b : Term} (hb : b ≠ Term.bool false) :
    (Term.app .eqcell [a, b]).negOf? = none := by
  unfold Cedarz.Term.negOf?
  split <;> simp_all [Term.bool]

theorem negOf?_notbol (a : Term) :
    (Term.app .notbol [a]).negOf? = if a.isBool then some a else none := by
  simp [Cedarz.Term.negOf?]

end CedarzProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

theorem ArenaOK.false'' {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) :
    TR (memOf m wk) t.nodes.val term.FALSE.val (Term.bool false) := by
  simpa [term.FALSE] using hA.ff

theorem neg_of_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) {x : Std.U32} {u : Term}
    (hx : TR (memOf m wk) t.nodes.val x.val u) {r : Option Std.U32}
    (h : reduce.neg_of t x = ok r) : OptR (TR (memOf m wk) t.nodes.val) r u.negOf? := by
  unfold reduce.neg_of at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hno := not_arg_spec hx ho
  cases o with
  | some c =>
    simp only [ok.injEq] at h; subst h
    obtain ⟨tc, rfl, hc⟩ := hno
    exact hc
  | none =>
    simp only at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
    have heq := eq_args_spec hx ho1
    cases o1 with
    | some p =>
      rcases p with ⟨y, z⟩
      obtain ⟨ty, tz, rfl, hy, hz⟩ := heq
      change (if z = term.FALSE then
          (do
            let b ← reduce.is_bool t y
            if b = true then ok (some y) else ok none)
        else ok none) = ok r at h
      have hzf := hA.arena.canon.id_iff hz hA.false''
      by_cases hz' : z = term.FALSE
      · rw [if_pos hz'] at h
        rw [is_bool_eq hy, bind_ok] at h
        rw [hzf.mp hz', negOf?_eqcell_false]
        cases hbt : ty.isBool <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h <;>
          subst h <;> simp [OptR, hy]
      · rw [if_neg hz', ok.injEq] at h; subst h
        rw [negOf?_eqcell_ne (fun e => hz' (hzf.mpr e))]; trivial
    | none =>
      simp only at h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
      have hnot := app_not_arg_spec hx ho2
      cases o2 with
      | some w =>
        obtain ⟨tw, rfl, hw⟩ := hnot
        dsimp only at h
        rw [is_bool_eq hw, bind_ok] at h
        rw [negOf?_notbol]
        cases hbt : tw.isBool <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h <;>
          subst h <;> simp [OptR, hw]
      | none =>
        simp only [ok.injEq] at h; subst h
        have : u.negOf? = none := by
          unfold Cedarz.Term.negOf?
          split
          · exact absurd rfl (hno _)
          · exact absurd rfl (heq _ _)
          · exact absurd rfl (hnot _)
          · rfl
        rw [this]; trivial

theorem is_some_eq_eq {C : Nat → Term → Prop} (hC : Canon C) {r : Option Std.U32}
    {o : Option Term} (hr : OptR C r o) {b : Std.U32} {tb : Term} (hb : C b.val tb) :
    reduce.is_some_eq r b = ok (o == some tb) := by
  cases r <;> cases o <;> simp only [OptR] at hr
  · rfl
  · rename_i y v
    simp only [reduce.is_some_eq, ok.injEq, Option.some_beq_some]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff, term_beq_iff]
    exact hC.id_iff hr hb

theorem compl_eq {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) {a b : Std.U32} {ta tb : Term}
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Bool} (h : reduce.compl t a b = ok r) : r = Cedarz.compl ta tb := by
  unfold reduce.compl at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have h1 := is_some_eq_eq hA.arena.canon (neg_of_spec hA ha ho) hb
  rw [h1, bind_ok] at h
  unfold Cedarz.compl
  split at h
  · rename_i e; simp only [ok.injEq] at h; subst h; simp [e]
  · rename_i e
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
    rw [is_some_eq_eq hA.arena.canon (neg_of_spec hA hb ho1) ha, ok.injEq] at h
    subst h; simp [e]

theorem err_ne_spec (e f : prog.CedarError) :
    (do let i ← term.err_code e; let i1 ← term.err_code f; ok (i != i1) : Std.Result Bool) =
      ok (toCedarError e != toCedarError f) := by
  cases e <;> cases f <;> simp [term.err_code, toCedarError] <;> decide

theorem excl_eq {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) {a b : Std.U32} {ta tb : Term}
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Bool} (h : reduce.excl t a b = ok r) : r = Cedarz.excl ta tb := by
  unfold reduce.excl at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
  have hc' := compl_eq hA ha hb hc; subst hc'
  unfold Cedarz.excl
  split at h
  · rename_i e; simp only [ok.injEq] at h; subst h; simp [e]
  · rename_i e
    simp only [Bool.not_eq_true] at e
    simp only [e, Bool.false_or]
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
    have hfa := fails_of_spec ha ho
    have hfb := fails_of_spec hb ho1
    cases o with
    | none =>
      simp only [ok.injEq] at h; subst h
      split
      · rename_i lo lts le p us f; exact absurd rfl (hfa lo lts le)
      · rfl
    | some t1 =>
      cases o1 with
      | none =>
        simp only [ok.injEq] at h; subst h
        split
        · rename_i lo lts le p us f; exact absurd rfl (hfb p us f)
        · rfl
      | some t2 =>
        obtain ⟨o2, ts, er⟩ := t1
        obtain ⟨p, us, f⟩ := t2
        obtain ⟨lo, lts, rfl, hlo, hlts⟩ := hfa
        obtain ⟨lp, lus, rfl, hlp, hlus⟩ := hfb
        simp only at h ⊢
        obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
        have hb2' := spec_ok_imp (op_eq_spec o2 p) hb2
        rw [OpR.eq_iff hlo hlp] at hb2'
        have hids := IdsR.eq_iff hA.arena.canon hlts hlus
        by_cases hop : lo = lp
        · have : b2 = true := hb2'.mpr hop
          subst this
          simp only [↓reduceIte] at h
          obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
          have hb3' := spec_ok_imp (ids_eq_spec ts us) hb3
          by_cases hts : lts = lus
          · have : b3 = true := hb3'.mpr (vec_ext (hids.mpr hts))
            subst this
            simp only [↓reduceIte, err_ne_spec, ok.injEq] at h
            subst h; simp [hop, hts]
          · have : b3 = false := by
              cases b3
              · rfl
              · exact absurd (hids.mp (congrArg (·.val) (hb3'.mp rfl))) hts
            subst this
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
            subst h; simp [hts]
        · have : b2 = false := by cases b2; rfl; exact absurd (hb2'.mp rfl) hop
          subst this
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          subst h; simp [hop]

theorem implies_eq {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) {a b : Std.U32} {ta tb : Term}
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Bool} (h : reduce.implies t a b = ok r) : r = Cedarz.implies ta tb := by
  unfold reduce.implies at h
  unfold Cedarz.implies
  have hab := hA.arena.canon.id_iff ha hb
  split at h
  · rename_i e; simp only [ok.injEq] at h; subst h
    rw [hab.mp e]; simp [term_beq_iff.mpr rfl]
  · rename_i e
    have hne : (ta == tb) = false := term_beq_false.mpr (fun e' => e (hab.mpr e'))
    simp only [hne, Bool.false_or]
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hn := neg_of_spec hA hb ho
    cases o <;> cases hv : tb.negOf? <;> rw [hv] at hn <;> simp only [OptR] at hn
    · simp only [ok.injEq] at h; exact h.symm
    · rename_i y v
      exact excl_eq hA ha hn h

end CedarzProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

theorem asBool?_some {u : Term} {b : Bool} (h : u.asBool? = some b) : u = Term.bool b := by
  match u, h with
  | .lit (.prim (.bool c)), h => simp_all [Term.asBool?, Term.bool]

theorem tbool_ok (b : Bool) : term.tbool b = ok (if b then term.TRUE else term.FALSE) := by
  unfold term.tbool; cases b <;> rfl

theorem ArenaOK.bool {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) (b : Bool) :
    TR (memOf m wk) t.nodes.val (if b then term.TRUE else term.FALSE).val (Term.bool b) := by
  cases b
  · simpa [term.FALSE] using hA.ff
  · simpa [term.TRUE] using hA.tt

theorem ArenaOK.true' {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) : TR (memOf m wk) t.nodes.val term.TRUE.val (Term.bool true) :=
  by simpa using hA.bool true

theorem ArenaOK.false' {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    (hA : ArenaOK inst view m wk t) :
    TR (memOf m wk) t.nodes.val term.FALSE.val (Term.bool false) :=
  by simpa using hA.bool false

theorem usize_pred (i : Std.Usize) (h : 0 < i.val) :
    ∃ j : Std.Usize, i - 1#usize = ok j ∧ j.val = i.val - 1 := by
  obtain ⟨j, hj, hv⟩ := spec_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by simp; omega))
  simp at hv
  exact ⟨j, hj, hv.1⟩

/-! ### The lists `mk_or` walks -/

theorem IdsR.append {C : Nat → Term → Prop} {a b : List Std.U32} {la lb : List Term}
    (h1 : IdsR C a la) (h2 : IdsR C b lb) : IdsR C (a ++ b) (la ++ lb) := by
  unfold IdsR at *
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem IdsR.eraseIdx {C : Nat → Term → Prop} {a : List Std.U32} {la : List Term} (j : Nat)
    (h : IdsR C a la) : IdsR C (a.eraseIdx j) (la.eraseIdx j) := by
  unfold IdsR at *
  induction h generalizing j with
  | nil => simp
  | cons hx h ih =>
    cases j with
    | zero => simpa using h
    | succ j => simpa using List.Forall₂.cons (R := fun (j : Std.U32) (t : Term) => C j.val t) hx (ih j)

theorem IdsR.drop {C : Nat → Term → Prop} {a : List Std.U32} {la : List Term} (j : Nat)
    (h : IdsR C a la) : IdsR C (a.drop j) (la.drop j) := by
  unfold IdsR at *
  induction h generalizing j with
  | nil => simp
  | cons hx h ih =>
    cases j with
    | zero => exact .cons hx h
    | succ j => simpa using ih j

theorem IdsR.take {C : Nat → Term → Prop} {a : List Std.U32} {la : List Term}
    (h : IdsR C a la) (j : Nat) : IdsR C (a.take j) (la.take j) := by
  unfold IdsR at *
  induction h generalizing j with
  | nil => simp
  | cons hx h ih =>
    cases j with
    | zero => simp
    | succ j => simpa using List.Forall₂.cons (R := fun (j : Std.U32) (t : Term) => C j.val t) hx (ih j)

theorem spine_eq : reduce.SPINE.val = Cedarz.spine := by unfold reduce.SPINE; rfl

theorem conjs_zero (t : Term) : Cedarz.conjs 0 t = [t] := by cases t <;> rfl

theorem disjs_zero (t : Term) : Cedarz.disjs 0 t = [t] := by cases t <;> rfl

theorem conjs_succ_ne {k : Nat} {t : Term} (h : ∀ x y, t ≠ .and x y) :
    Cedarz.conjs (k + 1) t = [t] := by
  cases t <;> try rfl
  exact absurd rfl (h _ _)

theorem disjs_succ_ne {k : Nat} {t : Term} (h : ∀ x y, t ≠ .or x y) :
    Cedarz.disjs (k + 1) t = [t] := by
  cases t <;> try rfl
  exact absurd rfl (h _ _)

section Lists
variable {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}

theorem conjs_loop_stop {out : alloc.vec.Vec Std.U32} {cur : Std.U32} {res}
    (h : reduce.conjs_loop t out cur 0#usize = ok res) : res = (out, cur) := by
  rw [reduce.conjs_loop] at h
  simp only [gt_iff_lt, UScalar.lt_equiv] at h
  simp at h; exact h.symm

theorem disjs_loop_stop {out : alloc.vec.Vec Std.U32} {cur : Std.U32} {res}
    (h : reduce.disjs_loop t out cur 0#usize = ok res) : res = (out, cur) := by
  rw [reduce.disjs_loop] at h
  simp only [gt_iff_lt, UScalar.lt_equiv] at h
  simp at h; exact h.symm

theorem conjs_loop_spec :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U32) (cur : Std.U32) (n : Std.Usize) (lo : List Term)
      (tc : Term), n.val = k → IdsR (TR (memOf m wk) t.nodes.val) out.val lo →
      TR (memOf m wk) t.nodes.val cur.val tc →
      ∀ {res}, reduce.conjs_loop t out cur n = ok res →
        IdsR (TR (memOf m wk) t.nodes.val) (res.1.val ++ [res.2]) (lo ++ Cedarz.conjs k tc) := by
  intro k
  induction k with
  | zero =>
    intro out cur n lo tc hk hout hcur res h
    have hn : n = 0#usize := UScalar.eq_of_val_eq (by simp [hk])
    subst hn
    rw [conjs_loop_stop h, conjs_zero]
    exact IdsR.append hout (.cons hcur .nil)
  | succ k ih =>
    intro out cur n lo tc hk hout hcur res h
    rw [reduce.conjs_loop] at h
    have hpos : n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hand := and_args_spec hcur ho
    cases o with
    | none =>
      rw [conjs_loop_stop h, conjs_succ_ne hand]
      exact IdsR.append hout (.cons hcur .nil)
    | some p =>
      obtain ⟨l, r⟩ := p
      obtain ⟨tl, tr, rfl, hl, hr⟩ := hand
      change (do
          let b ← reduce.is_bool t l
          if b then
            (do
              let b1 ← reduce.is_bool t r
              if b1 then
                (do
                  let out1 ← alloc.vec.Vec.push out l
                  let n1 ← n - 1#usize
                  reduce.conjs_loop t out1 r n1)
              else reduce.conjs_loop t out cur 0#usize)
          else reduce.conjs_loop t out cur 0#usize) = ok res at h
      rw [is_bool_eq hl, bind_ok] at h
      simp only [Cedarz.conjs]
      cases hbl : tl.isBool
      · simp only [hbl, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h ⊢
        rw [conjs_loop_stop h]; exact IdsR.append hout (.cons hcur .nil)
      · simp only [hbl, ↓reduceIte, Bool.true_and] at h ⊢
        rw [is_bool_eq hr, bind_ok] at h
        cases hbr : tr.isBool
        · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [conjs_loop_stop h]; exact IdsR.append hout (.cons hcur .nil)
        · simp only [hbr, ↓reduceIte] at h ⊢
          obtain ⟨out1, hpush, h⟩ := bind_eq_ok.mp h
          obtain ⟨n1, hn1, hn1v⟩ := usize_pred n (by omega)
          rw [hn1, bind_ok] at h
          have := ih out1 r n1 (lo ++ [tl]) tr (by omega)
            (by rw [push_ok hpush]; exact IdsR.append hout (.cons hl .nil)) hr h
          simpa using this

theorem disjs_loop_spec :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U32) (cur : Std.U32) (n : Std.Usize) (lo : List Term)
      (tc : Term), n.val = k → IdsR (TR (memOf m wk) t.nodes.val) out.val lo →
      TR (memOf m wk) t.nodes.val cur.val tc →
      ∀ {res}, reduce.disjs_loop t out cur n = ok res →
        IdsR (TR (memOf m wk) t.nodes.val) (res.1.val ++ [res.2]) (lo ++ Cedarz.disjs k tc) := by
  intro k
  induction k with
  | zero =>
    intro out cur n lo tc hk hout hcur res h
    have hn : n = 0#usize := UScalar.eq_of_val_eq (by simp [hk])
    subst hn
    rw [disjs_loop_stop h, disjs_zero]
    exact IdsR.append hout (.cons hcur .nil)
  | succ k ih =>
    intro out cur n lo tc hk hout hcur res h
    rw [reduce.disjs_loop] at h
    have hpos : n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hor := or_args_spec hcur ho
    cases o with
    | none =>
      rw [disjs_loop_stop h, disjs_succ_ne hor]
      exact IdsR.append hout (.cons hcur .nil)
    | some p =>
      obtain ⟨l, r⟩ := p
      obtain ⟨tl, tr, rfl, hl, hr⟩ := hor
      change (do
          let b ← reduce.is_bool t l
          if b then
            (do
              let b1 ← reduce.is_bool t r
              if b1 then
                (do
                  let out1 ← alloc.vec.Vec.push out r
                  let n1 ← n - 1#usize
                  reduce.disjs_loop t out1 l n1)
              else reduce.disjs_loop t out cur 0#usize)
          else reduce.disjs_loop t out cur 0#usize) = ok res at h
      rw [is_bool_eq hl, bind_ok] at h
      simp only [Cedarz.disjs]
      cases hbl : tl.isBool
      · simp only [hbl, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h ⊢
        rw [disjs_loop_stop h]; exact IdsR.append hout (.cons hcur .nil)
      · simp only [hbl, ↓reduceIte, Bool.true_and] at h ⊢
        rw [is_bool_eq hr, bind_ok] at h
        cases hbr : tr.isBool
        · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [disjs_loop_stop h]; exact IdsR.append hout (.cons hcur .nil)
        · simp only [hbr, ↓reduceIte] at h ⊢
          obtain ⟨out1, hpush, h⟩ := bind_eq_ok.mp h
          obtain ⟨n1, hn1, hn1v⟩ := usize_pred n (by omega)
          rw [hn1, bind_ok] at h
          have := ih out1 l n1 (lo ++ [tr]) tl (by omega)
            (by rw [push_ok hpush]; exact IdsR.append hout (.cons hr .nil)) hl h
          simpa using this

theorem conjs_spec {x : Std.U32} {u : Term} (hx : TR (memOf m wk) t.nodes.val x.val u)
    {cs : alloc.vec.Vec Std.U32} (h : reduce.conjs t x = ok cs) :
    IdsR (TR (memOf m wk) t.nodes.val) cs.val (Cedarz.conjs Cedarz.spine u) := by
  unfold reduce.conjs at h
  obtain ⟨⟨out, cur⟩, hl, h⟩ := bind_eq_ok.mp h
  have := conjs_loop_spec _ _ _ _ [] u spine_eq (by simp [IdsR]) hx hl
  rw [push_ok h]; simpa using this

theorem disjs_spec {x : Std.U32} {u : Term} (hx : TR (memOf m wk) t.nodes.val x.val u)
    {ds : alloc.vec.Vec Std.U32} (h : reduce.disjs t x = ok ds) :
    IdsR (TR (memOf m wk) t.nodes.val) ds.val (Cedarz.disjs Cedarz.spine u) := by
  unfold reduce.disjs at h
  obtain ⟨⟨out, cur⟩, hl, h⟩ := bind_eq_ok.mp h
  have := disjs_loop_spec _ _ _ _ [] u spine_eq (by simp [IdsR]) hx hl
  rw [push_ok h]; simpa using this

theorem IdsR.getElem {C : Nat → Term → Prop} {a : List Std.U32} {la : List Term}
    (h : IdsR C a la) {i : Nat} (hi : i < a.length) :
    ∃ hi' : i < la.length, C (a[i]).val (la[i]) := by
  have hl : a.length = la.length := List.Forall₂.length_eq h
  exact ⟨by omega, List.Forall₂.get h hi (by omega)⟩

theorem any_compl_loop_spec (hA : ArenaOK inst view m wk t) {ds : alloc.vec.Vec Std.U32}
    {lds : List Term} (hds : IdsR (TR (memOf m wk) t.nodes.val) ds.val lds) {b : Std.U32}
    {tb : Term} (hb : TR (memOf m wk) t.nodes.val b.val tb) :
    ∀ (k : Nat) (i : Std.Usize), ds.val.length - i.val = k → ∀ {r},
      reduce.any_compl_loop t ds b i = ok r → r = (lds.drop i.val).any (Cedarz.compl · tb) := by
  have hlen : ds.val.length = lds.length := List.Forall₂.length_eq hds
  intro k
  induction k with
  | zero =>
    intro i hk r h
    rw [reduce.any_compl_loop] at h
    have : ¬ i < alloc.vec.Vec.len ds := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k ih =>
    intro i hk r h
    rw [reduce.any_compl_loop] at h
    have hil : i.val < ds.val.length := by omega
    have hlt : i < alloc.vec.Vec.len ds := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok ds i hil, bind_ok] at h
    obtain ⟨hi', hx⟩ := IdsR.getElem hds hil
    obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
    have hc' := compl_eq hA hx hb hc
    rw [List.drop_eq_getElem_cons hi', List.any_cons]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i3, hi3, hv⟩ := usize_succ i (by have := ds.property; omega)
      rw [hi3, bind_ok] at h
      rw [ih i3 (by omega) h, ← hc', hv]; simp
    · simp only [↓reduceIte, ok.injEq] at h; subst h
      rw [← hc']; simp

theorem any_compl_spec (hA : ArenaOK inst view m wk t) {ds : alloc.vec.Vec Std.U32}
    {lds : List Term} (hds : IdsR (TR (memOf m wk) t.nodes.val) ds.val lds) {b : Std.U32}
    {tb : Term} (hb : TR (memOf m wk) t.nodes.val b.val tb) {r : Bool}
    (h : reduce.any_compl t ds b = ok r) : r = lds.any (Cedarz.compl · tb) := by
  simpa using any_compl_loop_spec hA hds hb _ 0#usize rfl h

theorem drop_eq_iff_cons {α : Type} {a b : List α} {i : Nat} (hi : i < a.length)
    (hj : i < b.length) :
    a.drop i = b.drop i ↔ (a[i] = b[i] ∧ a.drop (i + 1) = b.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]; simp only [List.cons.injEq]

theorem tail_eq_loop_spec (xs ys : alloc.vec.Vec Std.U32) :
    ∀ (k : Nat) (ok1 : Bool) (i : Std.Usize), xs.val.length - i.val = k →
      (ok1 = true → xs.val.length = ys.val.length) → ∀ {r},
      reduce.tail_eq_loop xs ys ok1 i = ok r →
        r = (ok1 && decide (xs.val.drop i.val = ys.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hl r h
    rw [reduce.tail_eq_loop] at h
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
    · have : ¬ i < alloc.vec.Vec.len xs := by rw [lt_len]; omega
      simp only [↓reduceIte, this, ok.injEq] at h; subst h
      have := hl rfl
      simp [List.drop_eq_nil_of_le (show xs.val.length ≤ i.val by omega),
        List.drop_eq_nil_of_le (show ys.val.length ≤ i.val by omega)]
  | succ k ih =>
    intro ok1 i hk hl r h
    rw [reduce.tail_eq_loop] at h
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
    · have hle := hl rfl
      have hil : i.val < xs.val.length := by omega
      have hlt : i < alloc.vec.Vec.len xs := (lt_len _ _).mpr hil
      simp only [↓reduceIte, hlt, index_ok xs i hil, bind_ok,
        index_ok ys i (by omega)] at h
      obtain ⟨i4, hi4, hv⟩ := usize_succ i (by have := xs.property; omega)
      obtain ⟨ok2, hok2, h⟩ := bind_eq_ok.mp h
      have hok2' : ok2 = decide (xs.val[i.val] = ys.val[i.val]) := by
        split at hok2
        · rename_i hne; simp only [ok.injEq] at hok2; subst hok2
          simp only [bne_iff_ne, ne_eq] at hne; exact (decide_eq_false hne).symm
        · rename_i hne; simp only [ok.injEq] at hok2; subst hok2
          simp only [bne_iff_ne, ne_eq, not_not] at hne; exact (decide_eq_true hne).symm
      rw [hi4, bind_ok] at h
      rw [ih ok2 i4 (by omega) (fun _ => hle) h, hv, hok2']
      have hd := drop_eq_iff_cons (a := xs.val) (b := ys.val) hil (by omega)
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.true_and]
      exact hd.symm

theorem tail_eq_spec (xs ys : alloc.vec.Vec Std.U32) (j : Std.Usize) {r : Bool}
    (h : reduce.tail_eq xs ys j = ok r) :
    r = decide (xs.val.length = ys.val.length ∧ xs.val.drop j.val = ys.val.drop j.val) := by
  unfold reduce.tail_eq at h
  have hlen : (alloc.vec.Vec.len xs = alloc.vec.Vec.len ys) ↔ xs.val.length = ys.val.length := by
    constructor
    · intro e; have := congrArg UScalar.val e; simpa [alloc.vec.Vec.len_val] using this
    · intro e; apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len_val, e]
  rw [tail_eq_loop_spec xs ys _ _ j rfl (fun e => hlen.mp (of_decide_eq_true e)) h]
  by_cases e : xs.val.length = ys.val.length
  · simp [hlen.mpr e, e]
  · simp [show ¬ alloc.vec.Vec.len xs = alloc.vec.Vec.len ys from fun e' => e (hlen.mp e'), e]

theorem without_loop_spec (xs : alloc.vec.Vec Std.U32) (j : Std.Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U32) (i : Std.Usize), xs.val.length - i.val = k →
      i.val ≤ xs.val.length → out.val = (xs.val.take i.val).eraseIdx j.val → ∀ {r},
      reduce.without_loop xs j out i = ok r → r.val = xs.val.eraseIdx j.val := by
  intro k
  induction k with
  | zero =>
    intro out i hk hi hout r h
    rw [reduce.without_loop] at h
    have : ¬ i < alloc.vec.Vec.len xs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [hout, List.take_of_length_le (by omega)]
  | succ k ih =>
    intro out i hk hi hout r h
    rw [reduce.without_loop] at h
    have hil : i.val < xs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len xs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, hv⟩ := usize_succ i (by have := xs.property; omega)
    rw [hi2, bind_ok] at h
    refine ih out1 i2 (by omega) (by omega) ?_ h
    rw [hv, List.take_succ_eq_append_getElem hil]
    by_cases hij : i = j
    · subst hij
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hout1
      subst hout1
      rw [hout, List.eraseIdx_append_of_length_le (by simp),
        List.eraseIdx_of_length_le (show (xs.val.take i.val).length ≤ i.val by simp)]
      have : (xs.val.take i.val).length = i.val := by simp; omega
      simp [this]
    · have hne : (i != j) = true := by simpa using hij
      simp only [hne, ↓reduceIte, index_ok xs i hil, bind_ok] at hout1
      rw [push_ok hout1, hout]
      have hij' : i.val ≠ j.val := fun e => hij (UScalar.eq_of_val_eq e)
      rcases Nat.lt_or_gt_of_ne hij' with hlt' | hgt
      · rw [List.eraseIdx_of_length_le (show (xs.val.take i.val).length ≤ j.val by simp; omega),
          List.eraseIdx_of_length_le (show (xs.val.take i.val ++ [xs.val[i.val]]).length ≤ j.val by
            simp; omega)]
        rfl
      · rw [List.eraseIdx_append_of_lt_length (by simp; omega)]

theorem without_spec (xs : alloc.vec.Vec Std.U32) (j : Std.Usize) {r : alloc.vec.Vec Std.U32}
    (h : reduce.without xs j = ok r) : r.val = xs.val.eraseIdx j.val :=
  without_loop_spec xs j _ _ 0#usize rfl (by simp) (by simp) h

/-- An option of ids and an option of terms. -/
def OptLR (C : Nat → Term → Prop) : Option (alloc.vec.Vec Std.U32) → Option (List Term) → Prop
  | some v, some l => IdsR C v.val l
  | none, none => True
  | _, _ => False

theorem resolve_drop {xs ys : List Term} {i : Nat} (hi : i < xs.length) (hj : i < ys.length) :
    Cedarz.resolve (xs.drop i) (ys.drop i) =
      if xs[i] == ys[i] then (Cedarz.resolve (xs.drop (i + 1)) (ys.drop (i + 1))).map (xs[i] :: ·)
      else if Cedarz.compl xs[i] ys[i] && xs.drop (i + 1) == ys.drop (i + 1) then some (xs.drop (i + 1))
      else none := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj]
  rfl

theorem resolve_loop_spec (hA : ArenaOK inst view m wk t) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR (TR (memOf m wk) t.nodes.val) xs.val lxs)
    (hys : IdsR (TR (memOf m wk) t.nodes.val) ys.val lys) :
    ∀ (k : Nat) (i : Std.Usize), xs.val.length - i.val = k → i.val ≤ xs.val.length → ∀ {r},
      reduce.resolve_loop t xs ys i = ok r →
        OptLR (TR (memOf m wk) t.nodes.val) r
          ((Cedarz.resolve (lxs.drop i.val) (lys.drop i.val)).map (lxs.take i.val ++ ·)) := by
  have hlx : xs.val.length = lxs.length := List.Forall₂.length_eq hxs
  have hly : ys.val.length = lys.length := List.Forall₂.length_eq hys
  have hC := hA.arena.canon
  intro k
  induction k with
  | zero =>
    intro i hk hi r h
    rw [reduce.resolve_loop] at h
    have : ¬ i < alloc.vec.Vec.len xs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (show lxs.length ≤ i.val by omega)]
    simp [Cedarz.resolve, OptLR]
  | succ k ih =>
    intro i hk hi r h
    rw [reduce.resolve_loop] at h
    have hil : i.val < xs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len xs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte] at h
    by_cases hiy : i.val < ys.val.length
    · have hlty : i < alloc.vec.Vec.len ys := (lt_len _ _).mpr hiy
      simp only [hlty, ↓reduceIte, index_ok xs i hil, index_ok ys i hiy, bind_ok] at h
      obtain ⟨hi1, hx⟩ := IdsR.getElem hxs hil
      obtain ⟨hi2, hy⟩ := IdsR.getElem hys hiy
      rw [resolve_drop hi1 hi2]
      have hxy := hC.id_iff hx hy
      obtain ⟨i5, hi5, hv⟩ := usize_succ i (by have := xs.property; omega)
      split at h
      swap
      · rename_i hne
        have he : xs.val[i.val] = ys.val[i.val] := by
          simp only [bne_iff_ne, ne_eq, not_not] at hne; exact hne
        rw [hi5, bind_ok] at h
        have hbeq : (lxs[i.val] == lys[i.val]) = true := term_beq_iff.mpr (hxy.mp he)
        rw [if_pos hbeq, Option.map_map]
        have := ih i5 (by omega) (by omega) h
        rw [hv] at this
        rwa [show ((lxs.take i.val ++ ·) ∘ (lxs[i.val] :: ·)) = (lxs.take (i.val + 1) ++ ·) by
          funext l
          simp only [Function.comp, List.take_succ_eq_append_getElem hi1, List.append_assoc,
            List.singleton_append]]
      · rename_i hne
        have he : ¬ xs.val[i.val] = ys.val[i.val] := by
          simp only [bne_iff_ne, ne_eq] at hne; exact hne
        have hbeq : (lxs[i.val] == lys[i.val]) = false := term_beq_false.mpr (fun e => he (hxy.mpr e))
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
        rw [← compl_eq hA hx hy hc]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; simp [OptLR]
        · simp only [↓reduceIte, hi5, bind_ok] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
          rw [tail_eq_spec xs ys i5 hb1] at h
          have hdrop := IdsR.eq_iff hC (IdsR.drop (i.val + 1) hxs) (IdsR.drop (i.val + 1) hys)
          have hiff : (xs.val.length = ys.val.length ∧ xs.val.drop i5.val = ys.val.drop i5.val) ↔
              lxs.drop (i.val + 1) = lys.drop (i.val + 1) := by
            rw [hv, hdrop]
            constructor
            · exact fun h => h.2
            · intro e; refine ⟨?_, e⟩
              have := congrArg List.length e; simp at this; omega
          by_cases hd : lxs.drop (i.val + 1) = lys.drop (i.val + 1)
          · simp only [hiff.mpr hd, decide_true, ↓reduceIte] at h
            obtain ⟨v, hv', h⟩ := bind_eq_ok.mp h
            simp only [ok.injEq] at h; subst h
            simp only [beq_iff_eq.mpr hd, Bool.true_and, ↓reduceIte, Option.map_some, OptLR]
            rw [without_spec xs i hv', List.eraseIdx_eq_take_drop_succ]
            exact IdsR.append (IdsR.take hxs _) (IdsR.drop _ hxs)
          · simp only [show ¬ (xs.val.length = ys.val.length ∧ xs.val.drop i5.val = ys.val.drop i5.val)
              from fun e => hd (hiff.mp e), decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
            subst h
            simp [beq_eq_false_iff_ne.mpr hd, OptLR]
    · have : ¬ i < alloc.vec.Vec.len ys := by rw [lt_len]; omega
      simp only [this, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (show lys.length ≤ i.val by omega)]
      rw [List.drop_eq_getElem_cons (show i.val < lxs.length by omega)]
      simp [Cedarz.resolve, OptLR]

theorem resolve_spec (hA : ArenaOK inst view m wk t) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR (TR (memOf m wk) t.nodes.val) xs.val lxs)
    (hys : IdsR (TR (memOf m wk) t.nodes.val) ys.val lys) {r}
    (h : reduce.resolve t xs ys = ok r) : OptLR (TR (memOf m wk) t.nodes.val) r (Cedarz.resolve lxs lys) := by
  have := resolve_loop_spec hA hxs hys _ 0#usize rfl (by simp) h
  simpa using this

theorem filter_compl_loop_spec (hA : ArenaOK inst view m wk t) {ds cs : alloc.vec.Vec Std.U32}
    {lds lcs : List Term} (hds : IdsR (TR (memOf m wk) t.nodes.val) ds.val lds)
    (hcs : IdsR (TR (memOf m wk) t.nodes.val) cs.val lcs) :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U32) (lo : List Term) (i : Std.Usize),
      cs.val.length - i.val = k → IdsR (TR (memOf m wk) t.nodes.val) out.val lo → ∀ {r},
      reduce.filter_compl_loop t ds cs out i = ok r →
        IdsR (TR (memOf m wk) t.nodes.val) r.val
          (lo ++ (lcs.drop i.val).filter fun c => !lds.any (Cedarz.compl · c)) := by
  have hlen : cs.val.length = lcs.length := List.Forall₂.length_eq hcs
  intro k
  induction k with
  | zero =>
    intro out lo i hk hout r h
    rw [reduce.filter_compl_loop] at h
    have : ¬ i < alloc.vec.Vec.len cs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simpa using hout
  | succ k ih =>
    intro out lo i hk hout r h
    rw [reduce.filter_compl_loop] at h
    have hil : i.val < cs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len cs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok cs i hil, bind_ok] at h
    obtain ⟨hi', hx⟩ := IdsR.getElem hcs hil
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    rw [any_compl_spec hA hds hx hb] at h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3, hv⟩ := usize_succ i (by have := cs.property; omega)
    rw [hi3, bind_ok] at h
    rw [List.drop_eq_getElem_cons hi', List.filter_cons]
    cases hc : lds.any (Cedarz.compl · lcs[i.val])
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hout1 ⊢
      have := ih out1 (lo ++ [lcs[i.val]]) i3 (by omega)
        (by rw [push_ok hout1]; exact IdsR.append hout (.cons hx .nil)) h
      rw [hv] at this; simpa using this
    · simp only [hc, ↓reduceIte, ok.injEq, Bool.not_true, Bool.false_eq_true] at hout1 ⊢
      subst hout1
      have := ih out lo i3 (by omega) hout h
      rwa [hv] at this

theorem filter_compl_spec (hA : ArenaOK inst view m wk t) {ds cs : alloc.vec.Vec Std.U32}
    {lds lcs : List Term} (hds : IdsR (TR (memOf m wk) t.nodes.val) ds.val lds)
    (hcs : IdsR (TR (memOf m wk) t.nodes.val) cs.val lcs) {r}
    (h : reduce.filter_compl t ds cs = ok r) :
    IdsR (TR (memOf m wk) t.nodes.val) r.val (lcs.filter fun c => !lds.any (Cedarz.compl · c)) := by
  have := filter_compl_loop_spec hA hds hcs _ (alloc.vec.Vec.new _) [] 0#usize rfl (by simp [IdsR]) h
  simpa using this

theorem eq_bool_spec (hA : ArenaOK inst view m wk t) {x : Std.U32} {u : Term}
    (hx : TR (memOf m wk) t.nodes.val x.val u) (b : Bool) {r : Option Std.U32}
    (h : reduce.eq_bool t x b = ok r) : OptR (TR (memOf m wk) t.nodes.val) r (Cedarz.eqBool? u b) := by
  unfold reduce.eq_bool at h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hn := neg_of_spec hA hx ho
    simp only [Cedarz.eqBool?]
    cases o <;> cases hv : u.negOf? <;> rw [hv] at hn <;> simp only [OptR] at hn
    · simp only [ok.injEq] at h; subst h; trivial
    · rename_i y v
      simp only at h ⊢
      rw [is_bool_eq hn, bind_ok] at h
      cases hvb : v.isBool <;> simp only [hvb, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢ <;>
        subst h
      · trivial
      · exact hn
  · simp only [↓reduceIte] at h
    rw [is_bool_eq hx, bind_ok] at h
    simp only [Cedarz.eqBool?]
    cases hb : u.isBool <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢ <;>
      subst h
    · trivial
    · exact hx

theorem eq_bool_lit_spec (hA : ArenaOK inst view m wk t) {a b : Std.U32} {ta tb : Term}
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Option Std.U32} (h : reduce.eq_bool_lit t a b = ok r) :
    OptR (TR (memOf m wk) t.nodes.val) r (Cedarz.eqBoolLit? ta tb) := by
  unfold reduce.eq_bool_lit at h
  rw [as_bool_eq hb, bind_ok] at h
  unfold Cedarz.eqBoolLit?
  cases e : tb.asBool? with
  | some c => rw [e] at h; exact eq_bool_spec hA ha c h
  | none =>
    rw [e] at h
    simp only at h ⊢
    rw [as_bool_eq ha, bind_ok] at h
    cases e2 : ta.asBool? with
    | some c => rw [e2] at h; exact eq_bool_spec hA hb c h
    | none => rw [e2] at h; simp only [ok.injEq] at h; subst h; trivial

theorem contains_id_loop_spec {C : Nat → Term → Prop} (hC : Canon C) {xs : alloc.vec.Vec Std.U32}
    {lxs : List Term} (hxs : IdsR C xs.val lxs) {y : Std.U32} {ty : Term} (hy : C y.val ty) :
    ∀ (k : Nat) (i : Std.Usize), xs.val.length - i.val = k → ∀ {r},
      reduce.contains_id_loop xs y i = ok r → r = (lxs.drop i.val).contains ty := by
  have hlen : xs.val.length = lxs.length := List.Forall₂.length_eq hxs
  intro k
  induction k with
  | zero =>
    intro i hk r h
    rw [reduce.contains_id_loop] at h
    have : ¬ i < alloc.vec.Vec.len xs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ k ih =>
    intro i hk r h
    rw [reduce.contains_id_loop] at h
    have hil : i.val < xs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len xs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok xs i hil, bind_ok] at h
    obtain ⟨hi', hx⟩ := IdsR.getElem hxs hil
    rw [List.drop_eq_getElem_cons hi', List.contains_cons]
    have hiff := hC.id_iff hx hy
    split at h
    · rename_i e
      simp only [ok.injEq] at h; subst h
      rw [term_beq_iff.mpr (hiff.mp e).symm]; rfl
    · rename_i e
      obtain ⟨i3, hi3, hv⟩ := usize_succ i (by have := xs.property; omega)
      rw [hi3, bind_ok] at h
      rw [ih i3 (by omega) h, hv, term_beq_false.mpr (fun e' => e (hiff.mpr e'.symm))]; rfl

theorem contains_id_spec {C : Nat → Term → Prop} (hC : Canon C) {xs : alloc.vec.Vec Std.U32}
    {lxs : List Term} (hxs : IdsR C xs.val lxs) {y : Std.U32} {ty : Term} (hy : C y.val ty)
    {r : Bool} (h : reduce.contains_id xs y = ok r) : r = lxs.contains ty := by
  simpa using contains_id_loop_spec hC hxs hy _ 0#usize rfl h

theorem all_in_loop_spec {C : Nat → Term → Prop} (hC : Canon C) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR C xs.val lxs) (hys : IdsR C ys.val lys) :
    ∀ (n : Nat) (k : Std.Usize), ys.val.length - k.val = n → ∀ {r},
      reduce.all_in_loop xs ys k = ok r → r = (lys.drop k.val).all (lxs.contains ·) := by
  have hlen : ys.val.length = lys.length := List.Forall₂.length_eq hys
  intro n
  induction n with
  | zero =>
    intro k hk r h
    rw [reduce.all_in_loop] at h
    have : ¬ k < alloc.vec.Vec.len ys := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro k hk r h
    rw [reduce.all_in_loop] at h
    have hkl : k.val < ys.val.length := by omega
    have hlt : k < alloc.vec.Vec.len ys := (lt_len _ _).mpr hkl
    simp only [hlt, ↓reduceIte, index_ok ys k hkl, bind_ok] at h
    obtain ⟨hk', hy⟩ := IdsR.getElem hys hkl
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    rw [contains_id_spec hC hxs hy hb] at h
    rw [List.drop_eq_getElem_cons hk', List.all_cons]
    cases hc : lxs.contains lys[k.val]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨k3, hk3, hv⟩ := usize_succ k (by have := ys.property; omega)
      rw [hk3, bind_ok] at h
      rw [ih k3 (by omega) h, hv]; rfl

theorem all_in_spec {C : Nat → Term → Prop} (hC : Canon C) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR C xs.val lxs) (hys : IdsR C ys.val lys) {r : Bool}
    (h : reduce.all_in xs ys = ok r) : r = lys.all (lxs.contains ·) := by
  simpa using all_in_loop_spec hC hxs hys _ 0#usize rfl h

theorem strengthen_at_loop_spec (hA : ArenaOK inst view m wk t) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR (TR (memOf m wk) t.nodes.val) xs.val lxs)
    (hys : IdsR (TR (memOf m wk) t.nodes.val) ys.val lys) (i : Std.Usize) (hi : i.val < lxs.length)
    {x : Std.U32} (hx : TR (memOf m wk) t.nodes.val x.val lxs[i.val]) :
    ∀ (k : Nat) (j : Std.Usize), ys.val.length - j.val = k → ∀ {r},
      reduce.strengthen_at_loop t xs ys i x j = ok r →
        OptLR (TR (memOf m wk) t.nodes.val) r
          ((List.range' j.val (lys.length - j.val)).findSome? (Cedarz.strengthenAt lxs lys i.val)) := by
  have hlen : ys.val.length = lys.length := List.Forall₂.length_eq hys
  have hC := hA.arena.canon
  intro k
  induction k with
  | zero =>
    intro j hk r h
    rw [reduce.strengthen_at_loop] at h
    have : ¬ j < alloc.vec.Vec.len ys := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [show lys.length - j.val = 0 by omega]; simp [OptLR]
  | succ k ih =>
    intro j hk r h
    rw [reduce.strengthen_at_loop] at h
    have hjl : j.val < ys.val.length := by omega
    have hlt : j < alloc.vec.Vec.len ys := (lt_len _ _).mpr hjl
    simp only [hlt, ↓reduceIte, index_ok ys j hjl, bind_ok] at h
    obtain ⟨hj', hy⟩ := IdsR.getElem hys hjl
    obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
    rw [compl_eq hA hx hy hc] at h
    rw [show lys.length - j.val = (lys.length - (j.val + 1)) + 1 by omega, List.range'_succ,
      List.findSome?_cons]
    obtain ⟨j3, hj3, hv⟩ := usize_succ j (by have := ys.property; omega)
    have hcont : ∀ {r'}, reduce.strengthen_at_loop t xs ys i x j3 = ok r' →
        OptLR (TR (memOf m wk) t.nodes.val) r'
          ((List.range' (j.val + 1) (lys.length - (j.val + 1))).findSome?
            (Cedarz.strengthenAt lxs lys i.val)) := by
      intro r' h'
      have := ih j3 (by omega) h'
      rwa [hv] at this
    have hsa : Cedarz.strengthenAt lxs lys i.val j.val =
        if Cedarz.compl lxs[i.val] lys[j.val] &&
            (lys.eraseIdx j.val).all ((lxs.eraseIdx i.val).contains ·) then
          some (lxs.eraseIdx i.val) else none := by
      simp only [Cedarz.strengthenAt, getElem!_pos lxs i.val hi, getElem!_pos lys j.val hj']
    rw [hsa]
    cases hcc : Cedarz.compl lxs[i.val] lys[j.val]
    · simp only [hcc, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h ⊢
      rw [hj3, bind_ok] at h
      exact hcont h
    · simp only [hcc, ↓reduceIte, Bool.true_and] at h ⊢
      obtain ⟨xr, hxr, h⟩ := bind_eq_ok.mp h
      obtain ⟨yr, hyr, h⟩ := bind_eq_ok.mp h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
      have hxr' : IdsR (TR (memOf m wk) t.nodes.val) xr.val (lxs.eraseIdx i.val) := by
        rw [without_spec xs i hxr]; exact IdsR.eraseIdx _ hxs
      have hyr' : IdsR (TR (memOf m wk) t.nodes.val) yr.val (lys.eraseIdx j.val) := by
        rw [without_spec ys j hyr]; exact IdsR.eraseIdx _ hys
      rw [all_in_spec hC hxr' hyr' hb1] at h
      cases hall : (lys.eraseIdx j.val).all ((lxs.eraseIdx i.val).contains ·)
      · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [hj3, bind_ok] at h
        exact hcont h
      · simp only [hall, ↓reduceIte, ok.injEq] at h ⊢; subst h
        exact hxr'

theorem strengthen_loop_spec (hA : ArenaOK inst view m wk t) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR (TR (memOf m wk) t.nodes.val) xs.val lxs)
    (hys : IdsR (TR (memOf m wk) t.nodes.val) ys.val lys) :
    ∀ (k : Nat) (i : Std.Usize), xs.val.length - i.val = k → ∀ {r},
      reduce.strengthen_loop t xs ys i = ok r →
        OptLR (TR (memOf m wk) t.nodes.val) r
          ((List.range' i.val (lxs.length - i.val)).findSome?
            fun i => (List.range lys.length).findSome? (Cedarz.strengthenAt lxs lys i)) := by
  have hlen : xs.val.length = lxs.length := List.Forall₂.length_eq hxs
  intro k
  induction k with
  | zero =>
    intro i hk r h
    rw [reduce.strengthen_loop] at h
    have : ¬ i < alloc.vec.Vec.len xs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [show lxs.length - i.val = 0 by omega]; simp [OptLR]
  | succ k ih =>
    intro i hk r h
    rw [reduce.strengthen_loop] at h
    have hil : i.val < xs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len xs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok xs i hil, bind_ok] at h
    obtain ⟨hi', hx⟩ := IdsR.getElem hxs hil
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    unfold reduce.strengthen_at at ho
    have hat : OptLR (TR (memOf m wk) t.nodes.val) o
        ((List.range lys.length).findSome? (Cedarz.strengthenAt lxs lys i.val)) := by
      have := strengthen_at_loop_spec hA hxs hys i hi' hx _ 0#usize rfl ho
      simpa [List.range_eq_range'] using this
    rw [show lxs.length - i.val = (lxs.length - (i.val + 1)) + 1 by omega, List.range'_succ,
      List.findSome?_cons]
    cases o <;> cases hf : (List.range lys.length).findSome? (Cedarz.strengthenAt lxs lys i.val) <;>
      rw [hf] at hat <;> simp only [OptLR] at hat
    · simp only at h ⊢
      obtain ⟨i3, hi3, hv⟩ := usize_succ i (by have := xs.property; omega)
      rw [hi3, bind_ok] at h
      have := ih i3 (by omega) h
      rwa [hv] at this
    · simp only [ok.injEq] at h ⊢; subst h; exact hat

theorem strengthen_spec (hA : ArenaOK inst view m wk t) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR (TR (memOf m wk) t.nodes.val) xs.val lxs)
    (hys : IdsR (TR (memOf m wk) t.nodes.val) ys.val lys) {r}
    (h : reduce.strengthen t xs ys = ok r) :
    OptLR (TR (memOf m wk) t.nodes.val) r (Cedarz.strengthen lxs lys) := by
  have := strengthen_loop_spec hA hxs hys _ 0#usize rfl h
  simpa [Cedarz.strengthen, List.range_eq_range'] using this

theorem filter_in_loop_spec {C : Nat → Term → Prop} (hC : Canon C) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR C xs.val lxs) (hys : IdsR C ys.val lys) (keep : Bool) :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U32) (lo : List Term) (i : Std.Usize),
      xs.val.length - i.val = k → IdsR C out.val lo → ∀ {r},
      reduce.filter_in_loop xs ys keep out i = ok r →
        IdsR C r.val (lo ++ (lxs.drop i.val).filter fun x => lys.contains x == keep) := by
  have hlen : xs.val.length = lxs.length := List.Forall₂.length_eq hxs
  intro k
  induction k with
  | zero =>
    intro out lo i hk hout r h
    rw [reduce.filter_in_loop] at h
    have : ¬ i < alloc.vec.Vec.len xs := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simpa using hout
  | succ k ih =>
    intro out lo i hk hout r h
    rw [reduce.filter_in_loop] at h
    have hil : i.val < xs.val.length := by omega
    have hlt : i < alloc.vec.Vec.len xs := (lt_len _ _).mpr hil
    simp only [hlt, ↓reduceIte, index_ok xs i hil, bind_ok] at h
    obtain ⟨hi', hx⟩ := IdsR.getElem hxs hil
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    rw [contains_id_spec hC hys hx hb] at h
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3, hv⟩ := usize_succ i (by have := xs.property; omega)
    rw [hi3, bind_ok] at h
    rw [List.drop_eq_getElem_cons hi', List.filter_cons]
    by_cases hc : lys.contains lxs[i.val] = keep
    · have hc' : (lys.contains lxs[i.val] == keep) = true := by rw [hc]; exact beq_self_eq_true keep
      simp only [hc, ↓reduceIte, hc'] at hout1 ⊢
      have := ih out1 (lo ++ [lxs[i.val]]) i3 (by omega)
        (by rw [push_ok hout1]; exact IdsR.append hout (.cons hx .nil)) h
      rw [hv] at this; simpa using this
    · have hc' : (lys.contains lxs[i.val] == keep) = false := beq_eq_false_iff_ne.mpr hc
      simp only [hc, ↓reduceIte, hc', ok.injEq, Bool.false_eq_true] at hout1 ⊢
      subst hout1
      have := ih out lo i3 (by omega) hout h
      rwa [hv] at this

theorem filter_in_spec {C : Nat → Term → Prop} (hC : Canon C) {xs ys : alloc.vec.Vec Std.U32}
    {lxs lys : List Term} (hxs : IdsR C xs.val lxs) (hys : IdsR C ys.val lys) {keep : Bool} {r}
    (h : reduce.filter_in xs ys keep = ok r) : IdsR C r.val (Cedarz.filterIn lxs lys keep) := by
  unfold reduce.filter_in at h
  have := filter_in_loop_spec hC hxs hys keep _ (alloc.vec.Vec.new _) [] 0#usize rfl (by simp [IdsR]) h
  simpa [Cedarz.filterIn] using this

theorem ite_branch_spec (hA : ArenaOK inst view m wk t) {c x : Std.U32} {tc tx : Term}
    (hc : TR (memOf m wk) t.nodes.val c.val tc) (hx : TR (memOf m wk) t.nodes.val x.val tx)
    (b : Bool) {r : Std.U32} (h : reduce.ite_branch t c b x = ok r) :
    TR (memOf m wk) t.nodes.val r.val (Cedarz.iteBranch tc b tx) := by
  unfold reduce.ite_branch at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hi := ite_args_spec hx ho
  cases o with
  | none =>
    simp only [ok.injEq] at h; subst h
    have : Cedarz.iteBranch tc b tx = tx := by
      unfold Cedarz.iteBranch; split
      · exact absurd rfl (hi _ _ _)
      · rfl
    rw [this]; exact hx
  | some p =>
    obtain ⟨c2, x2, y2⟩ := p
    obtain ⟨tc2, tx2, ty2, rfl, hc2, hx2, hy2⟩ := hi
    change (if c2 = c then (if b then ok x2 else ok y2) else ok x) = ok r at h
    simp only [Cedarz.iteBranch]
    have hcc := hA.arena.canon.id_iff hc2 hc
    by_cases e : c2 = c
    · rw [if_pos e] at h
      simp only [term_beq_iff.mpr (hcc.mp e), ↓reduceIte]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢ <;> subst h
      · exact hy2
      · exact hx2
    · rw [if_neg e, ok.injEq] at h; subst h
      simp only [term_beq_false.mpr (fun e' => e (hcc.mpr e')), Bool.false_eq_true, ↓reduceIte]
      exact hx

end Lists

variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem mk_not_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {x : Std.U32}
    {u : Term} (hA : ArenaOK inst view m wk t) (hx : TR (memOf m wk) t.nodes.val x.val u)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_not inst m wk t x = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkNot u) := by
  unfold reduce.mk_not at h
  rw [as_bool_eq hx, bind_ok] at h
  cases hb : u.asBool? with
  | none =>
    rw [hb] at h
    simp only at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hn := neg_of_spec hA hx ho
    have e0 : Cedarz.mkNot u =
        (match u.negOf? with | some v => if v.isBool then v else .not u | none => .not u) := by
      unfold Cedarz.mkNot; split
      · simp [Cedarz.Term.asBool?] at hb
      · rfl
    rw [e0]
    cases o <;> cases hv : u.negOf? <;> rw [hv] at hn <;> simp only [OptR] at hn
    · exact hA.intern hplat hS (.not x u hx) h
    · rename_i y v
      simp only at h ⊢
      rw [is_bool_eq hn, bind_ok] at h
      cases hvb : v.isBool <;> simp only [hvb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact hA.intern hplat hS (.not x u hx) h
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact Built.refl hA hn
  | some b =>
    rw [hb] at h
    simp only [tbool_ok, bind_ok, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [asBool?_some hb]
    have e : Cedarz.mkNot (Term.bool b) = Term.bool (!b) := rfl
    rw [e]
    refine Built.refl hA ?_
    cases b
    · simpa using hA.true'
    · simpa using hA.false'

set_option maxHeartbeats 1000000 in
theorem mk_and_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {a b : Std.U32} {ta tb : Term} (hA : ArenaOK inst view m wk t)
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_and inst m wk t a b = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkAnd ta tb) := by
  unfold reduce.mk_and at h
  rw [as_bool_eq ha, as_bool_eq hb] at h
  simp only [bind_ok] at h
  unfold Cedarz.mkAnd
  rcases e1 : ta.asBool? with _ | ⟨_ | _⟩ <;> rcases e2 : tb.asBool? with _ | ⟨_ | _⟩ <;>
    simp only [e1, e2, ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
  case none.none =>
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok.mp h
    rw [excl_eq hA ha hb hc1] at h
    cases e1 : Cedarz.excl ta tb
    · simp only [e1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
      rw [implies_eq hA ha hb hc2] at h
      cases e2 : Cedarz.implies ta tb
      · simp only [e2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
        have hand := and_args_spec hb ho
        cases o with
        | none =>
          split
          · rename_i b₁ b₂; exact absurd rfl (hand _ _)
          · exact hA.intern hplat hS (.and a b ta tb ha hb) h
        | some p =>
          obtain ⟨y, z⟩ := p
          obtain ⟨ty, tz, rfl, hy, hz⟩ := hand
          change (do
            let b3 ← reduce.excl t a y
            if b3 then ok (term.FALSE, t)
            else
              let b4 ← reduce.implies t a y
              if b4 then term.intern inst m wk t (term.Node.And a z)
              else term.intern inst m wk t (term.Node.And a b)) = ok (r, t') at h
          obtain ⟨c3, hc3, h⟩ := bind_eq_ok.mp h
          rw [excl_eq hA ha hy hc3] at h
          simp only
          cases e3 : Cedarz.excl ta ty
          · simp only [e3, Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨c4, hc4, h⟩ := bind_eq_ok.mp h
            rw [implies_eq hA ha hy hc4] at h
            cases e4 : Cedarz.implies ta ty
            · simp only [e4, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact hA.intern hplat hS (.and a b ta _ ha hb) h
            · simp only [e4, ↓reduceIte] at h ⊢
              exact hA.intern hplat hS (.and a z ta tz ha hz) h
          · simp only [e3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hA.false'
      · simp only [e2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA ha
    · simp only [e1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hA.false'
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    first
    | exact Built.refl hA hA.false'
    | exact Built.refl hA ha
    | exact Built.refl hA hb

theorem mk_ite_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {c x y : Std.U32} {tc tx ty : Term} (hA : ArenaOK inst view m wk t)
    (hc : TR (memOf m wk) t.nodes.val c.val tc) (hx : TR (memOf m wk) t.nodes.val x.val tx)
    (hy : TR (memOf m wk) t.nodes.val y.val ty)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_ite inst m wk t c x y = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkIte tc tx ty) := by
  unfold reduce.mk_ite at h
  rw [as_bool_eq hc] at h
  simp only [bind_ok] at h
  unfold Cedarz.mkIte
  rcases e1 : tc.asBool? with _ | ⟨_ | _⟩ <;>
    simp only [e1, ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · obtain ⟨x2, hx2, h⟩ := bind_eq_ok.mp h
    obtain ⟨y2, hy2, h⟩ := bind_eq_ok.mp h
    have hx2' := ite_branch_spec hA hc hx true hx2
    have hy2' := ite_branch_spec hA hc hy false hy2
    have hiff := hA.arena.canon.id_iff hx2' hy2'
    by_cases hxy : x2 = y2
    · simp only [hxy, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      simp only [term_beq_iff.mpr (hiff.mp hxy), ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA (hxy ▸ hx2')
    · simp only [hxy, ↓reduceIte] at h
      simp only [term_beq_false.mpr (fun e => hxy (hiff.mpr e)), Bool.false_eq_true, ↓reduceIte]
      rw [as_bool_eq hx2', as_bool_eq hy2', bind_ok, bind_ok] at h
      have hI : ∀ {r t'}, term.intern inst m wk t (term.Node.Ite c x2 y2) = ok (r, t') →
          Built inst view m wk t t' r
            (.ite tc (Cedarz.iteBranch tc true tx) (Cedarz.iteBranch tc false ty)) :=
        fun h => hA.intern hplat hS (.ite c x2 y2 tc _ _ hc hx2' hy2') h
      rcases e3 : (Cedarz.iteBranch tc true tx).asBool? with _ | ⟨_ | _⟩ <;>
        rcases e4 : (Cedarz.iteBranch tc false ty).asBool? with _ | ⟨_ | _⟩ <;>
        simp only [e3, e4, Bool.false_eq_true, ↓reduceIte] at h ⊢
      all_goals first
        | exact hI h
        | exact mk_not_spec hplat hS hA hc h
        | (rw [is_bool_eq hc, bind_ok] at h
           cases hb : tc.isBool <;>
             simp only [hb, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
           · exact hI h
           · obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hc)
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    first
    | exact Built.refl hA hx
    | exact Built.refl hA hy

end CedarzProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

theorem TRf.tr {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I} {i : Nat}
    {u : Term} (h : TRf m wk t i u) (hf : t.full = false) : TR (memOf m wk) t.nodes.val i u := by
  obtain ⟨v, hv, e⟩ := h; rw [← e hf]; exact hv

theorem TRf.grow {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t t' : term.Terms I} {i : Nat}
    {u : Term} (hg : Grows inst view m wk t t') (h : TRf m wk t i u) : TRf m wk t' i u := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨v, hg.tr hv, fun hf => e (hg.not_full hf)⟩

theorem Built.of_grows {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t0 t t' : term.Terms I}
    {r : Std.U32} {u : Term} (hg : Grows inst view m wk t0 t) (h : Built inst view m wk t t' r u) :
    Built inst view m wk t0 t' r u :=
  ⟨hg.trans h.grows, h.dec⟩

theorem mkAnds_drop {lts : List Term} {i j : Nat} (hj : j + 1 = i) (hi : i < lts.length) :
    Cedarz.mkAnds (lts.drop j) = Cedarz.mkAnd (lts[j]'(by omega)) (Cedarz.mkAnds (lts.drop i)) := by
  subst hj
  rw [List.drop_eq_getElem_cons (by omega : j < lts.length), List.drop_eq_getElem_cons hi]
  rfl

theorem mkAnds_last {lts : List Term} (h : 0 < lts.length) :
    Cedarz.mkAnds (lts.drop (lts.length - 1)) = lts[lts.length - 1] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  rfl

variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem mk_ands_loop_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {ts : alloc.vec.Vec Std.U32}
    {lts : List Term} :
    ∀ (k : Nat) (i : Std.Usize) (t : term.Terms I) (acc : Std.U32) (v : Term), i.val = k →
      i.val < lts.length → ArenaOK inst view m wk t →
      List.Forall₂ (fun i u => TR (memOf m wk) t.nodes.val i.val u) ts.val lts →
      TR (memOf m wk) t.nodes.val acc.val v → (t.full = false → v = Cedarz.mkAnds (lts.drop i.val)) →
      ∀ {r t'}, reduce.mk_ands_loop inst m.st m.rq m.li wk t ts acc i = ok (r, t') →
      Built inst view m wk t t' r (Cedarz.mkAnds lts) := by
  intro k
  induction k with
  | zero =>
    intro i t acc v hk hi hA hts hacc hv r t' h
    rw [reduce.mk_ands_loop] at h
    have : ¬ i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [this, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl hA, v, hacc, fun hf => by rw [hv hf, hk]; rfl⟩
  | succ k ih =>
    intro i t acc v hk hi hA hts hacc hv r t' h
    have hlen := hts.length_eq
    rw [reduce.mk_ands_loop] at h
    have hpos : i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨j, hj, hjv⟩ := usize_pred i (by omega)
    have hjl : j.val < ts.val.length := by omega
    simp only [hpos, ↓reduceIte, hj, bind_ok, index_ok ts j hjl] at h
    obtain ⟨⟨acc1, t1⟩, hand, h⟩ := bind_eq_ok.mp h
    have hx := hts.get hjl (by omega)
    simp only [List.get_eq_getElem] at hx
    have B1 := mk_and_spec hplat hS hA hx hacc hand
    obtain ⟨w, hw, ew⟩ := B1.dec
    refine Built.of_grows B1.grows (ih j t1 acc1 w (by omega) (by omega) B1.grows.ok
      (hts.imp fun _ _ h => B1.grows.tr h) hw (fun hf => ?_) h)
    rw [ew hf, hv (B1.grows.not_full hf), mkAnds_drop (j := j.val) (i := i.val) (by omega) hi]

theorem mk_ands_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hA : ArenaOK inst view m wk t)
    (hts : List.Forall₂ (fun i u => TR (memOf m wk) t.nodes.val i.val u) ts.val lts)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_ands inst m wk t ts = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkAnds lts) := by
  have hlen := hts.length_eq
  have hl' : alloc.vec.Vec.length ts = ts.val.length := rfl
  unfold reduce.mk_ands at h
  by_cases h0 : alloc.vec.Vec.len ts = 0#usize
  · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : ts.val.length = 0 := by
      have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len_val] using this
    have : lts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact Built.refl hA hA.true'
  · have hpos : 0 < ts.val.length := by
      apply Nat.pos_of_ne_zero; intro e; apply h0
      apply UScalar.eq_of_val_eq; simp [e]
    obtain ⟨i, hi, hiv⟩ := usize_pred (alloc.vec.Vec.len ts) (by simpa [alloc.vec.Vec.len_val])
    rw [alloc.vec.Vec.len_val] at hiv
    simp only [h0, ↓reduceIte, hi, bind_ok, index_ok ts i (by omega)] at h
    have hx := hts.get (i := i.val) (by omega) (by omega)
    simp only [List.get_eq_getElem] at hx
    refine mk_ands_loop_spec hplat hS i.val i t _ _ rfl (by omega) hA hts hx (fun _ => ?_) h
    have e : i.val = lts.length - 1 := by omega
    simp only [e]
    exact (mkAnds_last (by omega)).symm

theorem mk_or_last_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {ds : alloc.vec.Vec Std.U32} {lds : List Term} {a b : Std.U32} {ta tb : Term}
    (hA : ArenaOK inst view m wk t) (hds : IdsR (TR (memOf m wk) t.nodes.val) ds.val lds)
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_or_last inst m wk t ds a b = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkOrLast lds ta tb) := by
  unfold reduce.mk_or_last at h
  rw [as_bool_eq hb, bind_ok] at h
  unfold Cedarz.mkOrLast
  rcases e1 : tb.asBool? with _ | ⟨_ | _⟩ <;>
    simp only [e1, ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
    rw [any_compl_spec hA hds hb hc] at h
    cases e : lds.any (Cedarz.compl · tb)
    · simp only [e, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact hA.intern hplat hS (.or a b ta tb ha hb) h
    · simp only [e, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hA.true'
  · obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA ha
  · obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hA.true'

set_option maxHeartbeats 1000000 in
theorem mk_or1_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {a b : Std.U32} {ta tb : Term} (hA : ArenaOK inst view m wk t)
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_or1 inst m wk t a b = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkOr1 ta tb) := by
  unfold reduce.mk_or1 at h
  rw [as_bool_eq ha, as_bool_eq hb] at h
  simp only [bind_ok] at h
  unfold Cedarz.mkOr1
  rcases e1 : ta.asBool? with _ | ⟨_ | _⟩ <;> rcases e2 : tb.asBool? with _ | ⟨_ | _⟩ <;>
    simp only [e1, e2, ok.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
  case none.none =>
    obtain ⟨ds, hds, h⟩ := bind_eq_ok.mp h
    have hds' := disjs_spec ha hds
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok.mp h
    rw [any_compl_spec hA hds' hb hc1] at h
    try simp only
    cases e1 : (Cedarz.disjs Cedarz.spine ta).any (Cedarz.compl · tb)
    · simp only [e1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
      rw [implies_eq hA hb ha hc2] at h
      cases e2 : Cedarz.implies tb ta
      · simp only [e2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨c3, hc3, h⟩ := bind_eq_ok.mp h
        rw [implies_eq hA ha hb hc3] at h
        cases e3 : Cedarz.implies ta tb
        · simp only [e3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          obtain ⟨ca, hca, h⟩ := bind_eq_ok.mp h
          obtain ⟨cb, hcb, h⟩ := bind_eq_ok.mp h
          obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
          have hca' := conjs_spec ha hca
          have hcb' := conjs_spec hb hcb
          have hr := resolve_spec hA hca' hcb' ho
          cases o <;> cases hres : Cedarz.resolve (Cedarz.conjs Cedarz.spine ta)
              (Cedarz.conjs Cedarz.spine tb) <;> rw [hres] at hr <;> simp only [OptLR] at hr
          · simp only at h ⊢
            obtain ⟨cb2, hcb2, h⟩ := bind_eq_ok.mp h
            have hcb2' := filter_compl_spec hA hds' hcb' hcb2
            have hl1 := List.Forall₂.length_eq hcb2'
            have hl2 := List.Forall₂.length_eq hcb'
            by_cases hlt : ((Cedarz.conjs Cedarz.spine tb).filter
                fun c => !(Cedarz.disjs Cedarz.spine ta).any (Cedarz.compl · c)).length <
                (Cedarz.conjs Cedarz.spine tb).length
            · have : alloc.vec.Vec.len cb2 < alloc.vec.Vec.len cb := by
                rw [UScalar.lt_equiv]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
              rw [if_pos this] at h; rw [if_pos hlt]
              obtain ⟨⟨r1, t1⟩, hm, h⟩ := bind_eq_ok.mp h
              have B1 := mk_ands_spec hplat hS hA hcb2' hm
              obtain ⟨w, hw, ew⟩ := B1.dec
              have B2 := mk_or_last_spec hplat hS B1.grows.ok
                (List.Forall₂.imp (fun _ _ h => B1.grows.tr h) hds') (B1.grows.tr ha) hw h
              refine ⟨B1.grows.trans B2.grows, ?_⟩
              obtain ⟨v, hv, ev⟩ := B2.dec
              exact ⟨v, hv, fun hf => by rw [ev hf, ew (B2.grows.not_full hf)]⟩
            · have : ¬ (alloc.vec.Vec.len cb2 < alloc.vec.Vec.len cb) := by
                rw [UScalar.lt_equiv]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
              rw [if_neg this] at h; rw [if_neg hlt]
              obtain ⟨db, hdb, h⟩ := bind_eq_ok.mp h
              have hdb' := disjs_spec hb hdb
              obtain ⟨ca2, hca2, h⟩ := bind_eq_ok.mp h
              have hca2' := filter_compl_spec hA hdb' hca' hca2
              have hl3 := List.Forall₂.length_eq hca2'
              have hl4 := List.Forall₂.length_eq hca'
              by_cases hlt' : ((Cedarz.conjs Cedarz.spine ta).filter
                  fun c => !(Cedarz.disjs Cedarz.spine tb).any (Cedarz.compl · c)).length <
                  (Cedarz.conjs Cedarz.spine ta).length
              · have : alloc.vec.Vec.len ca2 < alloc.vec.Vec.len ca := by
                  rw [UScalar.lt_equiv]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
                rw [if_pos this] at h; rw [if_pos hlt']
                obtain ⟨⟨r1, t1⟩, hm, h⟩ := bind_eq_ok.mp h
                have B1 := mk_ands_spec hplat hS hA hca2' hm
                obtain ⟨w, hw, ew⟩ := B1.dec
                have B2 := mk_or_last_spec hplat hS B1.grows.ok
                  (List.Forall₂.imp (fun _ _ h => B1.grows.tr h) hdb') (B1.grows.tr hb) hw h
                refine ⟨B1.grows.trans B2.grows, ?_⟩
                obtain ⟨v, hv, ev⟩ := B2.dec
                exact ⟨v, hv, fun hf => by rw [ev hf, ew (B2.grows.not_full hf)]⟩
              · have : ¬ (alloc.vec.Vec.len ca2 < alloc.vec.Vec.len ca) := by
                  rw [UScalar.lt_equiv]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
                rw [if_neg this] at h; rw [if_neg hlt']
                obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
                have hs1 := strengthen_spec hA hca' hcb' ho1
                cases o1 <;> cases hst1 : Cedarz.strengthen (Cedarz.conjs Cedarz.spine ta)
                    (Cedarz.conjs Cedarz.spine tb) <;> rw [hst1] at hs1 <;> simp only [OptLR] at hs1
                · simp only at h ⊢
                  obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
                  have hs2 := strengthen_spec hA hcb' hca' ho2
                  cases o2 <;> cases hst2 : Cedarz.strengthen (Cedarz.conjs Cedarz.spine tb)
                      (Cedarz.conjs Cedarz.spine ta) <;> rw [hst2] at hs2 <;> simp only [OptLR] at hs2
                  · simp only at h ⊢
                    exact hA.intern hplat hS (.or a b ta tb ha hb) h
                  · simp only at h ⊢
                    obtain ⟨⟨r1, t1⟩, hm, h⟩ := bind_eq_ok.mp h
                    have B1 := mk_ands_spec hplat hS hA hs2 hm
                    obtain ⟨w, hw, ew⟩ := B1.dec
                    have B2 := mk_or_last_spec hplat hS B1.grows.ok
                      (List.Forall₂.imp (fun _ _ h => B1.grows.tr h) hds') (B1.grows.tr ha) hw h
                    refine ⟨B1.grows.trans B2.grows, ?_⟩
                    obtain ⟨v, hv, ev⟩ := B2.dec
                    exact ⟨v, hv, fun hf => by rw [ev hf, ew (B2.grows.not_full hf)]⟩
                · simp only at h ⊢
                  obtain ⟨⟨r1, t1⟩, hm, h⟩ := bind_eq_ok.mp h
                  have B1 := mk_ands_spec hplat hS hA hs1 hm
                  obtain ⟨w, hw, ew⟩ := B1.dec
                  have B2 := mk_or_last_spec hplat hS B1.grows.ok
                    (List.Forall₂.imp (fun _ _ h => B1.grows.tr h) hdb') (B1.grows.tr hb) hw h
                  refine ⟨B1.grows.trans B2.grows, ?_⟩
                  obtain ⟨v, hv, ev⟩ := B2.dec
                  exact ⟨v, hv, fun hf => by rw [ev hf, ew (B2.grows.not_full hf)]⟩
          · simp only at h ⊢
            exact mk_ands_spec hplat hS hA hr h
        · simp only [e3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hb
      · simp only [e2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA ha
    · simp only [e1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact Built.refl hA hA.true'
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    first
    | exact Built.refl hA hA.true'
    | exact Built.refl hA ha
    | exact Built.refl hA hb


theorem mk_or_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {a b : Std.U32} {ta tb : Term} (hA : ArenaOK inst view m wk t)
    (ha : TR (memOf m wk) t.nodes.val a.val ta) (hb : TR (memOf m wk) t.nodes.val b.val tb)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.mk_or inst m wk t a b = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.mkOr ta tb) := by
  unfold reduce.mk_or at h
  rw [as_bool_eq ha, as_bool_eq hb] at h
  simp only [bind_ok] at h
  unfold Cedarz.mkOr
  rcases e1 : ta.asBool? with _ | b1 <;> rcases e2 : tb.asBool? with _ | b2 <;>
    simp only [e1, e2] at h ⊢
  case none.none =>
    have hC := hA.arena.canon
    obtain ⟨ca, hca, h⟩ := bind_eq_ok.mp h
    obtain ⟨cb, hcb, h⟩ := bind_eq_ok.mp h
    have hca' := conjs_spec ha hca
    have hcb' := conjs_spec hb hcb
    obtain ⟨cs, hcs, h⟩ := bind_eq_ok.mp h
    have hcs' := filter_in_spec hC hca' hcb' hcs
    have hl := List.Forall₂.length_eq hcs'
    have hz : ∀ (v : alloc.vec.Vec Std.U32) (n : Nat), v.val.length = n →
        (alloc.vec.Vec.len v = 0#usize ↔ n = 0) := by
      intro v n hn
      subst hn
      constructor
      · intro e; have := congrArg UScalar.val e; simpa [alloc.vec.Vec.len_val] using this
      · intro e; apply UScalar.eq_of_val_eq; simp [e]
    by_cases h0 : (Cedarz.filterIn (Cedarz.conjs Cedarz.spine ta)
        (Cedarz.conjs Cedarz.spine tb) true).length = 0
    · rw [if_pos ((hz cs _ hl).mpr h0)] at h; rw [if_pos h0]
      exact mk_or1_spec hplat hS hA ha hb h
    · rw [if_neg (fun e => h0 ((hz cs _ hl).mp e))] at h; rw [if_neg h0]
      obtain ⟨ra, hra, h⟩ := bind_eq_ok.mp h
      obtain ⟨rb, hrb, h⟩ := bind_eq_ok.mp h
      have hra' := filter_in_spec hC hca' hcb' hra
      have hrb' := filter_in_spec hC hcb' hca' hrb
      have hl1 := List.Forall₂.length_eq hra'
      have hl2 := List.Forall₂.length_eq hrb'
      by_cases hz1 : (Cedarz.filterIn (Cedarz.conjs Cedarz.spine ta)
          (Cedarz.conjs Cedarz.spine tb) false).length = 0
      · rw [if_pos ((hz ra _ hl1).mpr hz1)] at h
        simp only [hz1, decide_true, Bool.true_or, ↓reduceIte]
        exact mk_ands_spec hplat hS hA hcs' h
      · rw [if_neg (fun e => hz1 ((hz ra _ hl1).mp e))] at h
        by_cases hz2 : (Cedarz.filterIn (Cedarz.conjs Cedarz.spine tb)
            (Cedarz.conjs Cedarz.spine ta) false).length = 0
        · rw [if_pos ((hz rb _ hl2).mpr hz2)] at h
          simp only [hz1, hz2, decide_true, decide_false, Bool.or_true, ↓reduceIte]
          exact mk_ands_spec hplat hS hA hcs' h
        · rw [if_neg (fun e => hz2 ((hz rb _ hl2).mp e))] at h
          simp only [hz1, hz2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨⟨x1, t1⟩, hm1, h⟩ := bind_eq_ok.mp h
          have B1 := mk_ands_spec hplat hS hA hra' hm1
          obtain ⟨w1, hw1, ew1⟩ := B1.dec
          obtain ⟨⟨y1, t2⟩, hm2, h⟩ := bind_eq_ok.mp h
          have B2 := mk_ands_spec hplat hS B1.grows.ok (hrb'.imp fun _ _ h => B1.grows.tr h) hm2
          obtain ⟨w2, hw2, ew2⟩ := B2.dec
          obtain ⟨⟨o2, t3⟩, hm3, h⟩ := bind_eq_ok.mp h
          have B3 := mk_or1_spec hplat hS B2.grows.ok (B2.grows.tr hw1) hw2 hm3
          obtain ⟨w3, hw3, ew3⟩ := B3.dec
          obtain ⟨⟨c1, t4⟩, hm4, h⟩ := bind_eq_ok.mp h
          have B4 := mk_ands_spec hplat hS B3.grows.ok
            (hcs'.imp fun _ _ h => B3.grows.tr (B2.grows.tr (B1.grows.tr h))) hm4
          obtain ⟨w4, hw4, ew4⟩ := B4.dec
          have B5 := mk_and_spec hplat hS B4.grows.ok (B4.grows.tr hw3) hw4 h
          refine ⟨B1.grows.trans (B2.grows.trans (B3.grows.trans (B4.grows.trans B5.grows))), ?_⟩
          obtain ⟨v, hv, ev⟩ := B5.dec
          refine ⟨v, hv, fun hf => ?_⟩
          have f4 := B5.grows.not_full hf
          have f3 := B4.grows.not_full f4
          have f2 := B3.grows.not_full f3
          have f1 := B2.grows.not_full f2
          rw [ev hf, ew4 f4, ew3 f3, ew2 f2, ew1 f1]
  all_goals exact mk_or1_spec hplat hS hA ha hb h

theorem fact_term_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {f : Std.U32 × Bool} {u : Term} (hA : ArenaOK inst view m wk t)
    (hx : TR (memOf m wk) t.nodes.val f.1.val u)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.fact_term inst m wk t f = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.factTerm (u, f.2)) := by
  obtain ⟨x, b⟩ := f
  unfold reduce.fact_term at h
  cases b
  · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hq := eq_bool_spec hA hx false ho
    simp only [Cedarz.factTerm]
    cases o <;> cases hv : Cedarz.eqBool? u false <;> rw [hv] at hq <;> simp only [OptR] at hq
    · simp only at h ⊢
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
      obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
      have e1 := push_ok hv1
      have e2 := push_ok hv2
      simp only [alloc.vec.Vec.new] at e1
      rw [e1] at e2
      exact hA.intern hplat hS (.app _ _ v2 _ .eq (by rw [e2]; exact .cons hx (.cons hA.false' .nil))) h
    · simp only [ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact Built.refl hA hq
  · simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Built.refl hA hx

/-- The Rust facts `facts` decode to `lf`, in the same (oldest-first) order. -/
def FactsR (M : CedarxProofs.Mem) (nodes : List term.Node)
    (facts : List (Std.U32 × Bool)) (lf : List (Term × Bool)) : Prop :=
  List.Forall₂ (fun f g => TR M nodes f.1.val g.1 ∧ f.2 = g.2) facts lf

omit hplat hS in
theorem FactsR.ext {M : CedarxProofs.Mem} {nodes nodes' : List term.Node}
    {facts : List (Std.U32 × Bool)} {lf : List (Term × Bool)} (h : FactsR M nodes facts lf)
    (he : ∃ more, nodes' = nodes ++ more) : FactsR M nodes' facts lf :=
  h.imp fun _ _ hf => ⟨hf.1.ext he, hf.2⟩

theorem facts_and_loop_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8}
    {facts : alloc.vec.Vec (Std.U32 × Bool)} {lf : List (Term × Bool)} :
    ∀ (k : Nat) (i : Std.Usize) (t : term.Terms I) (ts : alloc.vec.Vec Std.U32) (vs : List Term),
      i.val = k → i.val ≤ lf.length → ArenaOK inst view m wk t →
      FactsR (memOf m wk) t.nodes.val facts.val lf →
      List.Forall₂ (fun i u => TR (memOf m wk) t.nodes.val i.val u) ts.val vs →
      (t.full = false → vs = ((lf.drop i.val).reverse.map Cedarz.factTerm)) →
      ∀ {t' ts'}, reduce.facts_and_loop inst m.st m.rq m.li wk t facts ts i = ok (t', ts') →
      Grows inst view m wk t t' ∧ ∃ vs', List.Forall₂ (fun i u => TR (memOf m wk) t'.nodes.val i.val u) ts'.val vs' ∧
        (t'.full = false → vs' = (lf.reverse.map Cedarz.factTerm)) := by
  intro k
  induction k with
  | zero =>
    intro i t ts vs hk hi hA hF hts hv t' ts' h
    rw [reduce.facts_and_loop] at h
    have : ¬ i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [this, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl hA, vs, hts, fun hf => by rw [hv hf, hk]; rfl⟩
  | succ k ih =>
    intro i t ts vs hk hi hA hF hts hv t' ts' h
    have hlen := hF.length_eq
    have hl' : alloc.vec.Vec.length facts = facts.val.length := rfl
    rw [reduce.facts_and_loop] at h
    have hpos : i > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨j, hj, hjv⟩ := usize_pred i (by omega)
    have hjl : j.val < facts.val.length := by omega
    simp only [hpos, ↓reduceIte, hj, bind_ok, index_ok facts j hjl] at h
    obtain ⟨⟨f, t1⟩, hft, h⟩ := bind_eq_ok.mp h
    obtain ⟨ts1, hpush, h⟩ := bind_eq_ok.mp h
    have hx := hF.get hjl (by omega)
    simp only [List.get_eq_getElem] at hx
    have B1 := fact_term_spec hplat hS hA hx.1 hft
    obtain ⟨w, hw, ew⟩ := B1.dec
    have e1 := push_ok hpush
    have hts1 : List.Forall₂ (fun i u => TR (memOf m wk) t1.nodes.val i.val u) ts1.val (vs ++ [w]) := by
      rw [e1]
      exact List.rel_append (hts.imp fun _ _ h => B1.grows.tr h) (.cons hw .nil)
    have hv1 : t1.full = false →
        vs ++ [w] = ((lf.drop j.val).reverse.map Cedarz.factTerm) := by
      intro hf
      rw [ew hf, hv (B1.grows.not_full hf), hx.2]
      rw [List.drop_eq_getElem_cons (by omega : j.val < lf.length), show j.val + 1 = i.val by omega]
      simp
    obtain ⟨hg, vs', h1, h2⟩ := ih j t1 ts1 (vs ++ [w]) (by omega) (by omega) B1.grows.ok
      (hF.ext B1.grows.ext) hts1 hv1 h
    exact ⟨B1.grows.trans hg, vs', h1, h2⟩

theorem facts_and_spec {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {t : term.Terms I}
    {facts : alloc.vec.Vec (Std.U32 × Bool)} {lf : List (Term × Bool)}
    (hA : ArenaOK inst view m wk t) (hF : FactsR (memOf m wk) t.nodes.val facts.val lf)
    {rest : Std.U32} {tr : Term} (hr : TR (memOf m wk) t.nodes.val rest.val tr)
    {r : Std.U32} {t' : term.Terms I} (h : reduce.facts_and inst m wk t facts rest = ok (r, t')) :
    Built inst view m wk t t' r (Cedarz.guardOf lf.reverse tr) := by
  unfold reduce.facts_and at h
  obtain ⟨⟨t1, ts⟩, hl, h⟩ := bind_eq_ok.mp h
  obtain ⟨ts1, hpush, h⟩ := bind_eq_ok.mp h
  have hlen := hF.length_eq
  obtain ⟨hg, vs, hts, hv⟩ := facts_and_loop_spec hplat hS _ _ t _ [] rfl
    (by rw [alloc.vec.Vec.len_val]; exact hlen.le) hA hF .nil
    (fun _ => by
      rw [alloc.vec.Vec.len_val, show alloc.vec.Vec.length facts = lf.length from hlen]; simp) hl
  have hts1 : List.Forall₂ (fun i u => TR (memOf m wk) t1.nodes.val i.val u) ts1.val (vs ++ [tr]) := by
    rw [push_ok hpush]
    exact List.rel_append hts (.cons (hg.tr hr) .nil)
  have B := mk_ands_spec hplat hS hg.ok hts1 h
  obtain ⟨w, hw, ew⟩ := B.dec
  refine ⟨hg.trans B.grows, w, hw, fun hf => ?_⟩
  rw [ew hf, hv (B.grows.not_full hf)]
  simp [Cedarz.guardOf, List.map_reverse]

end CedarzProofs
