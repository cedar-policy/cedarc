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

import CedarzKernel
import CedarzSpec
import KernelProofs
import CedarzProofs.IndexSpec

/-!
# Terms of the arena, read as Lean terms

The translated arena (`term.Terms`) holds nodes; a node refers to its children by id. `TR M
nodes i t` says that id `i` of `nodes` is the Lean term `t` (`CedarzSpec/Exec/Term.lean`),
in the memory `M` (the input, the request, the literals and the working arena, as the cell
relation of `../../cedarx/verif` reads them):

- a literal `Lit c` is `.lit v` for the canonical value `v` the cell `c` holds (`CellO`);
- an operator is related by `OpR`, a name by its UTF-8 bytes (`utf8`), an error by
  `toCedarError`;
- the children of node `i` are ids below `i`, related recursively.

`NodeR M C n t` is the same relation for one node `n` whose children are related by `C`; `TR`
is `NodeR` with `C` the relation on smaller ids. `TR` is functional (`TR.det`), which is what
makes the arena canonical in the sense of §12.2: two ids that decode to the same term are equal
(`Arena.canon`, `Intern.lean`).
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

/-- The memory of a run: the segments of `m` and the working arena `wk`. -/
abbrev memOf (m : term.Mem) (wk : alloc.vec.Vec Std.U8) : KernelProofs.Mem :=
  KernelProofs.Mem.ofVecs m.st m.rq m.li wk

/-- The bytes of a name. -/
def BytesR (bs : alloc.vec.Vec Std.U8) (s : String) : Prop := bs.val.map toU8 = utf8 s

theorem BytesR.det {bs : alloc.vec.Vec Std.U8} {s s' : String} (h : BytesR bs s)
    (h' : BytesR bs s') : s = s' := utf8_inj (h.symm.trans h')

/-- The Rust operators of a term and the Lean ones (`Op` in `Term.lean`). -/
inductive OpR : term.SOp → Cedarz.Op → Prop
  | not : OpR .Not .notbol
  | neg : OpR .Neg .negint
  | isEmpty : OpR .IsEmpty .isempt
  | isType (bs : alloc.vec.Vec Std.U8) (s : String) : BytesR bs s → OpR (.IsType bs) (.istype s)
  | like (pat : alloc.vec.Vec prog.PatElem) (p : Pattern) :
      Like.PatCorr pat p → OpR (.Like pat) (.strlik p)
  | eq : OpR .Eq .eqcell
  | lt : OpR .Lt .lssint
  | le : OpR .Le .leqint
  | add : OpR .Add .addint
  | sub : OpR .Sub .subint
  | mul : OpR .Mul .mulint
  | mem : OpR .In .inuids
  | contains : OpR .Contains .setcon
  | containsAll : OpR .ContainsAll .setall
  | containsAny : OpR .ContainsAny .setany
  | hasTag : OpR .HasTag .hastag
  | getTag : OpR .GetTag .gettag
  | getAttr (bs : alloc.vec.Vec Std.U8) (a : String) : BytesR bs a → OpR (.GetAttr bs) (.getatr a)
  | hasAttr (bs : alloc.vec.Vec Std.U8) (a : String) : BytesR bs a → OpR (.HasAttr bs) (.hasatr a)
  | exists_ : OpR .Exists .exists_
  | dtOffset : OpR .DtOffset (.ext .offset)
  | dtSince : OpR .DtSince (.ext .durationSince)
  | decLt : OpR .DecLt (.ext .decimalLt)
  | decLe : OpR .DecLe (.ext .decimalLe)
  | decGt : OpR .DecGt (.ext .decimalGt)
  | decGe : OpR .DecGe (.ext .decimalGe)
  | durMs : OpR .DurMs (.ext .toMilliseconds)
  | durSecs : OpR .DurSecs (.ext .toSeconds)
  | durMins : OpR .DurMins (.ext .toMinutes)
  | durHours : OpR .DurHours (.ext .toHours)
  | durDays : OpR .DurDays (.ext .toDays)
  | dtTime : OpR .DtTime (.ext .toTime)
  | dtDate : OpR .DtDate (.ext .toDate)
  | ipV4 : OpR .IpV4 (.ext .isIpv4)
  | ipV6 : OpR .IpV6 (.ext .isIpv6)
  | ipLoopback : OpR .IpLoopback (.ext .isLoopback)
  | ipMulticast : OpR .IpMulticast (.ext .isMulticast)
  | ipRange (n : Std.U32) : OpR (.IpRange n) (.ext (.isInRange n.val))

theorem ofPE_inj {a b : PatElem} (h : Like.ofPE a = Like.ofPE b) : a = b := by
  cases a <;> cases b <;> simp_all [Like.ofPE]
  exact Char.ext (UInt32.toBitVec_inj.mp h)

theorem PatCorr.det {pat : alloc.vec.Vec prog.PatElem} {p q : Pattern} (hp : Like.PatCorr pat p)
    (hq : Like.PatCorr pat q) : p = q := by
  simp only [Like.PatCorr] at hp hq
  exact List.map_injective_iff.mpr (fun _ _ h => ofPE_inj h) (hp.symm.trans hq)

theorem OpR.det {o : term.SOp} {p q : Cedarz.Op} (hp : OpR o p) (hq : OpR o q) : p = q := by
  cases hp <;> cases hq <;> first
    | rfl
    | (rename_i h1 _ h2; rw [BytesR.det h1 h2])
    | (rename_i h1 _ h2; rw [PatCorr.det h1 h2])

/-- The fields of a node and the fields of a term, in order. -/
def FieldsR (C : Nat → Term → Prop) (fs : List (alloc.vec.Vec Std.U8 × Std.U32))
    (lfs : List (String × Term)) : Prop :=
  List.Forall₂ (fun f lf => BytesR f.1 lf.1 ∧ C f.2.val lf.2) fs lfs

/-- The children of a node and the subterms of a term, in order. -/
def IdsR (C : Nat → Term → Prop) (ts : List Std.U32) (lts : List Term) : Prop :=
  List.Forall₂ (fun j t => C j.val t) ts lts

/-- A node and a term, its children related by `C`. -/
inductive NodeR (M : KernelProofs.Mem) (C : Nat → Term → Prop) : term.Node → Term → Prop
  | lit (c : prog.Cell) (v : Value) : CellO M v c → Canonical v → NodeR M C (.Lit c) (.lit v)
  | hole (n : Std.U32) : NodeR M C (.Hole n) (.hole n.val)
  | uidh (n : Std.U32) (ty : alloc.vec.Vec Std.U8) (T : EntityType) :
      BytesR ty (encName T) → NodeR M C (.Uidh n ty) (.uidh n.val T)
  | orec (n : Std.U32) (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32))
      (lfs : List (String × Term)) : FieldsR C fs.val lfs → NodeR M C (.Orec n fs) (.orec n.val lfs)
  | record (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)) (lfs : List (String × Term)) :
      FieldsR C fs.val lfs → NodeR M C (.Record fs) (.record lfs)
  | set (ts : alloc.vec.Vec Std.U32) (lts : List Term) : IdsR C ts.val lts →
      NodeR M C (.Set ts) (.set lts)
  | app (o : term.SOp) (lo : Cedarz.Op) (ts : alloc.vec.Vec Std.U32) (lts : List Term) :
      OpR o lo → IdsR C ts.val lts → NodeR M C (.App o ts) (.app lo lts)
  | fails (o : term.SOp) (lo : Cedarz.Op) (ts : alloc.vec.Vec Std.U32) (lts : List Term)
      (e : prog.CedarError) : OpR o lo → IdsR C ts.val lts →
      NodeR M C (.Fails o ts e) (.fails lo lts (toCedarError e))
  | ite (a b c : Std.U32) (ta tb tc : Term) : C a.val ta → C b.val tb → C c.val tc →
      NodeR M C (.Ite a b c) (.ite ta tb tc)
  | not (a : Std.U32) (ta : Term) : C a.val ta → NodeR M C (.Not a) (.not ta)
  | and (a b : Std.U32) (ta tb : Term) : C a.val ta → C b.val tb → NodeR M C (.And a b) (.and ta tb)
  | or (a b : Std.U32) (ta tb : Term) : C a.val ta → C b.val tb → NodeR M C (.Or a b) (.or ta tb)

theorem FieldsR.mono {C C' : Nat → Term → Prop} (hC : ∀ j t, C j t → C' j t) {fs lfs}
    (h : FieldsR C fs lfs) : FieldsR C' fs lfs :=
  List.Forall₂.imp (fun _ _ hf => ⟨hf.1, hC _ _ hf.2⟩) h

theorem IdsR.mono {C C' : Nat → Term → Prop} (hC : ∀ j t, C j t → C' j t) {ts lts}
    (h : IdsR C ts lts) : IdsR C' ts lts :=
  List.Forall₂.imp (fun _ _ hf => hC _ _ hf) h

/-- `NodeR` is monotone in the memory (through `CellO.mono`) and in the child relation. -/
theorem NodeR.mono {M M' : KernelProofs.Mem} {C C' : Nat → Term → Prop}
    (hM : ∀ v c, CellO M v c → CellO M' v c) (hC : ∀ j t, C j t → C' j t) {n t}
    (h : NodeR M C n t) : NodeR M' C' n t := by
  cases h with
  | lit c v h1 h2 => exact .lit c v (hM _ _ h1) h2
  | hole n => exact .hole n
  | uidh n ty T h1 => exact .uidh n ty T h1
  | orec n fs lfs h1 => exact .orec n fs lfs (h1.mono hC)
  | record fs lfs h1 => exact .record fs lfs (h1.mono hC)
  | set ts lts h1 => exact .set ts lts (h1.mono hC)
  | app o lo ts lts h1 h2 => exact .app o lo ts lts h1 (h2.mono hC)
  | fails o lo ts lts e h1 h2 => exact .fails o lo ts lts e h1 (h2.mono hC)
  | ite a b c ta tb tc h1 h2 h3 => exact .ite a b c ta tb tc (hC _ _ h1) (hC _ _ h2) (hC _ _ h3)
  | not a ta h1 => exact .not a ta (hC _ _ h1)
  | and a b ta tb h1 h2 => exact .and a b ta tb (hC _ _ h1) (hC _ _ h2)
  | or a b ta tb h1 h2 => exact .or a b ta tb (hC _ _ h1) (hC _ _ h2)

/-- Id `i` of `nodes` is the term `t`: its node is related to `t`, its children being smaller
    ids of `nodes`. -/
def TR (M : KernelProofs.Mem) (nodes : List term.Node) (i : Nat) (t : Term) : Prop :=
  ∃ h : i < nodes.length, NodeR M (fun j u => if j < i then TR M nodes j u else False) nodes[i] t
termination_by i
decreasing_by assumption

theorem TR_iff {M : KernelProofs.Mem} {nodes : List term.Node} {i : Nat} {t : Term} :
    TR M nodes i t ↔
      ∃ h : i < nodes.length, NodeR M (fun j u => j < i ∧ TR M nodes j u) nodes[i] t := by
  rw [TR]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, hn.mono (fun _ _ h => h) ?_⟩
    intro j u hj; split at hj
    · exact ⟨‹_›, hj⟩
    · exact hj.elim
  · rintro ⟨h, hn⟩
    refine ⟨h, hn.mono (fun _ _ h => h) ?_⟩
    intro j u ⟨hj, hu⟩; simp [hj, hu]

/-! ### Uniqueness -/

theorem CellO.unique' {M : KernelProofs.Mem} {v w : Value} {c : prog.Cell} (hcv : Canonical v)
    (hcw : Canonical w) (hv : CellO M v c) (hw : CellO M w c) : v = w := by
  have ht : valTag v = valTag w := hv.tag.symm.trans hw.tag
  by_cases hb : valTag v = TAG_BOOL
  · obtain ⟨b, rfl⟩ := valTag_bool hb
    obtain ⟨b', rfl⟩ := valTag_bool (ht ▸ hb)
    simp only [CellO, CellR] at hv hw
    cases b <;> cases b' <;> simp_all
  by_cases hi : isNum (valTag v) = true
  · have hn : isNum (toU8 c.tag) = true := by rw [hv.tag]; exact hi
    rw [(hv.cellR.numVal hn).1, (hw.cellR.numVal hn).1]
  · have hi : isNum (valTag v) = false := by simpa using hi
    exact OCorr.unique hcv hcw (hv.ref hb hi).2 (hw.ref (ht ▸ hb) (ht ▸ hi)).2

theorem FieldsR.det {C : Nat → Term → Prop} (hC : ∀ j t u, C j t → C j u → t = u) :
    ∀ {fs lfs lfs'}, FieldsR C fs lfs → FieldsR C fs lfs' → lfs = lfs'
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [FieldsR.det hC t1 t2, Prod.ext (BytesR.det h1.1 h2.1) (hC _ _ _ h1.2 h2.2)]

theorem IdsR.det {C : Nat → Term → Prop} (hC : ∀ j t u, C j t → C j u → t = u) :
    ∀ {ts lts lts'}, IdsR C ts lts → IdsR C ts lts' → lts = lts'
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [IdsR.det hC t1 t2, hC _ _ _ h1 h2]

theorem NodeR.det {M : KernelProofs.Mem} {C : Nat → Term → Prop}
    (hC : ∀ j t u, C j t → C j u → t = u) {n t u} (ht : NodeR M C n t) (hu : NodeR M C n u) :
    t = u := by
  cases ht with
  | lit c v h1 h2 => cases hu with | lit _ w h3 h4 => rw [CellO.unique' h2 h4 h1 h3]
  | hole n => cases hu; rfl
  | uidh n ty T h1 => cases hu with | uidh _ _ T' h2 => rw [encName_inj (BytesR.det h1 h2)]
  | orec n fs lfs h1 => cases hu with | orec _ _ lfs' h2 => rw [FieldsR.det hC h1 h2]
  | record fs lfs h1 => cases hu with | record _ lfs' h2 => rw [FieldsR.det hC h1 h2]
  | set ts lts h1 => cases hu with | set _ lts' h2 => rw [IdsR.det hC h1 h2]
  | app o lo ts lts h1 h2 =>
    cases hu with | app _ lo' _ lts' h3 h4 => rw [OpR.det h1 h3, IdsR.det hC h2 h4]
  | fails o lo ts lts e h1 h2 =>
    cases hu with | fails _ lo' _ lts' _ h3 h4 => rw [OpR.det h1 h3, IdsR.det hC h2 h4]
  | ite a b c ta tb tc h1 h2 h3 =>
    cases hu with
    | ite _ _ _ ta' tb' tc' h4 h5 h6 => rw [hC _ _ _ h1 h4, hC _ _ _ h2 h5, hC _ _ _ h3 h6]
  | not a ta h1 => cases hu with | not _ ta' h2 => rw [hC _ _ _ h1 h2]
  | and a b ta tb h1 h2 =>
    cases hu with | and _ _ ta' tb' h3 h4 => rw [hC _ _ _ h1 h3, hC _ _ _ h2 h4]
  | or a b ta tb h1 h2 =>
    cases hu with | or _ _ ta' tb' h3 h4 => rw [hC _ _ _ h1 h3, hC _ _ _ h2 h4]

/-- An id is at most one term. -/
theorem TR.det {M : KernelProofs.Mem} {nodes : List term.Node} :
    ∀ (i : Nat) {t u : Term}, TR M nodes i t → TR M nodes i u → t = u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t u ht hu
    obtain ⟨h1, n1⟩ := TR_iff.mp ht
    obtain ⟨_, n2⟩ := TR_iff.mp hu
    exact NodeR.det (fun j a b ha hb => ih j ha.1 ha.2 hb.2) n1 n2

end CedarzProofs
