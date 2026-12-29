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
import CedarcProofs.Size.CompileU

/-!
# The sizes of the input that the measures use, bounded by the input size

`compilePolicySetEncodedH` rejects an input whose size `Cedarc.Limits.inputSize inp s` is above
`2^30` (`spec/CedarcSpec/Exec/Limits.lean`). The input measures of `Size/CompileU.lean` are
functions of other sizes of the input: for each static policy `p` the size `exprMeas p.toExpr`,
the node count `exprNodes p.toExpr` and the atom measure `exprAtomMax p.toExpr`; for each
template `t` the size `templateSize t` and the atom measure `templateAtomMax t`; the size
`SchOk.schemaSize s` and the atom measure `schemaAtomMax s` of the schema. This file proves that
each of them is at most a small constant times `inputSize inp s`:

* for every expression `e`, `exprMeas e`, `exprNodes e` and `exprAtomMax e` are at most
  `Limits.exprSize e` (`exprMeas_le_exprSize`, `exprNodes_le_exprSize`,
  `exprAtomMax_le_exprSize`);
* for every template `t` with the id `id`, `templateSize t` is at most
  `3 * Limits.templateSize (id, t)` and `templateAtomMax t` is at most
  `Limits.templateSize (id, t)` (`templateSize_le_limits`, `templateAtomMax_le_limits`);
* for every schema `s`, `SchOk.schemaSize s` is equal to `Limits.schemaSize s`
  (`schemaSize_eq_limits`) and `schemaAtomMax s` is at most `Limits.schemaSize s`
  (`schemaAtomMax_le_limits`).

The number of copies of the block of a policy over the environments `envs` (`copies`) is at most
`max 1 envs.length` (`copies_le`).
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarx.Packed
open Cedarc.Compiler (exprNodes exprNodesList exprNodesRec)

namespace CedarcProofs
namespace SzLim

/-! ### Sums and maxima -/

/-- For all functions `f` and `g`, every constant `c` and every list `l`: if `f x ≤ c + g x` for
    every element `x` of `l`, then the largest `f x` is at most `c` plus the sum of `g`. -/
theorem foldr_max_le_add_sum {α : Type} (f g : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ c + g x) → l.foldr (fun x n => max (f x) n) 0 ≤ c + (l.map g).sum
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := foldr_max_le_add_sum f g c l (fun y hy => h y (by simp [hy]))
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    omega

/-- For all functions `f` and `g` and every list `l`: if `f x ≤ g x` for every element `x` of `l`,
    then the largest `f x` is at most the sum of `g`. -/
theorem foldr_max_le_sum {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldr (fun x n => max (f x) n) 0 ≤ (l.map g).sum := by
  have := foldr_max_le_add_sum f g 0 l (fun x hx => by have := h x hx; omega)
  omega

/-- Every element of a list of natural numbers is at most their sum. -/
theorem le_sum_of_mem {α : Type} (f : α → Nat) {l : List α} {x : α} (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem length_le_sum_one_add (l : List Attr) :
    l.length ≤ (l.map fun k : Attr => 1 + k.toUTF8.size).sum := by
  induction l with
  | nil => simp
  | cons k l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem strs_max_le_sum (l : List Attr) :
    l.foldr (fun p n => max (strAtom p) n) 0 ≤ (l.map fun k : Attr => 1 + k.toUTF8.size).sum :=
  foldr_max_le_sum _ _ l (fun k _ => by unfold strAtom; omega)

/-! ### Expressions -/

theorem exprSize_pos (e : Expr) : 1 ≤ Limits.exprSize e := by
  cases e <;> simp only [Limits.exprSize] <;> omega

theorem exprsSize_length : ∀ xs : List Expr, xs.length ≤ Limits.exprsSize xs
  | [] => by simp [Limits.exprsSize]
  | x :: xs => by
    have := exprsSize_length xs
    simp only [List.length_cons, Limits.exprsSize]; omega

theorem attrsSize_length : ∀ axs : List (Attr × Expr), axs.length ≤ Limits.attrsSize axs
  | [] => by simp [Limits.attrsSize]
  | (_, x) :: axs => by
    have := attrsSize_length axs
    simp only [List.length_cons, Limits.attrsSize]; omega

mutual
/-- For every expression `e`, `exprMeas e` is at most `Limits.exprSize e`. -/
theorem exprMeas_le_exprSize : ∀ e : Expr, exprMeas e ≤ Limits.exprSize e
  | .lit _ | .var _ => by simp only [exprMeas, Limits.exprSize]; omega
  | .ite a b c => by
    have := exprMeas_le_exprSize a; have := exprMeas_le_exprSize b
    have := exprMeas_le_exprSize c
    simp only [exprMeas, Limits.exprSize]; omega
  | .and a b | .or a b | .binaryApp _ a b => by
    have := exprMeas_le_exprSize a; have := exprMeas_le_exprSize b
    simp only [exprMeas, Limits.exprSize]; omega
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ => by
    have := exprMeas_le_exprSize a
    simp only [exprMeas, Limits.exprSize]; omega
  | .extHasAttr a _ l => by
    have := exprMeas_le_exprSize a
    have := length_le_sum_one_add l
    simp only [exprMeas, Limits.exprSize]; omega
  | .set xs | .call _ xs => by
    have := exprsMeas_le_exprsSize xs
    simp only [exprMeas, Limits.exprSize]; omega
  | .record axs => by
    have := attrsMeas_le_attrsSize axs
    simp only [exprMeas, Limits.exprSize]; omega
theorem exprsMeas_le_exprsSize : ∀ xs : List Expr, exprsMeas xs ≤ Limits.exprsSize xs
  | [] => by simp only [exprsMeas, Limits.exprsSize]; omega
  | x :: xs => by
    have := exprMeas_le_exprSize x; have := exprsMeas_le_exprsSize xs
    simp only [exprsMeas, Limits.exprsSize]; omega
theorem attrsMeas_le_attrsSize : ∀ axs : List (Attr × Expr), attrsMeas axs ≤ Limits.attrsSize axs
  | [] => by simp only [attrsMeas, Limits.attrsSize]; omega
  | (_, x) :: axs => by
    have := exprMeas_le_exprSize x; have := attrsMeas_le_attrsSize axs
    simp only [attrsMeas, Limits.attrsSize]; omega
end

mutual
/-- For every expression `e`, `exprNodes e` is at most `Limits.exprSize e`. -/
theorem exprNodes_le_exprSize : ∀ e : Expr, exprNodes e ≤ Limits.exprSize e
  | .lit _ | .var _ => by simp only [exprNodes, Limits.exprSize]; omega
  | .ite a b c => by
    have := exprNodes_le_exprSize a; have := exprNodes_le_exprSize b
    have := exprNodes_le_exprSize c
    simp only [exprNodes, Limits.exprSize]; omega
  | .and a b | .or a b | .binaryApp _ a b => by
    have := exprNodes_le_exprSize a; have := exprNodes_le_exprSize b
    simp only [exprNodes, Limits.exprSize]; omega
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ | .extHasAttr a _ _ => by
    have := exprNodes_le_exprSize a
    simp only [exprNodes, Limits.exprSize]; omega
  | .set xs | .call _ xs => by
    have := exprNodesList_le_exprsSize xs
    simp only [exprNodes, Limits.exprSize]; omega
  | .record axs => by
    have := exprNodesRec_le_attrsSize axs
    simp only [exprNodes, Limits.exprSize]; omega
theorem exprNodesList_le_exprsSize : ∀ xs : List Expr, exprNodesList xs ≤ Limits.exprsSize xs
  | [] => by simp only [exprNodesList, Limits.exprsSize]; omega
  | x :: xs => by
    have := exprNodes_le_exprSize x; have := exprNodesList_le_exprsSize xs
    simp only [exprNodesList, Limits.exprsSize]; omega
theorem exprNodesRec_le_attrsSize : ∀ axs : List (Attr × Expr), exprNodesRec axs ≤ Limits.attrsSize axs
  | [] => by simp only [exprNodesRec, Limits.attrsSize]; omega
  | (_, x) :: axs => by
    have := exprNodes_le_exprSize x; have := exprNodesRec_le_attrsSize axs
    simp only [exprNodesRec, Limits.attrsSize]; omega
end

theorem primAtom_le (p : Prim) : primAtom p ≤ Limits.primSize p := by
  cases p <;> simp [primAtom, Limits.primSize, strAtom, uidAtom, Limits.uidSize, Limits.nameSize]

theorem wPat_eq (p : Pattern) : wPat p = Limits.patSize p := by
  unfold wPat Limits.patSize
  induction p with
  | nil => simp
  | cons e p ih =>
    cases e <;> simp only [List.length_cons, List.map_cons, List.sum_cons, wPatElem,
      Limits.patElemSize] at ih ⊢ <;> omega

theorem unaryAtom_le (o : UnaryOp) : unaryAtom o ≤ Limits.unaryOpSize o := by
  cases o <;> simp [unaryAtom, Limits.unaryOpSize, wPat_eq, tyAtom, Limits.nameSize]

theorem callAtom_le (f : ExtFun) : callAtom f ≤ Limits.extFunSize f := by
  cases f <;> simp [callAtom, Limits.extFunSize, ipAtom]

mutual
/-- For every expression `e`, `exprAtomMax e` is at most `Limits.exprSize e`. -/
theorem exprAtomMax_le_exprSize : ∀ e : Expr, exprAtomMax e ≤ Limits.exprSize e
  | .lit p => by have := primAtom_le p; simp only [exprAtomMax, Limits.exprSize]; omega
  | .var _ => by simp only [exprAtomMax, Limits.exprSize]; omega
  | .ite a b c => by
    have := exprAtomMax_le_exprSize a; have := exprAtomMax_le_exprSize b
    have := exprAtomMax_le_exprSize c
    simp only [exprAtomMax, Limits.exprSize]; omega
  | .and a b | .or a b | .binaryApp _ a b => by
    have := exprAtomMax_le_exprSize a; have := exprAtomMax_le_exprSize b
    simp only [exprAtomMax, Limits.exprSize]; omega
  | .unaryApp o a => by
    have := exprAtomMax_le_exprSize a; have := unaryAtom_le o
    simp only [exprAtomMax, Limits.exprSize]; omega
  | .getAttr a k | .hasAttr a k => by
    have := exprAtomMax_le_exprSize a
    simp only [exprAtomMax, Limits.exprSize, strAtom]; omega
  | .extHasAttr a k ks => by
    have := exprAtomMax_le_exprSize a
    have := length_le_sum_one_add ks
    have := strs_max_le_sum ks
    simp only [exprAtomMax, Limits.exprSize, strAtom] at *; omega
  | .set xs => by
    have := exprsAtomMax_le_exprsSize xs; have := exprsSize_length xs
    simp only [exprAtomMax, Limits.exprSize]; omega
  | .record axs => by
    have := attrsAtomMax_le_attrsSize axs; have := attrsSize_length axs
    simp only [exprAtomMax, Limits.exprSize]; omega
  | .call f xs => by
    have := exprsAtomMax_le_exprsSize xs; have := exprsSize_length xs
    have := callAtom_le f
    simp only [exprAtomMax, Limits.exprSize]; omega
theorem exprsAtomMax_le_exprsSize : ∀ xs : List Expr, exprsAtomMax xs ≤ Limits.exprsSize xs
  | [] => by simp only [exprsAtomMax, Limits.exprsSize]; omega
  | x :: xs => by
    have := exprAtomMax_le_exprSize x; have := exprsAtomMax_le_exprsSize xs
    simp only [exprsAtomMax, Limits.exprsSize]; omega
theorem attrsAtomMax_le_attrsSize : ∀ axs : List (Attr × Expr), attrsAtomMax axs ≤ Limits.attrsSize axs
  | [] => by simp only [attrsAtomMax, Limits.attrsSize]; omega
  | (k, x) :: axs => by
    have := exprAtomMax_le_exprSize x; have := attrsAtomMax_le_attrsSize axs
    simp only [attrsAtomMax, Limits.attrsSize, strAtom]; omega
end

/-! ### Templates -/

theorem scopeT_le (s : ScopeTemplate) (v : Var) :
    scopeTSize s ≤ 2 * Limits.exprSize ((trueifyScope s).toExpr v) ∧
      scopeTAtom s ≤ Limits.exprSize ((trueifyScope s).toExpr v) := by
  cases s with
  | any => simp [trueifyScope, Scope.toExpr, Limits.exprSize, scopeTSize, scopeTAtom]
  | eq u | mem u =>
    cases u with
    | entityUID u =>
      simp only [trueifyScope, Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, Limits.exprSize,
        Limits.primSize, Limits.uidSize, Limits.nameSize, scopeTSize, scopeTAtom, slotAtom,
        uidAtom]
      omega
    | slot _ =>
      simp only [trueifyScope, Scope.toExpr, Limits.exprSize, Limits.primSize, scopeTSize,
        scopeTAtom, slotAtom]
      omega
  | is ety =>
    simp only [trueifyScope, Scope.toExpr, Var.isEntityType, Limits.exprSize,
      Limits.unaryOpSize, Limits.nameSize, scopeTSize, scopeTAtom, tyAtom]
    omega
  | isMem ety u =>
    cases u with
    | entityUID u =>
      simp only [trueifyScope, Scope.toExpr, Var.isEntityType, Var.inEntityUID, Limits.exprSize,
        Limits.unaryOpSize, Limits.primSize, Limits.uidSize, Limits.nameSize, scopeTSize,
        scopeTAtom, slotAtom, uidAtom, tyAtom]
      omega
    | slot _ =>
      simp only [trueifyScope, Scope.toExpr, Var.isEntityType, Limits.exprSize,
        Limits.unaryOpSize, Limits.nameSize, scopeTSize, scopeTAtom, slotAtom, tyAtom]
      omega

theorem exprsSize_map_uid (es : List EntityUID) :
    Limits.exprsSize (es.map fun e => Expr.lit (.entityUID e)) =
      (es.map fun u => 2 + Limits.uidSize u).sum := by
  induction es with
  | nil => simp [Limits.exprsSize]
  | cons u es ih =>
    simp only [List.map_cons, Limits.exprsSize, Limits.exprSize, Limits.primSize, List.sum_cons]
      at ih ⊢
    omega

theorem actionScope_le (asc : ActionScope) :
    actionScopeSize asc ≤ Limits.exprSize asc.toExpr ∧
      actionScopeAtom asc ≤ Limits.exprSize asc.toExpr := by
  cases asc with
  | actionScope s =>
    cases s <;>
      simp [ActionScope.toExpr, Scope.toExpr, Var.eqEntityUID, Var.inEntityUID,
        Var.isEntityType, Limits.exprSize, Limits.primSize, Limits.uidSize, Limits.nameSize,
        Limits.unaryOpSize, actionScopeSize, actionScopeAtom, scopeSize, scopeAtom, uidAtom,
        tyAtom] <;> omega
  | actionInAny es =>
    have h1 := exprsSize_map_uid es
    have h2 : es.length ≤ (es.map fun u => 2 + Limits.uidSize u).sum := by
      have := List.sum_le_sum (l := es) (f := fun _ => 1) (g := fun u => 2 + Limits.uidSize u)
        (fun _ _ => by omega)
      simpa using this
    have h3 := foldr_max_le_sum (fun u => uidAtom u) (fun u => 2 + Limits.uidSize u) es
      (fun u _ => by simp only [uidAtom, Limits.uidSize, Limits.nameSize]; omega)
    simp only [ActionScope.toExpr, Limits.exprSize, actionScopeSize, actionScopeAtom]
    constructor <;> omega

theorem condition_le (c : Condition) : Limits.exprSize c.body ≤ Limits.exprSize c.toExpr := by
  unfold Condition.toExpr
  split
  · exact le_refl _
  · simp only [Limits.exprSize, Limits.unaryOpSize]
    omega

theorem conds_foldl_size : ∀ (l : List Condition) (acc : Expr),
    Limits.exprSize (l.foldl (fun e c => .and c.toExpr e) acc) =
      Limits.exprSize acc + (l.map fun c => 1 + Limits.exprSize c.toExpr).sum
  | [], acc => by simp
  | c :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [conds_foldl_size l (.and c.toExpr acc)]
    simp only [Limits.exprSize]
    omega

/-- For all conditions `cs`, the sum over `cs` of `Limits.exprSize` of the expression of each
    condition is at most `Limits.exprSize cs.toExpr`. -/
theorem conditions_sum_le (cs : Conditions) :
    (cs.map fun c => Limits.exprSize c.toExpr).sum ≤ Limits.exprSize cs.toExpr := by
  unfold Conditions.toExpr
  have hs : (cs.map fun c => Limits.exprSize c.toExpr).sum =
      (cs.reverse.map fun c => Limits.exprSize c.toExpr).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [hs]
  generalize cs.reverse = l
  cases l with
  | nil => simp
  | cons c rest =>
    dsimp only
    rw [conds_foldl_size]
    have : (rest.map fun c => Limits.exprSize c.toExpr).sum ≤
        (rest.map fun c => 1 + Limits.exprSize c.toExpr).sum :=
      List.sum_le_sum (fun _ _ => by omega)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem conditions_le (cs : Conditions) :
    condSize cs ≤ 3 * Limits.exprSize cs.toExpr ∧ condAtom cs ≤ Limits.exprSize cs.toExpr := by
  have hsum := conditions_sum_le cs
  refine ⟨?_, ?_⟩
  · have : condSize cs ≤ (cs.map fun c => 3 * Limits.exprSize c.toExpr).sum := by
      unfold condSize
      apply List.sum_le_sum
      intro c _
      have := exprMeas_le_exprSize c.body
      have := exprSize_pos c.body
      have := condition_le c
      omega
    rw [List.sum_map_mul_left] at this
    omega
  · unfold condAtom
    refine le_trans (foldr_max_le_sum _ (fun c => Limits.exprSize c.toExpr) cs (fun c _ => ?_)) hsum
    exact le_trans (exprAtomMax_le_exprSize c.body) (condition_le c)

/-- **Template sizes.** For every template `t` and id `id`, `templateSize t` is at most
    `3 * Limits.templateSize (id, t)`. -/
theorem templateSize_le_limits (id : PolicyID) (t : Template) :
    templateSize t ≤ 3 * Limits.templateSize (id, t) := by
  obtain ⟨eff, ⟨ps⟩, asc, ⟨rs⟩, cs⟩ := t
  have h1 := (scopeT_le ps .principal).1
  have h2 := (actionScope_le asc).1
  have h3 := (scopeT_le rs .resource).1
  have h4 := (conditions_le cs).1
  simp only [Limits.templateSize, trueified, Policy.toExpr, PrincipalScope.toExpr,
    ResourceScope.toExpr, Limits.exprSize, templateSize]
  omega

/-- **Template atoms.** For every template `t` and id `id`, `templateAtomMax t` is at most
    `Limits.templateSize (id, t)`. -/
theorem templateAtomMax_le_limits (id : PolicyID) (t : Template) :
    templateAtomMax t ≤ Limits.templateSize (id, t) := by
  obtain ⟨eff, ⟨ps⟩, asc, ⟨rs⟩, cs⟩ := t
  have h1 := (scopeT_le ps .principal).2
  have h2 := (actionScope_le asc).2
  have h3 := (scopeT_le rs .resource).2
  have h4 := (conditions_le cs).2
  simp only [Limits.templateSize, trueified, Policy.toExpr, PrincipalScope.toExpr,
    ResourceScope.toExpr, Limits.exprSize, templateAtomMax]
  omega

/-! ### The schema -/

theorem tySz_eq : ∀ (d : Nat) (t : CedarType), SchOk.tySz d t = Limits.typeSize d t
  | 0, _ => by simp [SchOk.tySz, Limits.typeSize]
  | d + 1, t => by
    cases t with
    | set t => simp only [SchOk.tySz, Limits.typeSize, tySz_eq d t]
    | record rty =>
      simp only [SchOk.tySz, Limits.typeSize]
      congr 2
      apply List.map_congr_left
      intro x _
      rw [tySz_eq d]
      simp only [SchOk.strSz]
      omega
    | entity ety => simp only [SchOk.tySz, Limits.typeSize, SchOk.strSz, Limits.nameSize]; omega
    | bool _ | int | string | ext _ => simp only [SchOk.tySz, Limits.typeSize]

theorem namesSize_eq (l : List EntityType) :
    4 * l.length + SchOk.entNodesW l = Limits.namesSize l := by
  unfold SchOk.entNodesW Limits.namesSize
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, SchOk.strSz, Limits.nameSize] at ih ⊢
    omega

theorem typeSize_record_empty :
    Limits.typeSize Cedarc.Schema.maxDepth (.record Map.empty) = 5 := by
  rfl

/-- **Schema sizes.** For every schema `s`, `SchOk.schemaSize s` is equal to
    `Limits.schemaSize s`. -/
theorem schemaSize_eq_limits (s : Schema) : SchOk.schemaSize s = Limits.schemaSize s := by
  unfold SchOk.schemaSize Limits.schemaSize
  congr 1
  · congr 1
    apply List.map_congr_left
    intro x _
    obtain ⟨ety, e⟩ := x
    have hn := namesSize_eq e.ancestors.toList
    cases e with
    | standard se =>
      simp only [SchOk.entSz, Limits.entrySize, SchOk.entryEids, SchOk.eidsSz, SchOk.tagsW,
        EntitySchemaEntry.tags?, EntitySchemaEntry.ancestors, EntitySchemaEntry.attrs,
        SchOk.strSz, Limits.nameSize, tySz_eq] at hn ⊢
      cases se.tags with
      | none => simp only [Limits.tagsSize]; omega
      | some t => simp only [Limits.tagsSize]; omega
    | enum es =>
      simp only [SchOk.entSz, Limits.entrySize, SchOk.entryEids, SchOk.eidsSz, SchOk.tagsW,
        EntitySchemaEntry.tags?, EntitySchemaEntry.ancestors, EntitySchemaEntry.attrs,
        SchOk.strSz, Limits.nameSize, tySz_eq] at hn ⊢
      have h5 : Limits.typeSize Cedarc.Schema.maxDepth (.record Map.empty) = 5 :=
        typeSize_record_empty
      have h0 : (Cedar.Data.Set.empty : Cedar.Data.Set EntityType).toList = [] := rfl
      have he : (es.toList.map SchOk.strSz).sum = (es.toList.map fun s => 4 + s.toUTF8.size).sum :=
        rfl
      simp only [h0, h5, Limits.namesSize, List.map_nil, List.sum_nil, List.length_nil] at hn ⊢
      omega
  · congr 1
    apply List.map_congr_left
    intro x _
    have hp := namesSize_eq x.2.appliesToPrincipal.toList
    have hr := namesSize_eq x.2.appliesToResource.toList
    have hu : ∀ u : EntityUID, SchOk.uidSz u = Limits.uidSize u := fun u => by
      simp only [SchOk.uidSz, SchOk.strSz, Limits.uidSize, Limits.nameSize]; omega
    have ha : (x.2.ancestors.toList.map SchOk.uidSz).sum =
        (x.2.ancestors.toList.map Limits.uidSize).sum := by
      congr 1; exact List.map_congr_left (fun u _ => hu u)
    simp only [SchOk.actW, Limits.actSize, tySz_eq, hu x.1, ha]
    omega

theorem recAtom_le (rty : RecordType) :
    recAtom rty ≤ Limits.typeSize Cedarc.Schema.maxDepth (.record rty) := by
  have h : Cedarc.Schema.maxDepth = 999 + 1 := rfl
  rw [h]
  simp only [Limits.typeSize]
  unfold recAtom
  refine le_trans (foldr_max_le_sum _
    (fun x => 9 + x.1.toUTF8.size + Limits.typeSize 999 x.2.getType) _ (fun x _ => ?_)) ?_
  · unfold strAtom; omega
  · exact Nat.le_add_left _ _

theorem names_max_le (l : List EntityType) :
    l.foldr (fun t n => max (tyAtom t) n) 0 ≤ Limits.namesSize l :=
  foldr_max_le_sum _ _ l (fun t _ => by simp only [tyAtom, Limits.nameSize]; omega)

theorem entAtom_le (x : EntityType × EntitySchemaEntry) : entAtom x ≤ Limits.entrySize x := by
  obtain ⟨ety, e⟩ := x
  cases e with
  | standard se =>
    have h1 := names_max_le se.ancestors.toList
    have h2 := recAtom_le se.attrs
    simp only [entAtom, Limits.entrySize, EntitySchemaEntry.ancestors, EntitySchemaEntry.attrs,
      tyAtom, Limits.nameSize] at h1 h2 ⊢
    omega
  | enum es =>
    have h1 := foldr_max_le_add_sum (fun eid => uidAtom ⟨ety, eid⟩)
      (fun s => 4 + s.toUTF8.size) (Limits.nameSize ety + 8) es.toList
      (fun eid _ => by simp only [uidAtom, Limits.nameSize]; omega)
    have h0 : (Cedar.Data.Set.empty : Cedar.Data.Set EntityType).toList = [] := rfl
    have h5 : recAtom (Map.empty : RecordType) = 0 := rfl
    simp only [entAtom, Limits.entrySize, EntitySchemaEntry.ancestors, EntitySchemaEntry.attrs,
      tyAtom, h0, h5, List.foldr_nil] at h1 ⊢
    simp only [Limits.nameSize] at h1 ⊢
    omega

theorem actAtom_le (x : EntityUID × ActionSchemaEntry) : actAtom x ≤ Limits.actSize x := by
  have h1 := foldr_max_le_sum (fun u => uidAtom u) Limits.uidSize x.2.ancestors.toList
    (fun u _ => by simp only [uidAtom, Limits.uidSize, Limits.nameSize]; omega)
  have h2 := names_max_le x.2.appliesToPrincipal.toList
  have h3 := names_max_le x.2.appliesToResource.toList
  have h4 := recAtom_le x.2.context
  have h5 : uidAtom x.1 ≤ Limits.uidSize x.1 := by
    simp only [uidAtom, Limits.uidSize, Limits.nameSize]; omega
  simp only [actAtom, Limits.actSize]
  omega

/-- **Schema atoms.** For every schema `s`, `schemaAtomMax s` is at most `Limits.schemaSize s`. -/
theorem schemaAtomMax_le_limits (s : Schema) : schemaAtomMax s ≤ Limits.schemaSize s := by
  have h1 := foldr_max_le_sum entAtom Limits.entrySize s.ets.toList (fun x _ => entAtom_le x)
  have h2 := foldr_max_le_sum actAtom Limits.actSize s.acts.toList (fun x _ => actAtom_le x)
  simp only [schemaAtomMax, etsAtomMax, actsAtomMax, Limits.schemaSize]
  omega

/-! ### Environments -/

/-- For all environments `envs` and every policy `p`, `copies envs p` is at most
    `max 1 envs.length`. -/
theorem copies_le (envs : List TypeEnv) (p : Policy) : Pass.copies envs p ≤ max 1 envs.length := by
  unfold Pass.copies Pass.actW
  have := List.length_filter_le (fun env => envs.any fun env' =>
      env'.reqty.action == env.reqty.action &&
        Pass.actionHolds env'.acts env.reqty.action p.actionScope) envs
  split <;> omega

end SzLim
end CedarcProofs
