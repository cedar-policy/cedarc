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
import CedarcProofs.SizePay

/-!
# The arena is bounded by the literals of the input

The literal table of a compiled program has no repeated literal, and each of its literals is a
literal of the code (`SzA.asm_lits_sub`). We define the literals `elits e` of an input
expression `e` (its string and uid literals and the addresses of its `ip` calls on a string
literal), and prove that every literal of the code of each program of a compiled set is a
literal of an input policy or the uid of an action of the schema:

* the level 0 steps of both paths keep the literals of a policy or delete some
  (`fullPolicy_lits`, `decisionPolicy_lits`, `normMerged_lits`);
* every literal of the full code and of the decision code built from typed policies is a literal
  of one of the policies, or the uid of an action of the environments (`fullCode_lits`,
  `decisionCode_lits`, `forbidsCode_lits`, `fullTemplateCode_lits`, `blockCode_lits`); the uids
  that a scope pins are literals of the scope.

Since a literal adds at most its atom and 5 bytes to the arena (`seedLitsList_size_sum`), the
arena of a program has at most `litSum S` bytes for every list `S` that contains the literals of
the code (`compileProg_arena_le_sum`): the sum over `S` of `litAtomMax l + 5`.
-/

open Cedar.Spec Cedar.Data
open Cedarx
open Cedarc Cedarc.Compiler Cedarc.Merged
open Cedar.Validation Cedarc.Pass Cedarc.Normalize Cedarc.Rewrite

namespace CedarcProofs
namespace SzLI

/-! ### The literals of an expression -/

/-- Returns the address literal of the `ip` call `xfn` on `args`: `[.ip ip]` if `xfn` is `ip`,
    `args` is one string literal and the string parses to `ip`, and `[]` otherwise. -/
def eipLits : ExtFun → List Expr → List Lit
  | .ip, [.lit (.string s)] =>
    match Ext.IPAddr.ip s with
    | some ip => [.ip ip]
    | none => []
  | _, _ => []

mutual
/-- Returns the literals of the expression `e`, one per node: its string and uid literals and the
    addresses of its `ip` calls on a string literal. -/
def elits : Expr → List Lit
  | .lit (.string s) => [.str s]
  | .lit (.entityUID u) => [.uid u]
  | .lit _ | .var _ => []
  | .ite a b c => elits a ++ elits b ++ elits c
  | .and a b | .or a b | .binaryApp _ a b => elits a ++ elits b
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ | .extHasAttr a _ _ => elits a
  | .set xs => elitsList xs
  | .record axs => elitsRec axs
  | .call f xs => eipLits f xs ++ elitsList xs

/-- Returns the literals of the expressions of a list. -/
def elitsList : List Expr → List Lit
  | [] => []
  | x :: xs => elits x ++ elitsList xs

/-- Returns the literals of the values of a record. -/
def elitsRec : List (Attr × Expr) → List Lit
  | [] => []
  | (_, x) :: axs => elits x ++ elitsRec axs
end

/-- Returns the literals of the policies `ps`. -/
def polLits (ps : List Policy) : List Lit := elitsList (ps.map Policy.toExpr)

/-- Returns the uids of the actions of the environments `envs`, as literals. -/
def actLits (envs : List TypeEnv) : List Lit := (IR.envActions envs).map Lit.uid

/-- Returns the literals of the template `t`: those of its trueified policy. -/
def templateLits (t : Template) : List Lit := elits (trueified default t).toExpr

/-- Returns the bytes that the literal `l` adds to an arena: its atom and 5. -/
def litW (l : Lit) : Nat := litAtomMax l + 5

/-- Returns the sum of `litW` over the literals of `S`. -/
def litSum (S : List Lit) : Nat := (S.map litW).sum

theorem app_sub {α : Type} {a b a' b' : List α} (h1 : a ⊆ a') (h2 : b ⊆ b') : a ++ b ⊆ a' ++ b' :=
  List.append_subset.2 ⟨fun _ hx => List.mem_append_left _ (h1 hx),
    fun _ hx => List.mem_append_right _ (h2 hx)⟩

theorem mem_elitsList {l : Lit} : ∀ {xs : List Expr}, l ∈ elitsList xs ↔ ∃ x ∈ xs, l ∈ elits x
  | [] => by simp [elitsList]
  | x :: xs => by
    simp only [elitsList, List.mem_append, List.mem_cons, mem_elitsList (xs := xs)]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact ⟨x, .inl rfl, h⟩
      · exact ⟨y, .inr hy, h⟩
    · rintro ⟨y, rfl | hy, h⟩
      · exact .inl h
      · exact .inr ⟨y, hy, h⟩

theorem elitsList_append (l l' : List Expr) : elitsList (l ++ l') = elitsList l ++ elitsList l' := by
  induction l with
  | nil => simp [elitsList]
  | cons x l ih => simp [elitsList, ih]

theorem elitsList_sub {l' l : List Expr} (h : ∀ x ∈ l', x ∈ l) : elitsList l' ⊆ elitsList l :=
  fun _ ha => by
    obtain ⟨x, hx, ha⟩ := mem_elitsList.1 ha
    exact mem_elitsList.2 ⟨x, h x hx, ha⟩

theorem elits_sub_polLits {p : Policy} {ps : List Policy} (h : p ∈ ps) :
    elits p.toExpr ⊆ polLits ps :=
  fun _ ha => mem_elitsList.2 ⟨p.toExpr, List.mem_map_of_mem h, ha⟩

/-! ### The literals of a typing -/

theorem ipLits_sub (f : ExtFun) (xs : List MTypedExpr) :
    SzA.ipLits f xs ⊆ eipLits f (MTypedExpr.untypedList xs) := by
  intro l hl
  unfold SzA.ipLits at hl
  split at hl
  · simp only [MTypedExpr.untypedList, MTypedExpr.untyped, eipLits]
    split <;> split at hl <;> simp_all
  · simp at hl

mutual
theorem mlits_sub : ∀ m : MTypedExpr, SzA.mlits m ⊆ elits m.untyped
  | .lit p _ => by
    cases p <;> simp [SzA.mlits, MTypedExpr.untyped, elits]
  | .var _ _ => by simp [SzA.mlits]
  | .ite a b c _ => by
    simp only [SzA.mlits, MTypedExpr.untyped, elits]
    exact app_sub (app_sub (mlits_sub a) (mlits_sub b)) (mlits_sub c)
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    simp only [SzA.mlits, MTypedExpr.untyped, elits]
    exact app_sub (mlits_sub a) (mlits_sub b)
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    simp only [SzA.mlits, MTypedExpr.untyped, elits]
    exact mlits_sub a
  | .set xs _ => by
    simp only [SzA.mlits, MTypedExpr.untyped, elits]
    exact mlitsList_sub xs
  | .record axs _ => by
    simp only [SzA.mlits, MTypedExpr.untyped, elits]
    exact mlitsRec_sub axs
  | .call f xs _ => by
    simp only [SzA.mlits, MTypedExpr.untyped, elits]
    exact app_sub (ipLits_sub f xs) (mlitsList_sub xs)

theorem mlitsList_sub : ∀ xs : List MTypedExpr,
    SzA.mlitsList xs ⊆ elitsList (MTypedExpr.untypedList xs)
  | [] => by simp [SzA.mlitsList]
  | x :: xs => by
    simp only [SzA.mlitsList, MTypedExpr.untypedList, elitsList]
    exact app_sub (mlits_sub x) (mlitsList_sub xs)

theorem mlitsRec_sub : ∀ axs : List (Attr × MTypedExpr),
    SzA.mlitsRec axs ⊆ elitsRec (MTypedExpr.untypedRec axs)
  | [] => by simp [SzA.mlitsRec]
  | (_, x) :: axs => by
    simp only [SzA.mlitsRec, MTypedExpr.untypedRec, elitsRec]
    exact app_sub (mlits_sub x) (mlitsRec_sub axs)
end

/-! ### The level 0 steps -/

theorem foldAnd_lits : ∀ (a : Expr) (R : List Expr), elits (foldAnd a R) = elits a ++ elitsList R
  | a, [] => by simp [foldAnd, elitsList]
  | a, r :: R => by
    simp only [foldAnd]
    rw [foldAnd_lits]
    simp [elits, elitsList]

theorem conjAny_lits : ∀ (y : Expr) (zs : List Expr), elits (conjAny y zs) = elits y ++ elitsList zs
  | y, [] => by simp [conjAny, elitsList]
  | y, z :: zs => by
    simp only [conjAny, elits]
    rw [conjAny_lits]
    simp [elitsList]

theorem spine_lits : ∀ b : Expr, elitsList ((spineE b).1 :: (spineE b).2) = elits b
  | .and a c => by
    have ih := spine_lits a
    simp only [spineE]
    rw [← List.cons_append, elitsList_append, ih]
    simp [elitsList, elits]
  | .lit _ | .var _ | .ite _ _ _ | .or _ _ | .unaryApp _ _ | .binaryApp _ _ _ | .getAttr _ _
  | .hasAttr _ _ | .extHasAttr _ _ _ | .set _ | .record _ | .call _ _ => by
    simp [spineE, elitsList]

/-- The literals of `rassocAt i b` are literals of `b`: it has the conjuncts of `b`. -/
theorem rassocAt_lits (i : Nat) (b : Expr) : elits (rassocAt i b) ⊆ elits b := by
  unfold rassocAt
  have hs := spine_lits b
  dsimp only
  generalize (spineE b).1 :: (spineE b).2 = L at hs ⊢
  rw [← hs]
  split
  · intro x hx; rw [hs]; exact hx
  · rename_i s S hd
    have h1 : elitsList (s :: S) ⊆ elitsList L :=
      elitsList_sub fun x hx => List.mem_of_mem_drop (by rw [hd]; exact hx)
    split
    · rw [conjAny_lits]
      simpa only [elitsList] using h1
    · rename_i h t ht
      have h2 : elitsList (h :: t) ⊆ elitsList L :=
        elitsList_sub fun x hx => List.mem_of_mem_take (by rw [ht]; exact hx)
      simp only [elits]
      rw [foldAnd_lits, conjAny_lits]
      simp only [elitsList] at h1 h2
      exact List.append_subset.2 ⟨h2, h1⟩

theorem rassocBody_lits (b : Expr) : elits (rassocBody b) ⊆ elits b := by
  unfold rassocBody
  split
  · exact List.Subset.refl _
  · exact rassocAt_lits _ _

theorem dedupBody_lits (seen : List Expr) (b : Expr) : elits (dedupBody seen b) ⊆ elits b := by
  unfold dedupBody
  have hs := spine_lits b
  have hsub := elitsList_sub (SzF.dedupList_sub seen (spineList b))
  generalize dedupList seen (spineList b) = l at hsub ⊢
  unfold spineList at hsub
  rw [hs] at hsub
  cases l with
  | nil => simp [foldL, elits]
  | cons h t =>
    simp only [foldL]
    rw [foldAnd_lits]
    simpa only [elitsList] using hsub

/-- States that every literal of the bodies of the conditions `cs'` is a literal of a body of
    the conditions `cs`. -/
def CondSub (cs' cs : Conditions) : Prop :=
  ∀ l, (∃ c ∈ cs', l ∈ elits c.body) → ∃ c ∈ cs, l ∈ elits c.body

theorem cond_toExpr_lits (c : Condition) : elits c.toExpr = elits c.body := by
  unfold Condition.toExpr
  split <;> simp [elits]

theorem foldl_cond_lits {l : Lit} : ∀ (L : List Condition) (init : Expr),
    l ∈ elits (L.foldl (fun e c => .and c.toExpr e) init) ↔
      l ∈ elits init ∨ ∃ c ∈ L, l ∈ elits c.body
  | [], init => by simp
  | c :: L, init => by
    simp only [List.foldl_cons]
    rw [foldl_cond_lits L]
    simp only [elits, List.mem_append, cond_toExpr_lits, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨c', hc', h⟩)
      · exact .inr ⟨c, .inl rfl, h⟩
      · exact .inl h
      · exact .inr ⟨c', .inr hc', h⟩
    · rintro (h | ⟨c', rfl | hc', h⟩)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr ⟨c', hc', h⟩

theorem conditions_lits {l : Lit} (cs : Conditions) :
    l ∈ elits (Conditions.toExpr cs) ↔ ∃ c ∈ cs, l ∈ elits c.body := by
  unfold Conditions.toExpr
  split
  · rename_i hrev
    have : cs = [] := List.reverse_eq_nil_iff.1 hrev
    subst this
    simp [elits]
  · rename_i c cs' hrev
    rw [foldl_cond_lits, cond_toExpr_lits]
    have hm : ∀ x, x ∈ cs ↔ x = c ∨ x ∈ cs' := fun x => by
      rw [← List.mem_reverse, hrev, List.mem_cons]
    constructor
    · rintro (h | ⟨c', hc', h⟩)
      · exact ⟨c, (hm c).2 (.inl rfl), h⟩
      · exact ⟨c', (hm c').2 (.inr hc'), h⟩
    · rintro ⟨c', hc', h⟩
      rcases (hm c').1 hc' with rfl | hc'
      · exact .inl h
      · exact .inr ⟨c', hc', h⟩

theorem policy_lits_of {p q : Policy} (hP : q.principalScope = p.principalScope)
    (hA : q.actionScope = p.actionScope) (hR : q.resourceScope = p.resourceScope)
    (hc : CondSub q.condition p.condition) : elits q.toExpr ⊆ elits p.toExpr := by
  intro l hl
  simp only [Policy.toExpr, elits, List.mem_append, hP, hA, hR] at hl ⊢
  rcases hl with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ((conditions_lits _).2 (hc l ((conditions_lits _).1 h)))))

theorem condSub_map {f : Condition → Condition} {cs : Conditions}
    (h : ∀ c ∈ cs, elits (f c).body ⊆ elits c.body) : CondSub (cs.map f) cs := by
  rintro l ⟨c', hc', hl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  exact ⟨c, hc, h c hc hl⟩

theorem dedupConds_lits : ∀ (seen : List Expr) (cs : Conditions), CondSub (dedupConds seen cs) cs
  | _, [] => by simp [dedupConds, CondSub]
  | seen, c :: cs => by
    have ih := dedupConds_lits (condSeen c ++ seen) cs
    have hc : elits (dedupCond seen c).body ⊆ elits c.body := by
      unfold dedupCond
      split
      · exact dedupBody_lits seen c.body
      · exact List.Subset.refl _
    rintro l ⟨c', hc', hl⟩
    simp only [dedupConds, List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact ⟨c, List.mem_cons_self .., hc hl⟩
    · obtain ⟨c'', hc'', h⟩ := ih l ⟨c', hc', hl⟩
      exact ⟨c'', List.mem_cons_of_mem _ hc'', h⟩

theorem dedupPolicy_lits (p : Policy) : elits (dedupPolicy p).toExpr ⊆ elits p.toExpr :=
  policy_lits_of rfl rfl rfl (dedupConds_lits _ _)

theorem rassocPolicy_lits (p : Policy) : elits (rassocPolicy p).toExpr ⊆ elits p.toExpr :=
  policy_lits_of rfl rfl rfl (condSub_map fun c _ => rassocBody_lits c.body)

theorem splitPolicy_lits (k : Nat) (p : Policy) : elits (splitPolicy k p).toExpr ⊆ elits p.toExpr := by
  unfold splitPolicy
  split
  · rename_i c cs hc
    refine policy_lits_of rfl rfl rfl ?_
    rw [hc]
    rintro l ⟨c', hc', hl⟩
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact ⟨c, List.mem_cons_self .., rassocAt_lits k c.body hl⟩
    · exact ⟨c', List.mem_cons_of_mem _ hc', hl⟩
  · exact List.Subset.refl _

/-- The literals of the policy that `Normalize.normMerged p m` returns are literals of `p`. -/
theorem normMerged_lits (p : Policy) (m : Merged.MTypedExpr) :
    elits (normMerged p m).1.toExpr ⊆ elits p.toExpr := by
  unfold normMerged normMergedShare
  dsimp only
  split
  · exact rassocPolicy_lits p
  · exact List.Subset.trans (splitPolicy_lits _ _) (rassocPolicy_lits p)

theorem retypeWith_lits (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    elits (retypeWith envs a).1.toExpr ⊆ elits a.1.toExpr := by
  unfold retypeWith
  split
  · exact List.Subset.refl _
  · split
    · exact dedupPolicy_lits a.1
    · exact List.Subset.refl _

/-- The literals of the policy that the level 0 steps of the full path return are literals of
    the policy `a.1`. -/
theorem fullPolicy_lits (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    elits (Steps.fullPolicy envs a).1.toExpr ⊆ elits a.1.toExpr := by
  unfold Steps.fullPolicy
  exact List.Subset.trans (normMerged_lits _ _) (retypeWith_lits envs a)

/-- The literals of the policy that the level 0 steps of the decision path return are literals
    of the policy `a.1`. -/
theorem decisionPolicy_lits (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr) :
    elits (Steps.decisionPolicy envs a).1.toExpr ⊆ elits a.1.toExpr := by
  unfold Steps.decisionPolicy
  exact List.Subset.trans (normMerged_lits _ _) (retypeWith_lits envs a)

/-! ### The literals of the codes -/

/-- States that the literals of the expression of the typing `m` are in `S`. -/
def PeL (S : List Lit) (m : Merged.MTypedExpr) : Prop := elits m.untyped ⊆ S

/-- States that the uids `us` are in `S`, as literals. -/
def PuL (S : List Lit) (us : List EntityUID) : Prop := ∀ u ∈ us, Lit.uid u ∈ S

theorem pinOf_lits {v : Var} {p : Policy} {u : EntityUID} (h : IR.pinOf v p = some u) :
    Lit.uid u ∈ elits p.toExpr := by
  unfold IR.pinOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    rename_i hs <;>
    simp [Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr, hs, Scope.toExpr,
      Var.eqEntityUID, elits]

theorem codeLits_of_okF {S : List Lit} : ∀ {c : IR.Code},
    SzF.CodeOK (PeL S) (PuL S) (fun _ => True) c → SzA.codeLits c ⊆ S
  | .expr m, h => List.Subset.trans (mlits_sub m) h
  | .actionEq u, h => by
    simp only [SzA.codeLits]
    exact fun _ hx => by rw [List.mem_singleton.1 hx]; exact h u (List.mem_singleton_self _)
  | .uidIn _ us t e, h => by
    simp only [SzA.codeLits]
    refine List.append_subset.2 ⟨List.append_subset.2 ⟨?_, codeLits_of_okF h.2.1⟩,
      codeLits_of_okF h.2.2⟩
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact h.1 u hu
  | .typeIs _ _ t e, h => by
    simp only [SzA.codeLits]
    exact List.append_subset.2 ⟨codeLits_of_okF h.2.1, codeLits_of_okF h.2.2⟩
  | .seq t e, h | .cond t e, h | .handle t e, h => by
    simp only [SzA.codeLits]
    exact List.append_subset.2 ⟨codeLits_of_okF h.1, codeLits_of_okF h.2⟩
  | .guard m t, h => by
    simp only [SzA.codeLits]
    exact List.append_subset.2 ⟨List.Subset.trans (mlits_sub m) h.1, codeLits_of_okF h.2⟩
  | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _ | .halt, _ | .skip, _ => by
    simp [SzA.codeLits]

theorem codeLits_of_okD {S : List Lit} : ∀ {c : IR.Code},
    SzD.CodeOK (PeL S) (fun _ => PuL S) (fun _ => True) c → SzA.codeLits c ⊆ S
  | .expr m, h => List.Subset.trans (mlits_sub m) h
  | .actionEq u, h => by
    simp only [SzA.codeLits]
    exact fun _ hx => by rw [List.mem_singleton.1 hx]; exact h u (List.mem_singleton_self _)
  | .uidIn _ us t e, h => by
    simp only [SzA.codeLits]
    refine List.append_subset.2 ⟨List.append_subset.2 ⟨?_, codeLits_of_okD h.2.1⟩,
      codeLits_of_okD h.2.2⟩
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact h.1 u hu
  | .typeIs _ _ t e, h => by
    simp only [SzA.codeLits]
    exact List.append_subset.2 ⟨codeLits_of_okD h.2.1, codeLits_of_okD h.2.2⟩
  | .seq t e, h | .cond t e, h | .handle t e, h => by
    simp only [SzA.codeLits]
    exact List.append_subset.2 ⟨codeLits_of_okD h.1, codeLits_of_okD h.2⟩
  | .guard m t, h => by
    simp only [SzA.codeLits]
    exact List.append_subset.2 ⟨List.Subset.trans (mlits_sub m) h.1, codeLits_of_okD h.2⟩
  | .lit _, _ | .pick _, _ | .setRes _, _ | .setErr _, _ | .halt, _ | .skip, _ => by
    simp [SzA.codeLits]

theorem actLits_mem {envs : List TypeEnv} {u : EntityUID} (h : u ∈ IR.envActions envs) :
    Lit.uid u ∈ actLits envs :=
  List.mem_map_of_mem (f := Lit.uid) h

theorem andClosed_lits (S : List Lit) : SzD.AndClosed (PeL S) := by
  intro a b x h
  simp only [PeL, Merged.MTypedExpr.untyped, elits] at h
  exact List.append_subset.1 h

section
open SzF FullPath

/-- For all environments `envs`, modes, policies with typings `pms` such that each typing is the
    merged typing of its policy over `envs`, and every list `S` that contains the literals of
    every policy of `pms` and the uids of the actions of `envs`, every literal of
    `FullPath.codeOf envs mode pms` is in `S`. -/
theorem codeOf_lits {envs : List TypeEnv} (mode : Mode)
    {pms : List (Policy × Merged.MTypedExpr)} {S : List Lit}
    (hT : ∀ pm ∈ pms, mergedIn pm.1 envs = .ok pm.2)
    (hS : ∀ pm ∈ pms, elits pm.1.toExpr ⊆ S) (hA : actLits envs ⊆ S) :
    SzA.codeLits (codeOf envs mode pms) ⊆ S := by
  have hok := codeOf_ok (envs := envs) (Pe := PeL S) (Pu := PuL S) (Pt := fun _ => True)
    (fun a b anns h => andClosed_lits S a b anns h)
    (fun us m h => by
      simp only [PeL, Pass.classTyping, Proof.Merged.untyped_restrict] at h ⊢; exact h)
    (fun _ _ _ => trivial) (fun us _ hus u hu => hA (actLits_mem (hus u hu))) mode
    (fun pm hpm => ⟨by simp only [PeL, SzF.mergedIn_untyped (hT pm hpm)]; exact hS pm hpm,
      fun v u hp u' hu' => by
        rw [List.mem_singleton.1 hu']; exact hS pm hpm (pinOf_lits hp)⟩)
  exact codeLits_of_okF hok

/-- **Literals of the full code.** For all environments `envs`, modes, policies `ps` and typings
    `ms` such that `mergedIn p envs` returns the typing at the position of `p`, every literal of
    `Steps.fullCode envs mode ps ms` is a literal of a policy of `ps` or the uid of an action of
    `envs`. -/
theorem fullCode_lits {envs : List TypeEnv} (mode : Mode) {ps : Policies}
    {ms : List Merged.MTypedExpr} (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    SzA.codeLits (Steps.fullCode envs mode ps ms) ⊆ polLits ps ++ actLits envs := by
  obtain ⟨-, h2, h3⟩ := fullPolicies_inv hT
  have hq : ∀ q ∈ (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst,
      elits q.toExpr ⊆ polLits ps ++ actLits envs := by
    intro q hq
    simp only [Steps.policiesAll, List.map_map, List.mem_map, Function.comp_def] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact List.Subset.trans (fullPolicy_lits envs a)
      (List.Subset.trans (elits_sub_polLits (List.of_mem_zip ha).1) (List.subset_append_left _ _))
  unfold Steps.fullCode Steps.fullCode3
  rw [h3]
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.fst = qs at h2 hq ⊢
  generalize (Steps.policiesAll Steps.fullPolicy envs ps ms).map Prod.snd = ms' at h2 ⊢
  refine codeOf_lits mode ?_ (fun pm hpm => hq pm.1 (List.of_mem_zip hpm).1)
    (List.subset_append_right _ _)
  intro pm hpm
  clear hq
  induction h2 with
  | nil => simp at hpm
  | cons hq _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hpm
    rcases hpm with rfl | hpm
    · exact hq
    · exact ih hpm

/-- **Literals of the full code of a template block.** For all environments `envs`, modes,
    policies `p` and typings `m` such that `mergedIn p envs` returns `m`, every literal of
    `FullPath.codeOf envs mode [Normalize.normMerged p m]` is a literal of `p` or the uid of an
    action of `envs`. -/
theorem fullTemplateCode_lits {envs : List TypeEnv} (mode : Mode) {p : Policy}
    {m : Merged.MTypedExpr} (h : mergedIn p envs = .ok m) :
    SzA.codeLits (codeOf envs mode [Normalize.normMerged p m]) ⊆ elits p.toExpr ++ actLits envs := by
  obtain ⟨-, hq⟩ := Proof.normMerged_inv h
  refine codeOf_lits mode (fun pm hpm => ?_) (fun pm hpm => ?_) (List.subset_append_right _ _)
  · simp only [List.mem_singleton] at hpm
    subst hpm
    exact hq
  · simp only [List.mem_singleton] at hpm
    subst hpm
    exact List.Subset.trans (normMerged_lits p m) (List.subset_append_left _ _)

end

section
open SzD DecisionPath

/-- For all environments `envs`, items `all` and every list `S` that contains the literals of
    the typing and of the policy of every item of `all` and the uids of the actions of `envs`,
    every literal of `DecisionPath.codeOfItems envs all` is in `S`. -/
theorem codeOfItems_lits {envs : List TypeEnv} {all : List Item} {S : List Lit}
    (hall : ∀ x ∈ all, PeL S x.2.2 ∧ elits x.2.1.toExpr ⊆ S) (hA : actLits envs ⊆ S) :
    SzA.codeLits (codeOfItems envs all) ⊆ S := by
  have hc := codeOK_codeOfItems
    (Q := fun x : Item => PeL S x.2.2 ∧ elits x.2.1.toExpr ⊆ S)
    (P := PeL S) (U := fun _ => PuL S) (T := fun _ => True) (envs := envs) hall
    (fun keep x x' hx e => by
      rw [restrictItem_some e]
      simp only [PeL, Proof.Merged.untyped_restrict]
      exact hx)
    (fun v x u hx hp u' hu' => by
      rw [List.mem_singleton.1 hu']
      exact hx.2 (pinOf_lits hp))
    (fun g hg u hu => hA (actLits_mem (classList_actions hg u hu)))
    (fun bs us hb hus u hu => by
      obtain ⟨b, hb', hub⟩ := hus u hu
      exact hb b hb' u hub)
    (fun _ _ _ _ => trivial)
    (fun x hx => codeOK_block (andClosed_lits S) hx.1)
  exact codeLits_of_okD hc.2

/-- **Literals of the decision code.** For all environments `envs`, policies `ps` and typings
    `ms` such that `mergedIn p envs` returns the typing at the position of each policy `p`,
    every literal of `Steps.decisionCode envs ps ms` is a literal of a policy of `ps` or the uid
    of an action of `envs`. -/
theorem decisionCode_lits {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    SzA.codeLits (Steps.decisionCode envs ps ms) ⊆ polLits ps ++ actLits envs := by
  rw [decisionCode_eq]
  refine codeOfItems_lits (fun x hx => ?_) (List.subset_append_right _ _)
  obtain ⟨a1, -, a3⟩ := (decItems_facts hT).2.2 x hx
  unfold decPolicies Steps.policiesAll at a1
  simp only [List.map_map, List.mem_map, Function.comp_def] at a1
  obtain ⟨a, ha, e⟩ := a1
  have hx1 : elits x.2.1.toExpr ⊆ polLits ps ++ actLits envs := by
    rw [← e]
    exact List.Subset.trans (decisionPolicy_lits envs a)
      (List.Subset.trans (elits_sub_polLits (List.of_mem_zip ha).1) (List.subset_append_left _ _))
  exact ⟨by simp only [PeL, a3]; exact hx1, hx1⟩

/-- **Literals of the forbids code.** Under the hypothesis of `decisionCode_lits`, every literal
    of `DecisionPath.codeOf envs (forbidsAsPermits ps ms)` is a literal of a forbid of `ps` or
    the uid of an action of `envs`. -/
theorem forbidsCode_lits {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hT : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    SzA.codeLits (DecisionPath.codeOf envs (forbidsAsPermits ps ms)) ⊆
      polLits (SzI.forbidsOf ps) ++ actLits envs := by
  refine codeOfItems_lits (fun it hit => ?_) (List.subset_append_right _ _)
  have hmem := index_mem hit
  unfold forbidsAsPermits at hmem
  obtain ⟨⟨p, m⟩, hpm, e⟩ := List.mem_map.1 hmem
  have hpm' := (List.mem_filter.1 hpm).1
  have hf : p ∈ SzI.forbidsOf ps :=
    List.mem_filter.2 ⟨(List.of_mem_zip hpm').1, (List.mem_filter.1 hpm).2⟩
  have e1 : it.2.1 = { p with effect := .permit } := by rw [← e]
  have e2 : it.2.2 = m := by rw [← e]
  have hu : m.untyped = p.toExpr := SzD.mergedIn_untyped (zip_forall₂_mem hT hpm')
  have hp : elits p.toExpr ⊆ polLits (SzI.forbidsOf ps) ++ actLits envs :=
    List.Subset.trans (elits_sub_polLits hf) (List.subset_append_left _ _)
  refine ⟨?_, ?_⟩
  · simp only [PeL, e2, hu]; exact hp
  · rw [e1]; exact hp

/-- **Literals of a decision block.** For every policy `p`, environments `envs` and typing `m`
    that `mergedIn p envs` returns, every literal of
    `DecisionPath.codeOf envs [Normalize.normMerged p m]` is a literal of `p` or the uid of an
    action of `envs`. -/
theorem blockCode_lits {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (hm : mergedIn p envs = .ok m) :
    SzA.codeLits (DecisionPath.codeOf envs [Normalize.normMerged p m]) ⊆
      elits p.toExpr ++ actLits envs := by
  obtain ⟨-, hf⟩ := blockItems_facts hm
  refine codeOfItems_lits (fun x hx => ?_) (List.subset_append_right _ _)
  obtain ⟨a1, -, a3⟩ := hf x hx
  have hx1 : elits x.2.1.toExpr ⊆ elits p.toExpr ++ actLits envs := by
    rw [a1]; exact List.Subset.trans (normMerged_lits p m) (List.subset_append_left _ _)
  exact ⟨by simp only [PeL, a3]; exact hx1, hx1⟩

end

/-! ### Templates -/

theorem actLits_envsLive {t : Template} {s : Schema} :
    actLits (envsLive t s) ⊆ actLits s.environments := by
  intro l hl
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show l ∈ (IR.envActions (envsLive t s)).map Lit.uid from hl)
  refine List.mem_map_of_mem (f := Lit.uid) ?_
  simp only [IR.envActions, List.mem_eraseDups, List.mem_map] at hu ⊢
  obtain ⟨e, he, rfl⟩ := hu
  exact ⟨e, SzI.envsLive_sub he, rfl⟩

/-! ### The arena -/

theorem seedLitsList_size_sum : ∀ (ls : List Lit) (a : Packed.Arena) (refs : Array Packed.Ref),
    (Packed.seedLitsList a refs ls).1.data.size ≤ a.data.size + litSum ls
  | [], a, refs => by simp [Packed.seedLitsList, litSum]
  | l :: ls, a, refs => by
    have ih := fun a refs => seedLitsList_size_sum ls a refs
    cases l with
    | str s =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushStr s).1 (refs.push (a.pushStr s).2)
      rw [SzA.pushStr_size] at this
      simp only [litSum, List.map_cons, List.sum_cons, litW, litAtomMax, strAtom] at this ⊢
      omega
    | uid u =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushUid (Packed.encName u.ty) u.eid).1
        (refs.push (a.pushUid (Packed.encName u.ty) u.eid).2)
      rw [SzA.pushUid_size] at this
      simp only [litSum, List.map_cons, List.sum_cons, litW, litAtomMax, uidAtom] at this ⊢
      omega
    | ip net =>
      simp only [Packed.seedLitsList]
      have := ih (a.pushIpNet net).1 (refs.push (a.pushIpNet net).2)
      rw [SzA.pushIpNet_size] at this
      simp only [litSum, List.map_cons, List.sum_cons, litW, litAtomMax, ipAtom] at this ⊢
      omega

theorem litSum_le_of_sublist {l S : List Lit} (h : l.Sublist S) : litSum l ≤ litSum S := by
  induction h with
  | slnil => exact le_refl _
  | cons _ _ ih => simp only [litSum, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons _ _ ih => simp only [litSum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem litSum_le_of_subperm {l S : List Lit} (h : l.Subperm S) : litSum l ≤ litSum S := by
  obtain ⟨l', hp, hs⟩ := h
  have : litSum l' = litSum l := by unfold litSum; exact (hp.map _).sum_eq
  rw [← this]
  exact litSum_le_of_sublist hs

/-- **Arena of a program by the literals of its code.** For every program `pp` that
    `compileProg ets nres c` returns and every list `S` that contains the literals of `c`, the
    arena of `pp` has at most `litSum S` bytes. -/
theorem compileProg_arena_le_sum {ets : EntitySchema} {nres : Nat} {c : IR.Code} {pp : Packed.PProg}
    {S : List Lit} (h : compileProg ets nres c = .ok pp) (hS : SzA.codeLits c ⊆ S) :
    pp.arena.data.size ≤ litSum S := by
  obtain ⟨cp, hcp, -, -, ha⟩ := SzW.compileProg_parts h
  rw [ha, resolveHints_progCode_lits]
  simp only [IR.assemble] at hcp
  obtain ⟨⟨L, code⟩, h₁, hq⟩ := except_bind_ok_iff.1 hcp
  simp only [Except.ok.injEq] at hq
  subst hq
  dsimp only
  have h4 := seedLitsList_size_sum L.toList {} #[]
  have h0 : ({} : Packed.Arena).data.size = 0 := rfl
  rw [h0] at h4
  have h5 : (Packed.seedLits L).1.data.size ≤ litSum L.toList := by
    simpa [Packed.seedLits] using h4
  obtain ⟨hn, hs⟩ := SzA.asm_lits_sub h₁
  exact le_trans h5 (litSum_le_of_subperm (hn.subperm fun _ hx => hS (hs _ hx)))

end SzLI
end CedarcProofs
