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

/-
  CedarcSpec.Thm.Compiler.Size — the code of an expression has at most five
  instructions per node of the expression (`compileExpr_length`).

  `compileAt` compiles each node once and emits at most three instructions of
  its own: `&&` and `||` emit a conditional jump, a `jmp` and a `pushBool`.
  The bound is `cost ks m`: `1` for a node whose expression is in `ks`, which
  compiles to a `dup` (or to a `raise` or a `pushBool`), and `5` plus the cost
  of its children for any other. The claim is that such a node's code has at
  least two instructions fewer than its cost (`compileAtL_length`). The two
  pay for sharing a node `s` of the leftmost path: `bindThen` emits the code
  of `s`, then the code of the node with `s` shared, then a `nip`. The first
  occurrence of `s` is then a `dup`: the nodes above it on the leftmost path
  are not shared yet (`Compiler.cands` stops at the first that is), so the cost
  descends to it (`cost_bind`), and `cost ks s - 1` is saved, which with the
  two pays for the code of `s` and the `nip`.

  `ks` is the list of the shared expressions (`keys ctx`); `shift` does not
  change it.
-/
module

public import CedarcSpec.Thm.Compiler.CompileRun
import all CedarcSpec.Exec.Compiler
import all CedarcSpec.Exec.MergedTyping
import all CedarcSpec.Thm.Compiler.CompileRun

namespace Cedarc.Compiler

open Cedarx
open Cedar.Spec Cedar.Validation
open Cedarc.Merged

/-! ### Sizes -/

mutual
/-- The number of nodes of an expression. -/
@[expose] public def exprNodes : Expr → Nat
  | .lit _ | .var _ => 1
  | .ite a b c => 1 + exprNodes a + exprNodes b + exprNodes c
  | .and a b | .or a b | .binaryApp _ a b => 1 + exprNodes a + exprNodes b
  | .unaryApp _ a | .getAttr a _ | .hasAttr a _ | .extHasAttr a _ _ => 1 + exprNodes a
  | .set xs | .call _ xs => 1 + exprNodesList xs
  | .record axs => 1 + exprNodesRec axs

@[expose] public def exprNodesList : List Expr → Nat
  | [] => 0
  | x :: xs => exprNodes x + exprNodesList xs

@[expose] public def exprNodesRec : List (Attr × Expr) → Nat
  | [] => 0
  | (_, x) :: axs => exprNodes x + exprNodesRec axs
end

/-- The size of a merged typing: the number of nodes of its expression. -/
@[expose] public def mnodes (m : MTypedExpr) : Nat := exprNodes (MTypedExpr.untyped m)

/-- The shared expressions. -/
@[expose] public def keys (ctx : SCtx) : List Expr := ctx.map (·.1)

mutual
/-- The bound on the code of `m` when the expressions `ks` are shared. -/
public def cost (ks : List Expr) : MTypedExpr → Nat
  | m@(.lit _ _) | m@(.var _ _) => if MTypedExpr.untyped m ∈ ks then 1 else 5
  | m@(.ite a b c _) => if MTypedExpr.untyped m ∈ ks then 1 else 5 + cost ks a + cost ks b + cost ks c
  | m@(.and a b _) | m@(.or a b _) | m@(.binaryApp _ a b _) =>
    if MTypedExpr.untyped m ∈ ks then 1 else 5 + cost ks a + cost ks b
  | m@(.unaryApp _ a _) | m@(.getAttr a _ _) | m@(.hasAttr a _ _) | m@(.extHasAttr a _ _ _) =>
    if MTypedExpr.untyped m ∈ ks then 1 else 5 + cost ks a
  | m@(.set xs _) | m@(.call _ xs _) => if MTypedExpr.untyped m ∈ ks then 1 else 5 + costList ks xs
  | m@(.record axs _) => if MTypedExpr.untyped m ∈ ks then 1 else 5 + costRec ks axs

public def costList (ks : List Expr) : List MTypedExpr → Nat
  | [] => 0
  | x :: xs => cost ks x + costList ks xs

public def costRec (ks : List Expr) : List (Attr × MTypedExpr) → Nat
  | [] => 0
  | (_, x) :: axs => cost ks x + costRec ks axs
end

/-- The cost of the children of `m`. -/
def kids (ks : List Expr) : MTypedExpr → Nat
  | .lit _ _ | .var _ _ => 0
  | .ite a b c _ => cost ks a + cost ks b + cost ks c
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => cost ks a + cost ks b
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => cost ks a
  | .set xs _ | .call _ xs _ => costList ks xs
  | .record axs _ => costRec ks axs

theorem cost_eq (ks : List Expr) (m : MTypedExpr) :
    cost ks m = if MTypedExpr.untyped m ∈ ks then 1 else 5 + kids ks m := by
  cases m <;> simp [cost, kids, Nat.add_assoc]

theorem cost_key {ks : List Expr} {m : MTypedExpr} (h : MTypedExpr.untyped m ∈ ks) : cost ks m = 1 := by
  rw [cost_eq]; simp [h]

theorem cost_nokey {ks : List Expr} {m : MTypedExpr} (h : MTypedExpr.untyped m ∉ ks) :
    cost ks m = 5 + kids ks m := by
  rw [cost_eq]; simp [h]

theorem one_le_cost (ks : List Expr) (m : MTypedExpr) : 1 ≤ cost ks m := by
  rw [cost_eq]; split <;> omega

theorem costRec_eq (ks : List Expr) : ∀ axs : List (Attr × MTypedExpr),
    costRec ks axs = costList ks (axs.map Prod.snd)
  | [] => by simp [costRec, costList]
  | (_, x) :: axs => by simp [costRec, costList, costRec_eq ks axs]

mutual
theorem cost_mono (e : Expr) (ks : List Expr) (m : MTypedExpr) : cost (e :: ks) m ≤ cost ks m := by
    by_cases h : MTypedExpr.untyped m ∈ ks
    · rw [cost_key h, cost_key (List.mem_cons_of_mem _ h)]; exact Nat.le_refl 1
    · rw [cost_nokey h]
      by_cases h' : MTypedExpr.untyped m = e
      · rw [cost_key (by simp [h'])]; omega
      · rw [cost_nokey (by simp [h, h'])]
        have := kids_mono e ks m
        omega
  termination_by (sizeOf m, 1)

theorem kids_mono (e : Expr) (ks : List Expr) : ∀ m : MTypedExpr, kids (e :: ks) m ≤ kids ks m
  | .lit _ _ | .var _ _ => by simp [kids]
  | .ite a b c _ => by
    simp only [kids]
    have := cost_mono e ks a; have := cost_mono e ks b; have := cost_mono e ks c; omega
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    simp only [kids]; have := cost_mono e ks a; have := cost_mono e ks b; omega
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    simp only [kids]; exact cost_mono e ks a
  | .set xs _ | .call _ xs _ => by simp only [kids]; exact costList_mono e ks xs
  | .record axs _ => by simp only [kids]; exact costRec_mono e ks axs
  termination_by m => (sizeOf m, 0)

theorem costList_mono (e : Expr) (ks : List Expr) : ∀ xs : List MTypedExpr,
    costList (e :: ks) xs ≤ costList ks xs
  | [] => by simp [costList]
  | x :: xs => by
    simp only [costList]; have := cost_mono e ks x; have := costList_mono e ks xs; omega
  termination_by xs => (sizeOf xs, 0)

theorem costRec_mono (e : Expr) (ks : List Expr) : ∀ axs : List (Attr × MTypedExpr),
    costRec (e :: ks) axs ≤ costRec ks axs
  | [] => by simp [costRec]
  | (_, x) :: axs => by
    simp only [costRec]; have := cost_mono e ks x; have := costRec_mono e ks axs; omega
  termination_by axs => (sizeOf axs, 0)
end

mutual
theorem cost_nil : ∀ m : MTypedExpr, cost [] m = 5 * mnodes m
  | .lit _ _ | .var _ _ => by simp [cost, mnodes, MTypedExpr.untyped, exprNodes]
  | .ite a b c _ => by
    simp [cost, mnodes, MTypedExpr.untyped, exprNodes, cost_nil a, cost_nil b, cost_nil c]; omega
  | .and a b _ | .or a b _ | .binaryApp _ a b _ => by
    simp [cost, mnodes, MTypedExpr.untyped, exprNodes, cost_nil a, cost_nil b]; omega
  | .unaryApp _ a _ | .getAttr a _ _ | .hasAttr a _ _ | .extHasAttr a _ _ _ => by
    simp [cost, mnodes, MTypedExpr.untyped, exprNodes, cost_nil a]; omega
  | .set xs _ | .call _ xs _ => by
    simp [cost, mnodes, MTypedExpr.untyped, exprNodes, costList_nil xs]; omega
  | .record axs _ => by
    simp [cost, mnodes, MTypedExpr.untyped, exprNodes, costRec_nil axs]; omega

theorem costList_nil : ∀ xs : List MTypedExpr, costList [] xs = 5 * exprNodesList (MTypedExpr.untypedList xs)
  | [] => by simp [costList, MTypedExpr.untypedList, exprNodesList]
  | x :: xs => by
    simp [costList, MTypedExpr.untypedList, exprNodesList, cost_nil x, costList_nil xs, mnodes]; omega

theorem costRec_nil : ∀ axs : List (Attr × MTypedExpr), costRec [] axs = 5 * exprNodesRec (MTypedExpr.untypedRec axs)
  | [] => by simp [costRec, MTypedExpr.untypedRec, exprNodesRec]
  | (_, x) :: axs => by
    simp [costRec, MTypedExpr.untypedRec, exprNodesRec, cost_nil x, costRec_nil axs, mnodes]; omega
end

/-! ### The leftmost path -/

/-- A node of the leftmost path is smaller than the node. -/
theorem leftPath_nodes : ∀ {m s : MTypedExpr}, s ∈ leftPath m → mnodes s < mnodes m
  | .ite a _ _ _, s, h | .and a _ _, s, h | .or a _ _, s, h | .unaryApp _ a _, s, h
  | .binaryApp _ a _ _, s, h | .getAttr a _ _, s, h | .hasAttr a _ _, s, h
  | .extHasAttr a _ _ _, s, h | .set (a :: _) _, s, h | .call _ (a :: _) _, s, h
  | .record ((_, a) :: _) _, s, h => by
    simp only [leftPath, List.mem_cons] at h
    rcases h with rfl | h
    · simp [mnodes, MTypedExpr.untyped, MTypedExpr.untypedList, MTypedExpr.untypedRec, exprNodes, exprNodesList, exprNodesRec] <;> omega
    · have := leftPath_nodes h
      simp [mnodes, MTypedExpr.untyped, MTypedExpr.untypedList, MTypedExpr.untypedRec, exprNodes, exprNodesList, exprNodesRec] at this ⊢
      omega
  | .lit _ _, s, h | .var _ _, s, h | .set [] _, s, h | .call _ [] _, s, h | .record [] _, s, h => by
    simp [leftPath] at h

/-- The leftmost path goes down: each node is larger than the nodes after it. -/
theorem leftPath_pairwise : ∀ m : MTypedExpr, (leftPath m).Pairwise (fun x y => mnodes y < mnodes x)
  | .ite a _ _ _ | .and a _ _ | .or a _ _ | .unaryApp _ a _
  | .binaryApp _ a _ _ | .getAttr a _ _ | .hasAttr a _ _
  | .extHasAttr a _ _ _ | .set (a :: _) _ | .call _ (a :: _) _
  | .record ((_, a) :: _) _ => by
    simp only [leftPath]
    exact List.Pairwise.cons (fun _ h => leftPath_nodes h) (leftPath_pairwise a)
  | .lit _ _ | .var _ _ | .set [] _ | .call _ [] _ | .record [] _ => by simp [leftPath]
  termination_by m => sizeOf m
  decreasing_by all_goals (simp_wf; omega)

/-- A node with a leftmost path: its first child `a` heads the path, and
    replacing the cost of `a` is all that adding a key to the others can do. -/
theorem leftPath_head : ∀ {m s : MTypedExpr}, s ∈ leftPath m →
    ∃ a, leftPath m = a :: leftPath a ∧
      ∀ e ks, kids (e :: ks) m + cost ks a ≤ kids ks m + cost (e :: ks) a
  | .ite a b c _, _, _ => ⟨a, rfl, fun e ks => by
      simp only [kids]; have := cost_mono e ks b; have := cost_mono e ks c; omega⟩
  | .and a b _, _, _ | .or a b _, _, _ | .binaryApp _ a b _, _, _ => ⟨a, rfl, fun e ks => by
      simp only [kids]; have := cost_mono e ks b; omega⟩
  | .unaryApp _ a _, _, _ | .getAttr a _ _, _, _ | .hasAttr a _ _, _, _
  | .extHasAttr a _ _ _, _, _ => ⟨a, rfl, fun e ks => by simp only [kids]; omega⟩
  | .set (a :: xs) _, _, _ | .call _ (a :: xs) _, _, _ => ⟨a, rfl, fun e ks => by
      simp only [kids, costList]; have := costList_mono e ks xs; omega⟩
  | .record ((_, a) :: axs) _, _, _ => ⟨a, rfl, fun e ks => by
      simp only [kids, costRec]; have := costRec_mono e ks axs; omega⟩
  | .lit _ _, _, h | .var _ _, _, h | .set [] _, _, h | .call _ [] _, _, h | .record [] _, _, h => by
    simp [leftPath] at h

/-- Sharing a node `s` of the leftmost path of `m` replaces its first
    occurrence by a `dup`, if the nodes above it are not shared: the cost of
    `m` drops by the cost of `s`, less one. -/
theorem cost_bind : ∀ {m s : MTypedExpr} {ks : List Expr}, s ∈ leftPath m → MTypedExpr.untyped m ∉ ks →
    (∀ t ∈ leftPath m, mnodes s < mnodes t → MTypedExpr.untyped t ∉ ks) →
    cost (MTypedExpr.untyped s :: ks) m + cost ks s ≤ cost ks m + 1
  | m, s, ks, hs, hm, hup => by
    obtain ⟨a, hp, hk⟩ := leftPath_head hs
    have hne : MTypedExpr.untyped m ≠ MTypedExpr.untyped s := fun h => by
      have := leftPath_nodes hs; simp [mnodes, h] at this
    rw [cost_nokey hm, cost_nokey (by simp [hm, hne])]
    have hk := hk (MTypedExpr.untyped s) ks
    rw [hp, List.mem_cons] at hs
    rcases hs with he | hs
    · have h1 : cost (MTypedExpr.untyped s :: ks) a = 1 := cost_key (by simp [he])
      rw [← he] at hk h1; omega
    · have ha : a ∈ leftPath m := by rw [hp]; simp
      have ha' : MTypedExpr.untyped a ∉ ks := hup a ha (leftPath_nodes hs)
      have := cost_bind hs ha' (fun t ht => hup t (by rw [hp]; exact List.mem_cons_of_mem _ ht))
      omega
  termination_by m => sizeOf m
  decreasing_by
    exact leftPath_lt (by rw [hp]; simp)

/-! ### The shared nodes -/

theorem keys_shift (ctx : SCtx) : keys (shift ctx) = keys ctx := by
  simp [keys, shift, List.map_map, Function.comp_def]

theorem keys_cons_shift (e : Expr) (n : Nat) (ctx : SCtx) :
    keys ((e, n) :: shift ctx) = e :: keys ctx := by
  rw [← keys_shift ctx]; rfl

theorem lookupS_none_iff {ctx : SCtx} {x : Expr} : lookupS ctx x = none ↔ x ∉ keys ctx := by
  simp only [lookupS, keys, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq, List.mem_map,
    not_exists, not_and]

theorem mem_takeWhile_imp {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact mem_takeWhile_imp h
    · simp at h

theorem pairwise_attach {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) :
    l.attach.Pairwise (fun x y => R x.1 y.1) :=
  List.pairwise_map.1 (by rw [List.attach_map_subtype_val]; exact h)

theorem takeWhile_above {α : Type} (f : α → Nat) (p : α → Bool) : ∀ (l : List α),
    l.Pairwise (fun x y => f y < f x) → ∀ s ∈ l.takeWhile p, ∀ t ∈ l, f s < f t → p t = true
  | [], _, s, hs, _, _, _ => by simp at hs
  | x :: xs, hl, s, hs, t, ht, hst => by
    rw [List.takeWhile_cons] at hs
    split at hs
    · rename_i hx
      rcases List.mem_cons.1 hs with rfl | hs
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact hx
        · exact absurd hst (Nat.not_lt.2 (Nat.le_of_lt ((List.pairwise_cons.1 hl).1 t ht)))
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact hx
        · exact takeWhile_above f p xs (List.pairwise_cons.1 hl).2 s hs t ht hst
    · simp at hs

/-- What `bindThen` needs of the nodes it shares: on the leftmost path, not
    shared yet, with none of the nodes above them shared, the deepest first. -/
public def BindOK (ctx : SCtx) (m : MTypedExpr) (cs : List MTypedExpr) : Prop :=
  (∀ s ∈ cs, s ∈ leftPath m ∧ MTypedExpr.untyped s ∉ keys ctx ∧
    ∀ t ∈ leftPath m, mnodes s < mnodes t → MTypedExpr.untyped t ∉ keys ctx) ∧
  cs.Pairwise (fun x y => mnodes x < mnodes y)

theorem candsL_ok (ctx : SCtx) (m : MTypedExpr) : BindOK ctx m (candsL ctx m) := by
  have hpw : ((leftPath m).attach).Pairwise (fun x y => mnodes y.1 < mnodes x.1) :=
    pairwise_attach (leftPath_pairwise m)
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    simp only [cands, List.mem_reverse, List.mem_filter] at hs'
    have hp := mem_takeWhile_imp hs'.1
    refine ⟨s'.2, ?_, fun t ht hst => ?_⟩
    · simpa [lookupS_none_iff] using hp
    · have := takeWhile_above (fun x => mnodes x.1) _ _ hpw s' hs'.1 ⟨t, ht⟩
        (List.mem_attach _ _) hst
      simpa [lookupS_none_iff] using this
  · simp only [candsL, cands, List.pairwise_map, List.pairwise_reverse]
    exact (hpw.sublist (List.takeWhile_sublist _)).filter _

theorem BindOK.tail {ctx : SCtx} {m s : MTypedExpr} {cs : List MTypedExpr} (h : BindOK ctx m (s :: cs)) :
    BindOK ((MTypedExpr.untyped s, 0) :: shift ctx) m cs := by
  obtain ⟨h₁, h₂⟩ := h
  have hlt := (List.pairwise_cons.1 h₂).1
  have hne : ∀ x, mnodes s < mnodes x → MTypedExpr.untyped x ≠ MTypedExpr.untyped s := fun x hx he => by
    simp [mnodes, he] at hx
  refine ⟨fun s' hs' => ?_, (List.pairwise_cons.1 h₂).2⟩
  obtain ⟨a, b, c⟩ := h₁ s' (List.mem_cons_of_mem _ hs')
  rw [keys_cons_shift]
  simp only [List.mem_cons, not_or]
  refine ⟨a, ⟨hne s' (hlt s' hs'), b⟩, fun t ht hst => ?_⟩
  exact ⟨hne t (Nat.lt_trans (hlt s' hs') hst), c t ht hst⟩

/-! ### The bound -/

theorem extOps_length {f : ExtFun} {n : Nat} {ops : List Instr} (h : extOps f n = some ops) :
    ops.length = 1 := by
  cases f <;> simp [extOps] at h <;> subst h <;> rfl

theorem splitsL_nokey {ctx : SCtx} {m : MTypedExpr} (h : splitsL ctx m = true) :
    MTypedExpr.untyped m ∉ keys ctx := by
  simp only [splitsL, splits, Bool.and_eq_true, Option.isNone_iff_eq_none, lookupM_eq] at h
  exact lookupS_none_iff.1 h.1.1.2

theorem compileListL_length_of :
    ∀ {xs : List MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : SCtx} {bodies : List (List Instr)}
      {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base (ctx : SCtx) lits' (code : List Instr),
        compileAtL lits base x ctx = .ok (lits', code) → code.length ≤ cost (keys ctx) x) →
      compileListL xs base lits ctx = .ok (bodies, base', lits') →
      bodies.flatten.length ≤ costList (keys ctx) xs
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := compileListL_cons_ok.1 h
    have p₁ := hx x (by simp) _ _ _ _ _ h₁
    have p₂ := compileListL_length_of (fun y hy => hx y (by simp [hy])) h₂
    rw [keys_shift] at p₂
    simp only [List.flatten_cons, List.length_append, costList]
    omega

mutual

/-- The code of `m` has at most `cost` instructions, two fewer if `m` is not
    shared. -/
public theorem compileAtL_length :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      compileAtL lits base m ctx = .ok (lits', code) →
      code.length ≤ cost (keys ctx) m ∧ (MTypedExpr.untyped m ∉ keys ctx → code.length + 2 ≤ cost (keys ctx) m)
  | m, lits, base, ctx, lits', code, h => by
    have h1 := one_le_cost (keys ctx) m
    have h5 : MTypedExpr.untyped m ∉ keys ctx → 5 ≤ cost (keys ctx) m := fun hm => by
      rw [cost_nokey hm]; omega
    by_cases hd : m.deadEverywhere = true
    · rw [compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by simpa using h1, fun hm => by have := h5 hm; simp; omega⟩
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by simpa using h1, fun hm => by have := h5 hm; simp; omega⟩
    | none =>
    cases hl : lookupS ctx (MTypedExpr.untyped m) with
    | some k =>
      rw [compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨by simpa using h1, fun hm => ?_⟩
      rw [← lookupS_none_iff] at hm; simp [hm] at hl
    | none =>
      rw [compileAtL_miss hd hf hl] at h
      have hm := lookupS_none_iff.1 hl
      have := bindThenL_length (fun s hs => leftPath_lt (candsL_sub hs)) hm (candsL_ok ctx m) h
      exact ⟨by omega, fun _ => this⟩
  termination_by m => (sizeOf m, 2, 0)

/-- Jumping code: the code of `m` and at most one jump. -/
public theorem condAtL_length :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {on : Bool} {lits' : Array Lit}
      {code : List Compiler.Slot},
      condAtL lits base m ctx on = .ok (lits', code) → code.length ≤ cost (keys ctx) m + 1
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases condAtL_and_ok.1 h with ⟨hs, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_length h₁
        have p₂ := condAtL_length h₂
        rw [cost_nokey (splitsL_nokey hs)]
        simp only [kids]
        cases on <;> simp <;> omega
      · have := (compileAtL_length h₁).1; simp; omega
    | .or a b _, h =>
      rcases condAtL_or_ok.1 h with ⟨hs, _, _, h₁, _, h₂, rfl⟩ | ⟨-, _, h₁, rfl⟩
      · have p₁ := condAtL_length h₁
        have p₂ := condAtL_length h₂
        rw [cost_nokey (splitsL_nokey hs)]
        simp only [kids]
        cases on <;> simp <;> omega
      · have := (compileAtL_length h₁).1; simp; omega
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := (condAtL_leaf_ok (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      have := (compileAtL_length h₁).1; simp; omega
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

/-- `let s₁ in … let sₙ in m`: each `sᵢ` is paid by its first occurrence in `m`. -/
public theorem bindThenL_length :
    ∀ {cs : List MTypedExpr} {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit}
      {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) → MTypedExpr.untyped m ∉ keys ctx →
      BindOK ctx m cs →
      bindThenL cs lits base m ctx = .ok (lits', code) → code.length + 2 ≤ cost (keys ctx) m
  | [], m, lits, base, ctx, lits', code, _, hm, _, h => by
    rw [bindThenL_nil] at h
    exact nodeL_length hm h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, hm, hok, h => by
    obtain ⟨_, si, h₁, ri, h₂, rfl⟩ := bindThenL_cons_ok.1 h
    obtain ⟨hsp, hsk, hup⟩ := hok.1 s (by simp)
    have hne : MTypedExpr.untyped m ≠ MTypedExpr.untyped s := fun he => by
      have := leftPath_nodes hsp; simp [mnodes, he] at this
    have hm' : MTypedExpr.untyped m ∉ keys ((MTypedExpr.untyped s, 0) :: shift ctx) := by
      rw [keys_cons_shift]; simp [hne, hm]
    have p₁ := (compileAtL_length h₁).2 hsk
    have p₂ := bindThenL_length (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hm' hok.tail h₂
    rw [keys_cons_shift] at p₂
    have := cost_bind hsp hm hup
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

/-- The node itself: at most three instructions of its own. -/
public theorem nodeL_length :
    ∀ {m : MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : SCtx} {lits' : Array Lit} {code : List Instr},
      MTypedExpr.untyped m ∉ keys ctx → nodeL lits base m ctx = .ok (lits', code) →
      code.length + 2 ≤ cost (keys ctx) m
  | m, lits, base, ctx, lits', code, hm, h => by
    rw [cost_nokey hm]
    match m, h with
    | .lit (.bool _) _, h =>
      rw [nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids]
    | .lit (.int _) _, h =>
      rw [nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids]
    | .lit (.string _) _, h =>
      rw [nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids]
    | .lit (.entityUID _) _, h =>
      rw [nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids]
    | .var _ _, h =>
      rw [nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp [kids]
    | .ite a b d _, h =>
      rcases nodeL_ite_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₂⟩ | ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · have := (compileAtL_length h₂).1; simp [kids]; omega
      · have := (compileAtL_length h₂).1; simp [kids]; omega
      · have := condAtL_length h₁
        have := (compileAtL_length h₂).1
        have := (compileAtL_length h₃).1
        simp [kids]; omega
    | .and a b _, h =>
      rcases nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · have := (compileAtL_length h₂).1; simp [kids]; omega
      · have := (compileAtL_length h₁).1; simp [kids]; omega
      · have := condAtL_length h₁
        have := (compileAtL_length h₂).1
        simp [kids]; omega
    | .or a b _, h =>
      rcases nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · have := (compileAtL_length h₂).1; simp [kids]; omega
      · have := (compileAtL_length h₁).1; simp [kids]; omega
      · have := condAtL_length h₁
        have := (compileAtL_length h₂).1
        simp [kids]; omega
    | .unaryApp _ e _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_unaryApp_ok.1 h
      have := (compileAtL_length h₁).1; simp [kids]; omega
    | .binaryApp _ a b _, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := nodeL_binaryApp_ok.1 h
      have := (compileAtL_length h₁).1
      have := (compileAtL_length h₂).1
      rw [keys_shift] at this
      simp [kids]; omega
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_getAttr_ok.1 h
      have := (compileAtL_length h₁).1; simp [kids]; omega
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_hasAttr_ok.1 h
      have := (compileAtL_length h₁).1; simp [kids]; omega
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := nodeL_extHasAttr_ok.1 h
      have := (compileAtL_length h₁).1; simp [kids]; omega
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_set_ok.1 h
      have := compileListL_length_of (fun x hx _ _ _ _ _ hc => (compileAtL_length hc).1) h₁
      simp only [List.length_append, List.length_cons, List.length_nil, kids]; omega
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := nodeL_record_ok.1 h
      have := compileListL_length_of (fun x hx _ _ _ _ _ hc => ?_) h₁
      · simp only [List.length_append, List.length_cons, List.length_nil, kids, costRec_eq]; omega
      · obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact (compileAtL_length hc).1
    | .call xfn args _, h =>
      cases hops : extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (nodeL_call_ext_ok hops).1 h
        have := compileListL_length_of (fun x hx _ _ _ _ _ hc => (compileAtL_length hc).1) h₁
        simp only [List.length_append, extOps_length hops, kids]; omega
      | none =>
        obtain ⟨s, ty', rfl⟩ := nodeL_call_ctor_args hops h
        cases xfn <;> simp only [extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_decimal_ok.1 h; simp only [List.length_singleton]; omega)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_datetime_ok.1 h; simp only [List.length_singleton]; omega)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_duration_ok.1 h; simp only [List.length_singleton]; omega)
          | (obtain ⟨_, _, -, rfl⟩ := nodeL_ip_ok.1 h; simp only [List.length_singleton]; omega)
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals apply Prod.Lex.left
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hp
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

/-- The code of an expression, compiled from its merged typing, has at most
    five instructions per node of the expression, less two. -/
public theorem compileExpr_length {lits lits' : Array Lit} {base : Nat} {m : MTypedExpr}
    {code : List Instr} (h : compileExpr lits base m = .ok (lits', code)) :
    code.length + 2 ≤ 5 * mnodes m := by
  have := (compileAtL_length (m := m) (ctx := []) h).2 (by simp [keys])
  simpa [keys, cost_nil] using this

end Cedarc.Compiler
