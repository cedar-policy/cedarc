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
  CedarcSpec.Thm.Pass.Size — the size of the codes (`Exec/FullPath.lean`,
  `Exec/DecisionPath.lean`), by `IR.bound` (`Thm/Program/Size.lean`).

  Each path copies a policy into at most one branch per environment of
  the schema. A branch is a leaf of the dispatch on classes of actions
  (`dispatchIn`) and of the splits on the principal's and the resource's type
  (`typeChain`). A class serves the environments of its actions and a group
  the environments of its type. Classes of actions are disjoint, and so are
  the groups of a split, and none is empty, so the leaves are at most
  `width envs` (`width_classes`, `groupsOf_sum`). A leaf holds a sublist of
  the policies, each at most once.

  * `FullPath.codeOf_bound`: the full code has a bound of at most `(E + 1) * (S + 10) + 1`,
    `E` the number of environments and `S` the bound of the blocks of all the
    policies (`5 * n + 5` for a policy of `n` nodes). The policies scoped to
    every action are outside the dispatch, once more.
  * `DecisionPath.codeOf_bound`: the decision code has a bound of at most
    `E * (dsize ps + 11) + 1`, `dsize ps` being `5 * n + 12` summed over the
    policies: the block of a policy of `n` nodes is at most `5 * n + 8`
    (`block_bound`), and the index on the principal and the resource adds four. The
    item of a policy has the nodes of `p.toExpr`, as its typing is the policy's
    restricted (`restrict_size`); until the decision path used the typing of the policy
    the item had at most two nodes more, and the constant was `5 * n + 22`.
  * `compilePolicySet_full_size`, `compilePolicySet_decision_size`: the same
    for the program `compilePolicySet` packs, whose policies are typed by
    `mergedIn` (as many nodes as `p.toExpr`); `classTyping` keeps the nodes.
    `environments_length`, `environments_sq`: the number of environments.
-/
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Authorization.Normalize
import CedarcSpec.Thm.Pass.Tree
import CedarcSpec.Thm.Program.Size
import CedarcSpec.Thm.Compiler.Size
import CedarcSpec.Thm.Compiler.CompileCorrect
import CedarcSpec.Thm.Authorization.PolicyP
import CedarcSpec.Thm.Authorization.StepsP
import CedarcSpec.Thm.Pass.Full
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Pass.Simplify

namespace Cedarc.Pass

open Cedar.Spec Cedar.Validation
open Cedarc.IR Cedarc.Compiler Cedarc.Merged Cedarc.FullPath

/-! ### Lists -/

theorem sum_map_add {α : Type} (g h : α → Nat) : ∀ l : List α,
    (l.map fun x => g x + h x).sum = (l.map g).sum + (l.map h).sum
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add g h l]; omega

theorem sum_map_mul {α : Type} (g : α → Nat) (k : Nat) : ∀ l : List α,
    (l.map fun x => g x * k).sum = (l.map g).sum * k
  | [] => by simp
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_map_mul g k l, Nat.add_mul]

theorem sum_le_sum {α : Type} {g h : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, g x ≤ h x) →
    (l.map g).sum ≤ (l.map h).sum
  | [], _ => by simp
  | x :: l, H => by
    simp only [List.map_cons, List.sum_cons]
    have := H x (by simp)
    have := sum_le_sum (l := l) (fun y hy => H y (List.mem_cons_of_mem _ hy))
    omega

theorem sum_zero {α : Type} {g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, g x = 0) → (l.map g).sum = 0
  | [], _ => rfl
  | x :: l, H => by
    simp only [List.map_cons, List.sum_cons, H x (by simp),
      sum_zero (l := l) (fun y hy => H y (List.mem_cons_of_mem _ hy))]

theorem sublist_sum_le {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem perm_sum_eq {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sum_filter_add {α : Type} (p : α → Bool) (f : α → Nat) : ∀ l : List α,
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum
  | [] => rfl
  | x :: l => by
    have := sum_filter_add p f l
    cases hx : p x <;> simp [hx] <;> omega

theorem forall₂_sum_le {α β : Type} {R : α → β → Prop} {f : α → Nat} {g : β → Nat} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → (∀ a ∈ xs, ∀ b, R a b → g b ≤ f a) →
      (ys.map g).sum ≤ (xs.map f).sum
  | [], [], .nil, _ => by simp
  | _ :: _, _ :: _, .cons h hs, H => by
    simp only [List.map_cons, List.sum_cons]
    have := H _ (by simp) _ h
    have := forall₂_sum_le hs (fun a ha => H a (List.mem_cons_of_mem _ ha))
    omega

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (H : ∀ a b, R a b → g b = f a) : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ys.map g = xs.map f
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp [H _ _ h, forall₂_map_eq H hs]

theorem forall₂_mem {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ b ∈ ys, ∃ a ∈ xs, R a b
  | [], [], .nil, _, h => by simp at h
  | _ :: _, _ :: _, .cons h hs, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, h'⟩ := forall₂_mem hs b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

theorem forall₂_imp {α β : Type} {P Q : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ P xs ys → (∀ x ∈ xs, ∀ y, P x y → Q x y) → List.Forall₂ Q xs ys
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, H =>
    .cons (H _ (by simp) _ h) (forall₂_imp hs (fun x hx => H x (List.mem_cons_of_mem _ hx)))

theorem forall₂_map_left {α β γ : Type} {f : α → γ} {R : γ → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun x y => R (f x) y) xs ys →
      List.Forall₂ R (xs.map f) ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall₂_map_left hs)

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
  termination_by l => l.length
  decreasing_by
    simp only [List.length_cons]
    have := List.length_filter_le (fun b => !b == a) l
    omega

/-- The elements that pass the tests `ps` are at most all of them, if each
    passes at most one. -/
theorem sum_filter_le {β : Type} (ps : List (β → Bool)) : ∀ (xs : List β),
    (∀ x ∈ xs, (ps.map fun p => if p x then 1 else 0).sum ≤ 1) →
    (ps.map fun p => (xs.filter p).length).sum ≤ xs.length
  | [], _ => by rw [sum_zero (by simp)]; simp
  | x :: xs, H => by
    have h1 : (ps.map fun p => ((x :: xs).filter p).length) =
        ps.map fun p => (if p x then 1 else 0) + (xs.filter p).length := by
      apply List.map_congr_left
      intro p _
      rw [List.filter_cons]
      split <;> simp_all; omega
    rw [h1, sum_map_add]
    have := H x (by simp)
    have := sum_filter_le ps xs (fun y hy => H y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons]
    omega

theorem sum_ind_le_one {γ : Type} [BEq γ] [LawfulBEq γ] (y : γ) : ∀ {T : List γ}, T.Nodup →
    (T.map fun t => if y == t then 1 else 0).sum ≤ 1
  | [], _ => by simp
  | t :: T, h => by
    obtain ⟨ht, hT⟩ := List.nodup_cons.1 h
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : y = t
    · subst hy
      rw [sum_zero (fun t' ht' => by
        have : y ≠ t' := fun he => ht (he ▸ ht')
        simp [this])]
      simp
    · have := sum_ind_le_one y hT
      simp [hy]; omega

theorem sum_contains_le_count (a : EntityUID) : ∀ cs : List (List EntityUID),
    (cs.map fun c => if c.contains a then 1 else 0).sum ≤ cs.flatten.count a
  | [] => by simp
  | c :: cs => by
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.count_append]
    have := sum_contains_le_count a cs
    split
    · rename_i h
      have := List.count_pos_iff.2 (by simpa using h : a ∈ c)
      omega
    · omega

/-! ### Classes and groups of environments -/

/-- The environments of a piece of code, and at least one. -/
def width (envs : List TypeEnv) : Nat := max 1 envs.length

theorem one_le_width (envs : List TypeEnv) : 1 ≤ width envs := Nat.le_max_left _ _

theorem le_width (envs : List TypeEnv) : envs.length ≤ width envs := Nat.le_max_right _ _

/-- Disjoint classes of actions, each with an environment, serve at most all
    the environments. -/
theorem width_classes {envs : List TypeEnv} {cs : List (List EntityUID)}
    (hnd : cs.flatten.Nodup) (hne : ∀ c ∈ cs, ∃ u ∈ c, ∃ env ∈ envs, env.reqty.action = u) :
    (cs.map fun c => width (IR.envsOf envs c)).sum ≤ envs.length := by
  have h1 : (cs.map fun c => width (IR.envsOf envs c)) =
      cs.map fun c => (IR.envsOf envs c).length := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨u, hu, env, he, rfl⟩ := hne c hc
    have : env ∈ IR.envsOf envs c := by simp [IR.envsOf, he, hu]
    have := List.length_pos_of_mem this
    simp only [width]; omega
  rw [h1]
  have := sum_filter_le (cs.map fun c env => c.contains env.reqty.action) envs (fun env _ => by
    simp only [List.map_map, Function.comp_def]
    have := sum_contains_le_count env.reqty.action cs
    have := hnd.count (a := env.reqty.action)
    split at this <;> omega)
  simpa [IR.envsOf, List.map_map, Function.comp_def] using this

theorem groupsOf_mem {v : Var} {envs : List TypeEnv} {g : EntityType × List TypeEnv}
    (h : g ∈ groupsOf v envs) : g.2 ≠ [] := by
  have h' := (largestLast_perm _ _).mem_iff.1 h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h'
  rw [List.mem_eraseDups] at ht
  obtain ⟨env, he, rfl⟩ := List.mem_map.1 ht
  intro h
  have := List.filter_eq_nil_iff.1 h env he
  simp at this

/-- The groups of a split are disjoint. -/
theorem groupsOf_sum (v : Var) (envs : List TypeEnv) :
    ((groupsOf v envs).map fun g => g.2.length).sum ≤ envs.length := by
  unfold groupsOf
  rw [perm_sum_eq _ (largestLast_perm _ _), List.map_map]
  have := sum_filter_le (((envs.map (varType v)).eraseDups).map fun t env => varType v env == t)
    envs (fun env _ => by
      simp only [List.map_map, Function.comp_def]
      exact sum_ind_le_one _ (nodup_eraseDups _))
  simpa [List.map_map, Function.comp_def] using this

theorem addToClass_ne {α κ : Type} [BEq κ] {k : κ} {x : α} : ∀ (gs : List (κ × List α)),
    (∀ g ∈ gs, g.2 ≠ []) → ∀ g ∈ addToClass k x gs, g.2 ≠ []
  | [], _, g, hg => by simp [addToClass] at hg; subst hg; simp
  | (k', xs) :: gs, H, g, hg => by
    unfold addToClass at hg
    split at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · simp
      · exact H g (List.mem_cons_of_mem _ hg)
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact H _ (by simp)
      · exact addToClass_ne gs (fun g' hg' => H g' (List.mem_cons_of_mem _ hg')) g hg

theorem foldl_ne {α κ : Type} [BEq κ] (key : α → κ) : ∀ (xs : List α) (gs : List (κ × List α)),
    (∀ g ∈ gs, g.2 ≠ []) → ∀ g ∈ xs.foldl (fun gs x => addToClass (key x) x gs) gs, g.2 ≠ []
  | [], _, H => H
  | _ :: xs, gs, H => foldl_ne key xs _ (addToClass_ne gs H)

theorem groupByKey_ne {α κ : Type} [BEq κ] (key : α → κ) {xs : List α} {g : κ × List α}
    (h : g ∈ groupByKey key xs) : g.2 ≠ [] :=
  foldl_ne key xs [] (by simp) g h

theorem addToClass_perm {α κ : Type} [BEq κ] (k : κ) (x : α) : ∀ (gs : List (κ × List α)),
    ((addToClass k x gs).map (·.2)).flatten.Perm ((gs.map (·.2)).flatten ++ [x])
  | [] => by simp [addToClass]
  | (k', xs) :: gs => by
    unfold addToClass
    split
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left xs List.perm_append_comm
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left xs (addToClass_perm k x gs)

theorem foldl_perm {α κ : Type} [BEq κ] (key : α → κ) : ∀ (xs : List α) (gs : List (κ × List α)),
    ((xs.foldl (fun gs x => addToClass (key x) x gs) gs).map (·.2)).flatten.Perm
      ((gs.map (·.2)).flatten ++ xs)
  | [], gs => by simp
  | x :: xs, gs => by
    simp only [List.foldl_cons]
    refine (foldl_perm key xs _).trans ?_
    have := (addToClass_perm (key x) x gs).append_right xs
    simpa [List.append_assoc] using this

/-- The classes hold the elements, each once. -/
theorem groupByKey_perm {α κ : Type} [BEq κ] (key : α → κ) (xs : List α) :
    ((groupByKey key xs).map (·.2)).flatten.Perm xs := by
  unfold groupByKey
  simpa using foldl_perm key xs []

/-! ### The combinators -/

theorem bound_seqs : ∀ cs : List Code, bound (seqs cs) = (cs.map bound).sum
  | [] => rfl
  | c :: cs => by simp [seqs, bound, bound_seqs cs]

theorem bound_dispatchIn : ∀ bs : List (List EntityUID × Code), bs ≠ [] →
    bound (dispatchIn bs) ≤ (bs.map fun b => bound b.2 + 2).sum
  | [], h => absurd rfl h
  | [(_, c)], _ => by simp [dispatchIn]
  | (us, c) :: b :: rest, _ => by
    have := bound_dispatchIn (b :: rest) (by simp)
    simp only [dispatchIn, bound, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem bound_typeChain (v : Var) : ∀ cs : List (EntityType × Code), cs ≠ [] →
    bound (typeChain v cs) ≤ (cs.map fun c => bound c.2 + 4).sum
  | [], h => absurd rfl h
  | [(_, c)], _ => by simp [typeChain]
  | (t, c) :: b :: rest, _ => by
    have := bound_typeChain v (b :: rest) (by simp)
    simp only [typeChain, bound, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem bound_uidChain (v : Var) : ∀ gs : List (EntityUID × Code),
    bound (uidChain v gs) = (gs.map fun g => bound g.2 + 2).sum
  | [] => rfl
  | (u, c) :: gs => by
    simp only [uidChain, bound, List.map_cons, List.sum_cons, bound_uidChain v gs]
    omega

/-! ### Groups by pinned UID -/

theorem sum_one_eq_length {α : Type} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

theorem sum_two_eq {α : Type} (l : List α) : (l.map fun _ => 2).sum = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

theorem sum_four_eq {α : Type} (l : List α) : (l.map fun _ => 4).sum = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

/-- The groups of distinct keys hold each element at most once: the sums over
    the groups are at most the sum over all the elements. -/
theorem sum_groups_le {α : Type} (key : α → Option EntityUID) (f : α → Nat) :
    ∀ (ks : List EntityUID), ks.Nodup → ∀ (L : List α),
      (ks.map fun k => ((L.filter fun x => key x == some k).map f).sum).sum ≤ (L.map f).sum
  | [], _, L => by simp
  | k :: ks, h, L => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.1 h
    have hsplit := sum_filter_add (fun x => key x == some k) f L
    have ih := sum_groups_le key f ks hks (L.filter fun x => !(key x == some k))
    have hrw : (ks.map fun k' => (((L.filter fun x => !(key x == some k)).filter
        fun x => key x == some k').map f).sum) =
        ks.map fun k' => ((L.filter fun x => key x == some k').map f).sum := by
      apply List.map_congr_left
      intro k' hk'
      have hne : k' ≠ k := fun he => hk (he ▸ hk')
      congr 2
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : key x == some k'
      · have : key x = some k' := by simpa using hx
        have : (key x == some k) = false := by simp [this, hne]
        simp [hx, this]
      · simp [hx]
    rw [hrw] at ih
    simp only [List.map_cons, List.sum_cons]
    omega

theorem length_le_sum_filter {α : Type} (key : α → Option EntityUID) (L : List α) :
    ∀ (ks : List EntityUID), (∀ k ∈ ks, ∃ x ∈ L, key x = some k) →
      ks.length ≤ (ks.map fun k => (L.filter fun x => key x == some k).length).sum
  | [], _ => by simp
  | k :: ks, h => by
    have := length_le_sum_filter key L ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    obtain ⟨x, hx, hkx⟩ := h k (by simp)
    have hpos : 0 < (L.filter fun x => key x == some k).length :=
      List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, by simp [hkx]⟩))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The code of the groups of `pinnedGroups`, each the blocks of its elements
    (bounded by `b`): the bound of the elements that have a key, plus two for
    each. -/
theorem pinnedChain_bound {α : Type} (v : Var) (key : α → Option EntityUID) (blk : α → Code)
    (b : α → Nat) (L : List α) (hb : ∀ x ∈ L, bound (blk x) ≤ b x) :
    bound (uidChain v ((pinnedGroups key L).map fun g => (g.1, seqs (g.2.map blk)))) ≤
      ((L.filter fun x => (key x).isSome).map b).sum +
        2 * (L.filter fun x => (key x).isSome).length := by
  rw [bound_uidChain]
  simp only [pinnedGroups, List.map_map, Function.comp_def, bound_seqs]
  have hmemk : ∀ k ∈ (L.filterMap key).eraseDups, ∃ x ∈ L, key x = some k := by
    intro k hk
    rw [List.mem_eraseDups, List.mem_filterMap] at hk
    exact hk
  have hnd : (L.filterMap key).eraseDups.Nodup := nodup_eraseDups _
  have hlen := length_le_sum_filter key L _ hmemk
  generalize (L.filterMap key).eraseDups = ks at hmemk hnd hlen ⊢
  generalize hLp : L.filter (fun x => (key x).isSome) = Lp
  have hfil : ∀ k, Lp.filter (fun x => key x == some k) = L.filter (fun x => key x == some k) := by
    intro k
    rw [← hLp, List.filter_filter]
    apply List.filter_congr
    intro x _
    cases hx : key x <;> simp
  have h1 := sum_groups_le key b ks hnd Lp
  have h2 := sum_groups_le key (fun _ => 1) ks hnd Lp
  simp only [hfil, sum_one_eq_length] at h1 h2
  have h5 : (ks.map fun k => (((L.filter fun x => key x == some k).map fun x => bound (blk x)).sum +
      2)).sum ≤ (ks.map fun k => (((L.filter fun x => key x == some k).map b).sum + 2)).sum :=
    sum_le_sum fun k _ => by
      have := sum_le_sum (l := L.filter fun x => key x == some k) (g := fun x => bound (blk x))
        (h := b) (fun x hx => hb x (List.mem_filter.1 hx).1)
      omega
  rw [sum_map_add _ (fun _ => 2), sum_two_eq] at h5
  rw [sum_map_add _ (fun _ => 2), sum_two_eq] at h5 ⊢
  omega

/-- A split of `n` groups of `envs`, each group's code bounded by its
    environments times `K`, costs at most the environments times `K + 4`. -/
theorem split_bound {gs : List (EntityType × List TypeEnv)} {envs : List TypeEnv} {K : Nat}
    (hsum : (gs.map fun g => g.2.length).sum ≤ envs.length) (hne : ∀ g ∈ gs, g.2 ≠ [])
    {cs : List (EntityType × Code)} {R : EntityType × List TypeEnv → EntityType × Code → Prop}
    (hR : ∀ g c, g ∈ gs → R g c → bound c.2 ≤ width g.2 * K) (hcs : List.Forall₂ R gs cs)
    (hcne : cs ≠ []) (v : Var) :
    bound (typeChain v cs) ≤ width envs * (K + 4) := by
  refine Nat.le_trans (bound_typeChain v cs hcne) ?_
  have := forall₂_sum_le (f := fun g => g.2.length * (K + 4)) (g := fun c => bound c.2 + 4) hcs
    (fun g hg c h => by
      have h1 := hR g c hg h
      have h2 : width g.2 = g.2.length := by
        have := List.length_pos_iff.2 (hne g hg); simp only [width]; omega
      rw [h2] at h1
      have : 1 ≤ g.2.length := List.length_pos_iff.2 (hne g hg)
      rw [Nat.mul_add]
      have : 4 ≤ g.2.length * 4 := by omega
      omega)
  rw [sum_map_mul] at this
  have := Nat.mul_le_mul_right (K + 4) (Nat.le_trans hsum (le_width envs))
  omega

/-- The items of `L` that have a key and those that have none: the sums add up. -/
theorem sum_split_key {α : Type} (key : α → Option EntityUID) (f : α → Nat) (L : List α) :
    ((L.filter fun x => (key x).isNone).map f).sum + ((L.filter fun x => (key x).isSome).map f).sum =
      (L.map f).sum := by
  have := sum_filter_add (fun x => (key x).isSome) f L
  have hc : (L.filter fun x => !(key x).isSome) = L.filter fun x => (key x).isNone := by
    apply List.filter_congr
    intro x _
    cases key x <;> rfl
  rw [hc] at this
  omega

/-- The blocks of `indexTree` take at most the bound of those of `L`, and two for
    each item and each variable of `vs`. -/
theorem indexTree_bound {α : Type} (pol : α → Policy) (blkIn : List EntityUID → α → Code)
    (blk : α → Code) (b : α → Nat) (envs : List TypeEnv) :
    ∀ (vs : List Var) (L : List α), (∀ it ∈ L, bound (blk it) ≤ b it) →
      bound (lowerTree blkIn blk (indexTree pol envs vs L)) ≤ (L.map b).sum + 2 * vs.length * L.length
  | [], L, h => by
    rw [indexTree, lowerTree_leaf, bound_seqs, List.map_map]
    have := sum_le_sum (l := L) (g := bound ∘ blk) (h := b) h
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact this
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · have ih := indexTree_bound pol blkIn blk b envs vs (L.filter fun it => (pinOf v (pol it)).isNone)
        (fun it hit => h it (List.mem_filter.1 hit).1)
      have hc := pinnedChain_bound v (fun it : α => pinOf v (pol it)) blk b L h
      have hs := sum_split_key (fun it : α => pinOf v (pol it)) b L
      have hl := sum_split_key (fun it : α => pinOf v (pol it)) (fun _ => 1) L
      simp only [sum_one_eq_length] at hl
      have hconv : ((pinnedGroups (fun it : α => pinOf v (pol it)) L).map
          fun g => (g.1, Tree.leaf envs g.2)).map (fun g => (g.1, lowerTree blkIn blk g.2)) =
          (pinnedGroups (fun it : α => pinOf v (pol it)) L).map
            fun p => (p.1, seqs (p.2.map blk)) := by
        simp [List.map_map, Function.comp_def, lowerTree_leaf]
      rw [lowerTree_uid, hconv]
      simp only [bound, List.length_cons]
      have : 2 * vs.length * (L.filter fun it => (pinOf v (pol it)).isNone).length ≤
          2 * vs.length * L.length :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * (vs.length + 1) * L.length = 2 * vs.length * L.length + 2 * L.length := by
        rw [Nat.mul_add, Nat.add_mul]
      omega
    · have := indexTree_bound pol blkIn blk b envs vs L h
      have : 2 * vs.length * L.length ≤ 2 * (v :: vs).length * L.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simp))
      omega

/-- The index on the principal and the resource adds at most four to the block of
    each item, which `B` allows for. -/
theorem indexTree_bound_B {α : Type} (pol : α → Policy) (blkIn : List EntityUID → α → Code)
    (blk : α → Code) (B : α → Nat) (envs : List TypeEnv) (L : List α)
    (hB : ∀ it ∈ L, bound (blk it) + 4 ≤ B it) :
    bound (lowerTree blkIn blk (indexTree pol envs pinVars L)) ≤ (L.map B).sum := by
  have h0 := indexTree_bound pol blkIn blk (fun it => bound (blk it)) envs pinVars L
    (fun _ _ => Nat.le_refl _)
  have hpl : pinVars.length = 2 := rfl
  rw [hpl] at h0
  have h2 := sum_le_sum (l := L) (g := fun it => bound (blk it) + 4) (h := B) hB
  rw [sum_map_add _ (fun _ => 4), sum_four_eq] at h2
  omega

/-- A split of the environments on types, whose leaves have each at most `K`: at most
    `width envs` leaves, and four for each test. `R` holds of the items of each leaf,
    and of what a group makes of the items of its branch. -/
theorem splitTree_bound {α : Type}
    {base : List TypeEnv → List α → Tree α} {refine : List Bool → List TypeEnv → α → Option α}
    {pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool}
    {blkIn : List EntityUID → α → Code} {blk : α → Code} (R : List TypeEnv → List α → Prop) (K : Nat)
    (hbase : ∀ envs L, R envs L → bound (lowerTree blkIn blk (base envs L)) ≤ K)
    (hrefine : ∀ v envs L (g : EntityType × List TypeEnv), g ∈ groupsOf v envs → R envs L →
      R g.2 ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id)) :
    ∀ (vs : List Var) (envs : List TypeEnv) (L : List α), R envs L →
      bound (lowerTree blkIn blk (splitTree base refine pays vs envs L)) ≤
        width envs * (K + 4 * vs.length)
  | [], envs, L, hR => by
    simp only [splitTree]
    have h0 := hbase envs L hR
    have h3 := Nat.mul_le_mul_right K (one_le_width envs)
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.one_mul] at h3 ⊢
    omega
  | v :: vs, envs, L, hR => by
    have hmono : width envs * (K + 4 * vs.length) ≤ width envs * (K + 4 * (v :: vs).length) :=
      Nat.mul_le_mul_left _ (by simp; omega)
    simp only [splitTree]
    split
    · exact Nat.le_trans (splitTree_bound R K hbase hrefine vs envs L hR) hmono
    · split
      · rename_i hlen _
        have hrw : K + 4 * (v :: vs).length = (K + 4 * vs.length) + 4 := by simp; omega
        rw [hrw, lowerTree_typeIs]
        simp only [List.map_map, Function.comp_def]
        refine split_bound (groupsOf_sum v envs) (fun g hg => groupsOf_mem hg)
          (R := fun g c => c = (g.1, lowerTree blkIn blk (splitTree base refine pays vs g.2
            ((L.map (refine (envs.map (varType v · == g.1)) g.2)).filterMap id))))
          (fun g c hg hc => by
            subst hc
            exact splitTree_bound R K hbase hrefine vs g.2 _ (hrefine v envs L g hg hR))
          ?_ ?_ v
        · clear hrw hmono
          induction (groupsOf v envs) with
          | nil => exact .nil
          | cons g gs ih => exact .cons rfl ih
        · intro h
          simp only [List.map_eq_nil_iff] at h
          simp [h] at hlen
      · exact Nat.le_trans (splitTree_bound R K hbase hrefine vs envs L hR) hmono

/-! ### The full program -/

/-- The bound on the block of a policy. -/
def itemB (it : Item) : Nat := 5 * exprNodes it.2.1.toExpr + 9

/-- The typing of an item is the typing of its policy: as large. -/
def TypedOK (it : Item) : Prop := mnodes it.2.2 ≤ exprNodes it.2.1.toExpr

theorem block_le (decided : Bool) (it : Item) (m : MTypedExpr) :
    bound (block decided it m) ≤ 5 * mnodes m + 5 := by
  unfold block
  split
  · exact peel_bound (tail := handledRes it.1) (C := 5)
      (fun m' => by simp [handledRes, bound]) _
  · simp [bound]

theorem fullBlock_le (it : Item) : bound (fullBlock it) ≤ 5 * mnodes it.2.2 + 5 :=
  block_le false it it.2.2

theorem fullBlock_bound {it : Item} (h : TypedOK it) : bound (fullBlock it) + 4 ≤ itemB it := by
  have := fullBlock_le it
  simp only [TypedOK, itemB] at h ⊢
  omega

theorem fullBlock_le_itemB {it : Item} (h : TypedOK it) : bound (fullBlock it) ≤ itemB it := by
  have := fullBlock_bound h
  omega

/-- The typing restricted to a class is as large as the typing. -/
theorem mnodes_classTyping (envs : List TypeEnv) (us : List EntityUID) (m : MTypedExpr) :
    mnodes (classTyping envs us m) = mnodes m := by
  simp only [mnodes, classTyping, Proof.Merged.untyped_restrict]

theorem classBlock_bound {envs : List TypeEnv} (us : List EntityUID) {it : Item}
    (hit : TypedOK it) : bound (classBlock envs us it) + 4 ≤ itemB it := by
  unfold classBlock
  split
  · have : bound (block true it (classTyping envs us it.2.2)) ≤
        5 * mnodes (classTyping envs us it.2.2) + 5 := block_le true it _
    rw [mnodes_classTyping] at this
    simp only [TypedOK, itemB] at hit ⊢
    omega
  · exact fullBlock_bound hit

/-- Each block of `L ⊆ items` is bounded by `B`: the split code of `L` has at
    most `width envs` copies of the blocks of `items`. -/
theorem splitFull_bound (blkIn : List EntityUID → Item → Code) (blk : Item → Code) (B : Item → Nat)
    (items : List Item) (hB : ∀ it ∈ items, bound (blk it) + 4 ≤ B it)
    (vs : List Var) (envs : List TypeEnv) (L : List Item) (hL : L.Sublist items) :
    bound (lowerTree blkIn blk (splitFull vs envs L)) ≤
      width envs * ((items.map B).sum + 4 * vs.length) :=
  splitTree_bound (blkIn := blkIn) (blk := blk) (fun _ L => L.Sublist items) ((items.map B).sum)
    (fun envs L hL => by
      have h0 := indexTree_bound (fun it : Item => it.2.1) blkIn blk (fun it => bound (blk it)) envs
        pinVars L (fun _ _ => Nat.le_refl _)
      have hpl : pinVars.length = 2 := rfl
      rw [hpl] at h0
      have h1 := sublist_sum_le B hL
      have h2 := sum_le_sum (l := L) (g := fun it => bound (blk it) + 4) (h := B)
        (fun it hit => hB it (hL.subset hit))
      rw [sum_map_add _ (fun _ => 4), sum_four_eq] at h2
      show bound (lowerTree blkIn blk (indexTree (fun it : Item => it.2.1) envs pinVars L)) ≤ _
      omega)
    (fun v envs L g hg hL => by
      rw [filterMap_liveRefine]
      exact (List.filter_sublist).trans hL)
    vs envs L hL

theorem envActions_nodup (envs : List TypeEnv) : (envActions envs).Nodup :=
  nodup_eraseDups _

theorem width_actionClasses (envs : List TypeEnv) (items : List Item) :
    ((actionClasses envs items).map fun us => width (IR.envsOf envs us)).sum ≤ envs.length := by
  unfold actionClasses
  rw [List.map_map, perm_sum_eq _ (largestLast_perm _ _)]
  have := width_classes (envs := envs)
    (cs := (groupByKey (fun a => (items.filter (mayHold envs a)).map (·.1)) (envActions envs)).map
      (·.2))
    ((groupByKey_perm _ _).nodup_iff.2 (envActions_nodup envs))
    (fun c hc => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (groupByKey_ne _ hg)
      have := groupByKey_sub _ hg hu
      simp only [envActions, List.mem_eraseDups, List.mem_map] at this
      obtain ⟨env, he, rfl⟩ := this
      exact ⟨_, hu, env, he, rfl⟩)
  simpa [List.map_map, Function.comp_def] using this

theorem dispatchTree_bound {envs : List TypeEnv}
    {items : List Item} (hitems : ∀ it ∈ items, TypedOK it) :
    bound (lowerTree (classBlock envs) fullBlock (dispatchTree envs items)) ≤
      (items.map itemB).sum + envs.length * ((items.map itemB).sum + 10) := by
  unfold dispatchTree
  cases hc : actionClasses envs items with
  | nil =>
    simp only
    rw [lowerTree_leaf, bound_seqs, List.map_map]
    have := sum_le_sum (l := items) (g := bound ∘ fullBlock) (h := itemB)
      (fun it hit => fullBlock_le_itemB (hitems it hit))
    omega
  | cons us cs =>
    simp only
    rw [lowerTree_action, List.map_map]
    have hne : (us :: cs).map
        ((fun g => (g.1, lowerTree (classBlock envs) (classBlock envs g.1) g.2)) ∘
          fun us => (us, classTree envs us items)) ≠ [] := by simp
    refine Nat.le_trans (bound_dispatchIn _ hne) ?_
    rw [List.map_map]
    have h1 := sum_le_sum (l := us :: cs)
      (g := (fun b => bound b.2 + 2) ∘
        ((fun g => (g.1, lowerTree (classBlock envs) (classBlock envs g.1) g.2)) ∘
          fun us => (us, classTree envs us items)))
      (h := fun us => width (IR.envsOf envs us) * ((items.map itemB).sum + 10)) (fun us' _ => by
        simp only [Function.comp_def, classTree]
        have := splitFull_bound (classBlock envs) (classBlock envs us') itemB items
          (fun it hit => classBlock_bound us' (hitems it hit))
          IR.splitVars (IR.envsOf envs us') (liveIn envs us' items) (List.filter_sublist)
        have hw := one_le_width (IR.envsOf envs us')
        simp only [IR.splitVars, List.length_cons, List.length_nil] at this ⊢
        have : width (IR.envsOf envs us') * ((items.map itemB).sum + 10) =
            width (IR.envsOf envs us') * ((items.map itemB).sum + 4 * (0 + 1 + 1)) +
              width (IR.envsOf envs us') * 2 := by
          rw [← Nat.mul_add]
        omega)
    rw [sum_map_mul] at h1
    have h2 := width_actionClasses envs items
    rw [hc] at h2
    have := Nat.mul_le_mul_right ((items.map itemB).sum + 10) h2
    omega

theorem index_sum (f : Policy × MTypedExpr → Nat) : ∀ (k : Nat) (ps : List (Policy × MTypedExpr)),
    ((index k ps).map fun it => f it.2).sum = (ps.map f).sum
  | _, [] => rfl
  | k, (p, m) :: ps => by simp [index, index_sum f (k + 1) ps]

theorem index_mem : ∀ {k : Nat} {ps : List (Policy × MTypedExpr)} {it : Item}, it ∈ index k ps → it.2 ∈ ps
  | _, [], _, h => by simp [index] at h
  | k, (p, m) :: ps, it, h => by
    simp only [index, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (index_mem h)

/-- The full program: at most `E + 1` copies of each policy's block. -/
theorem _root_.Cedarc.FullPath.codeOf_bound (envs : List TypeEnv) (mode : Mode) (ps : List (Policy × MTypedExpr))
    (hps : ∀ pm ∈ ps, mnodes pm.2 ≤ exprNodes pm.1.toExpr) :
    bound (codeOf envs mode ps) ≤
      (envs.length + 1) * ((ps.map fun pm => 5 * exprNodes pm.1.toExpr + 9).sum + 10) + 1 := by
  have hS : ((index 0 ps).map itemB).sum = (ps.map fun pm => 5 * exprNodes pm.1.toExpr + 9).sum :=
    index_sum (fun pm => 5 * exprNodes pm.1.toExpr + 9) 0 ps
  have hitems : ∀ it ∈ (index 0 ps).filter (!falseEverywhere ·), TypedOK it :=
    fun it hit => hps _ (index_mem (List.mem_filter.1 hit).1)
  have hsub := sublist_sum_le itemB
    (List.filter_sublist (p := fun it : Item => !falseEverywhere it) (l := index 0 ps))
  have hsub' := Nat.mul_le_mul_left (envs.length + 1) (Nat.add_le_add_right hsub 10)
  simp only [codeOf, arrange, schedule_id, bound]
  rw [← hS]
  refine Nat.le_trans ?_ (Nat.add_le_add_right hsub' 1)
  generalize (index 0 ps).filter (!falseEverywhere ·) = items at hitems ⊢
  clear hsub hsub' hS
  have hE := Nat.zero_le (envs.length * ((items.map itemB).sum + 10))
  have hexp : (envs.length + 1) * ((items.map itemB).sum + 10) =
      envs.length * ((items.map itemB).sum + 10) + ((items.map itemB).sum + 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  cases mode with
  | plain =>
    simp only [fullTree]
    rw [lowerTree_leaf, bound_seqs, List.map_map]
    have := sum_le_sum (l := items) (g := bound ∘ fullBlock) (h := itemB)
      (fun it hit => fullBlock_le_itemB (hitems it hit))
    omega
  | dispatch =>
    simp only [fullTree]
    rw [lowerTree_seq]
    simp only [bound]
    have h1 := dispatchTree_bound (envs := envs) (items := items.filter (!anyAction ·.2.1))
      (fun it hit => hitems it ((List.mem_filter.1 hit).1))
    have h2 := indexTree_bound_B (fun it : Item => it.2.1) (classBlock envs) fullBlock itemB envs
      (items.filter (anyAction ·.2.1))
      (fun it hit => fullBlock_bound (hitems it ((List.mem_filter.1 hit).1)))
    have h3 := sum_filter_add (fun it : Item => anyAction it.2.1) itemB items
    have h4 := sublist_sum_le itemB (List.filter_sublist (p := fun it : Item => !anyAction it.2.1)
      (l := items))
    have h5 := Nat.mul_le_mul_left envs.length (Nat.add_le_add_right h4 10)
    omega

/-! ### The decision program -/

/-- The bound on the items of the policies `ps` in a branch: the block of a policy of `n`
    nodes is at most `5 * n + 8`, and the index on the principal and the resource adds
    four. -/
def dsize (ps : Policies) : Nat := (ps.map fun p => 5 * exprNodes p.toExpr + 12).sum

/-- The policies the compiler uses have the nodes of the ones it is given
    (`Thm/Authorization/Normalize.lean`). -/
theorem dsize_normed {ps qs : Policies} (h : List.Forall₂ Proof.Normed ps qs) :
    dsize qs = dsize ps := by
  simp only [dsize]
  have e : ∀ l : Policies, (l.map fun p => 5 * exprNodes p.toExpr + 12) =
      (l.map fun p => exprNodes p.toExpr).map (fun n => 5 * n + 12) := by
    intro l; simp only [List.map_map, Function.comp_def]
  rw [e qs, e ps, Proof.exprNodes_normed h]

theorem mnodes_merge (x : Expr) (ts : List ATree) : mnodes (merge x ts) = exprNodes x := by
  simp [mnodes, untyped_merge]

theorem mergedIn_nodes {p : Policy} {envs : List TypeEnv} {m : MTypedExpr}
    (h : mergedIn p envs = .ok m) : mnodes m = exprNodes p.toExpr := by
  rw [Cedarc.Proof.mergedIn_eq] at h
  obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  exact mnodes_merge _ _

theorem stop_bound (allow : Bool) : bound (DecisionPath.stop allow) ≤ 3 := by
  cases allow <;> simp [DecisionPath.stop, bound]

theorem block_bound (it : Item) : bound (DecisionPath.block it) ≤ 5 * mnodes it.2.2 + 8 := by
  have := stop_bound (DecisionPath.allowOf it)
  unfold DecisionPath.block
  split
  · omega
  · split
    · simp only [bound]; omega
    · exact peel_bound (tail := DecisionPath.handledStop (DecisionPath.allowOf it)) (C := 8)
        (fun m' => by simp only [DecisionPath.handledStop, bound]; omega) _

theorem cut_sublist {α : Type} (stp : α → Bool) : ∀ L : List α, (DecisionPath.cut stp L).Sublist L
  | [] => .slnil
  | it :: L => by
    unfold DecisionPath.cut
    split
    · exact (List.nil_sublist L).cons_cons it
    · exact (cut_sublist stp L).cons_cons it

/-- The leaf of the decision program: the blocks of the forbids and of the permits that
    run, each indexed on the principal and the resource (four more for each), and
    the `halt`. -/
theorem branchTree_bound {α : Type} (pol : α → Policy) (allow stops : α → Bool)
    (blkIn : List EntityUID → α → Code) (blk : α → Code) (B : α → Nat) (envs : List TypeEnv)
    (L : List α) (hB : ∀ it ∈ L, bound (blk it) ≤ B it) :
    bound (lowerTree blkIn blk (DecisionPath.branchTree pol allow stops envs L)) ≤
      (L.map fun it => B it + 4).sum + 1 := by
  simp only [DecisionPath.branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt, bound, DecisionPath.runForbids,
    DecisionPath.runPermits]
  have hpl : pinVars.length = 2 := rfl
  have h1 := indexTree_bound pol blkIn blk B envs pinVars (DecisionPath.cut stops (L.filter (!allow ·)))
    (fun it hit => hB it (List.mem_filter.1 ((cut_sublist _ _).subset hit)).1)
  have h2 := indexTree_bound pol blkIn blk B envs pinVars (DecisionPath.cut stops (L.filter allow))
    (fun it hit => hB it (List.mem_filter.1 ((cut_sublist _ _).subset hit)).1)
  rw [hpl] at h1 h2
  have h3 := sublist_sum_le B (cut_sublist stops (L.filter (!allow ·)))
  have h4 := sublist_sum_le B (cut_sublist stops (L.filter allow))
  have h5 := (cut_sublist stops (L.filter (!allow ·))).length_le
  have h6 := (cut_sublist stops (L.filter allow)).length_le
  have h7 := sum_filter_add allow B L
  have h8 := sum_filter_add allow (fun _ => 1) L
  simp only [sum_one_eq_length] at h8
  have h9 : (L.map fun it => B it + 4).sum = (L.map B).sum + 4 * L.length := by
    rw [← sum_four_eq L, ← sum_map_add]
  omega

/-- The leaf without its `halt`: the blocks of the forbids and of the permits that run, each
    indexed on the principal and the resource (four more for each). -/
theorem branchFall_bound {α : Type} (pol : α → Policy) (allow stops : α → Bool)
    (blkIn : List EntityUID → α → Code) (blk : α → Code) (B : α → Nat) (envs : List TypeEnv)
    (L : List α) (hB : ∀ it ∈ L, bound (blk it) ≤ B it) :
    bound (lowerTree blkIn blk (DecisionPath.branchFall pol allow stops envs L)) ≤
      (L.map fun it => B it + 4).sum := by
  simp only [DecisionPath.branchFall, phaseTree_eq, lowerTree_seq, bound, DecisionPath.runForbids, DecisionPath.runPermits]
  have hpl : pinVars.length = 2 := rfl
  have h1 := indexTree_bound pol blkIn blk B envs pinVars (DecisionPath.cut stops (L.filter (!allow ·)))
    (fun it hit => hB it (List.mem_filter.1 ((cut_sublist _ _).subset hit)).1)
  have h2 := indexTree_bound pol blkIn blk B envs pinVars (DecisionPath.cut stops (L.filter allow))
    (fun it hit => hB it (List.mem_filter.1 ((cut_sublist _ _).subset hit)).1)
  rw [hpl] at h1 h2
  have h3 := sublist_sum_le B (cut_sublist stops (L.filter (!allow ·)))
  have h4 := sublist_sum_le B (cut_sublist stops (L.filter allow))
  have h5 := (cut_sublist stops (L.filter (!allow ·))).length_le
  have h6 := (cut_sublist stops (L.filter allow)).length_le
  have h7 := sum_filter_add allow B L
  have h8 := sum_filter_add allow (fun _ => 1) L
  simp only [sum_one_eq_length] at h8
  have h9 : (L.map fun it => B it + 4).sum = (L.map B).sum + 4 * L.length := by
    rw [← sum_four_eq L, ← sum_map_add]
  omega

/-- Restricting items keeps the size of the ones it keeps, and drops some. -/
theorem restrict_size (keep : List Bool) : ∀ L : List Item,
    ((((L.map (DecisionPath.restrictItem keep)).filterMap id).map fun it => 5 * mnodes it.2.2 + 12).sum) ≤
      (L.map fun it => 5 * mnodes it.2.2 + 12).sum
  | [] => by simp
  | it :: L => by
    have ih := restrict_size keep L
    simp only [List.map_cons, List.sum_cons]
    cases hr : DecisionPath.restrictItem keep it with
    | none =>
      simp only [List.map_cons, List.filterMap_cons, hr, id_eq]
      omega
    | some it' =>
      simp only [List.map_cons, List.filterMap_cons, hr, id_eq, List.sum_cons]
      have : it'.2.2 = Merged.restrict keep it.2.2 := by
        unfold DecisionPath.restrictItem at hr
        split at hr
        · cases hr
        · cases hr; rfl
      have hm : mnodes it'.2.2 = mnodes it.2.2 := by
        rw [this]; simp only [mnodes, Proof.Merged.untyped_restrict]
      omega

/-- The branch of the environments `envs`, from items of at most the size of the policies:
    at most `width envs` leaves. -/
theorem splitBranch_bound (ps : Policies) (vs : List Var) (envs : List TypeEnv) (L : List Item)
    (hL : (L.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps) :
    bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block (DecisionPath.splitBranch vs envs L)) ≤
      width envs * (dsize ps + 1 + 4 * vs.length) :=
  splitTree_bound (blkIn := fun _ => DecisionPath.block) (blk := DecisionPath.block)
    (fun _ L => (L.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps) (dsize ps + 1)
    (fun envs L hL => by
      have := branchTree_bound (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
        (fun _ => DecisionPath.block) DecisionPath.block (fun it => 5 * mnodes it.2.2 + 8) envs
        (DecisionPath.sortByCost L) (fun it _ => block_bound it)
      show bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
        (DecisionPath.branchTree (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops envs
          (DecisionPath.sortByCost L))) ≤ _
      have hp := ((DecisionPath.sortByCost_perm L).map fun it : Item => 5 * mnodes it.2.2 + 12).sum_nat
      have h3 : ((DecisionPath.sortByCost L).map fun it => (5 * mnodes it.2.2 + 8) + 4).sum =
          ((DecisionPath.sortByCost L).map fun it => 5 * mnodes it.2.2 + 12).sum := rfl
      omega)
    (fun v envs L g hg hL => by
      have := restrict_size (envs.map fun env => varType v env == g.1) L
      exact Nat.le_trans this hL)
    vs envs L hL

/-- Restricting items, and then leaving out those at the positions `S`, does not add to the
    size of the items that are not at `S`. -/
theorem restrict_filter_size (S : List Nat) (keep : List Bool) : ∀ L : List Item,
    ((((L.map (DecisionPath.restrictItem keep)).filterMap id).filter fun it => !S.contains it.1).map
        fun it => 5 * mnodes it.2.2 + 12).sum ≤
      ((L.filter fun it => !S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum
  | [] => by simp
  | it :: L => by
    have ih := restrict_filter_size S keep L
    cases hr : DecisionPath.restrictItem keep it with
    | none =>
      simp only [List.map_cons, List.filterMap_cons, hr, id_eq, List.filter_cons]
      cases hp : (!S.contains it.1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        omega
    | some it' =>
      obtain ⟨hp1, hp2⟩ := DecisionPath.restrictItem_pos hr
      have : it'.2.2 = Merged.restrict keep it.2.2 := by
        unfold DecisionPath.restrictItem at hr
        split at hr
        · cases hr
        · cases hr; rfl
      have hm : mnodes it'.2.2 = mnodes it.2.2 := by
        rw [this]; simp only [mnodes, Proof.Merged.untyped_restrict]
      simp only [List.map_cons, List.filterMap_cons, hr, id_eq, List.filter_cons, hp1]
      cases hp : (!S.contains it.1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, hm]
        omega

/-- The class split by type, without the items at `S`: at most `width envs` leaves, each with
    the items of the branch that are not at `S`. -/
theorem splitFall_bound (S : List Nat) (vs : List Var) (envs : List TypeEnv) (L : List Item)
    (KK : Nat) (hL : ((L.filter fun it => !S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum ≤ KK) :
    bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block (DecisionPath.splitFall S vs envs L)) ≤
      width envs * (KK + 4 * vs.length) :=
  splitTree_bound (blkIn := fun _ => DecisionPath.block) (blk := DecisionPath.block)
    (fun _ L => ((L.filter fun it => !S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum ≤ KK)
    KK
    (fun envs L hL => by
      have := branchFall_bound (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
        (fun _ => DecisionPath.block) DecisionPath.block (fun it => 5 * mnodes it.2.2 + 8) envs
        (DecisionPath.sortByCost (L.filter fun it => !S.contains it.1)) (fun it _ => block_bound it)
      show bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
        (DecisionPath.branchFall (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops envs
          (DecisionPath.sortByCost (L.filter fun it => !S.contains it.1)))) ≤ _
      have hp := ((DecisionPath.sortByCost_perm (L.filter fun it => !S.contains it.1)).map
        fun it : Item => 5 * mnodes it.2.2 + 12).sum_nat
      have h3 : ((DecisionPath.sortByCost (L.filter fun it => !S.contains it.1)).map
          fun it => (5 * mnodes it.2.2 + 8) + 4).sum =
          ((DecisionPath.sortByCost (L.filter fun it => !S.contains it.1)).map
          fun it => 5 * mnodes it.2.2 + 12).sum := rfl
      omega)
    (fun v envs L g hg hL => Nat.le_trans (restrict_filter_size S _ L) hL)
    vs envs L hL

theorem zip_nodes {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ((ps.zip ms).map fun pm => 5 * mnodes pm.2 + 12).sum = dsize ps := by
  induction h with
  | nil => simp [dsize]
  | cons hpm _ ih =>
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, dsize] at ih ⊢
    rw [mergedIn_nodes hpm, ih]

theorem zip_dsize {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ((index 0 (ps.zip ms)).map fun it => 5 * mnodes it.2.2 + 12).sum = dsize ps :=
  (index_sum (fun pm => 5 * mnodes pm.2 + 12) 0 (ps.zip ms)).trans (zip_nodes h)

theorem le_sum_of_mem' : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum_of_mem' h
      omega

/-- The dispatch on the classes of actions, whose branches `mk g` have at most `K` per
    environment of their class: with `W` the environments the classes serve, at most
    `W * (K + 2) + 1`, and `W` is at most all of them, and at least one if there is a class. -/
theorem action_bound {envs : List TypeEnv} {all : List Item} (K : Nat)
    (mk : List (EntityUID × List Item) → Tree Item)
    (hbr : ∀ g ∈ DecisionPath.classList envs all,
      bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block (mk g)) ≤
        width (IR.envsOf envs (g.map Prod.fst)) * K) :
    ∃ W, W ≤ envs.length ∧ (DecisionPath.classList envs all ≠ [] → 1 ≤ W) ∧
      bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
        (.action ((DecisionPath.classList envs all).map fun g => (g.map Prod.fst, mk g)))) ≤
        W * (K + 2) + 1 := by
  rw [lowerTree_action]
  unfold DecisionPath.classList at hbr ⊢
  generalize hper : DecisionPath.perAction envs all = per at hbr ⊢
  have hfst : per.map Prod.fst = IR.envActions envs := by
    rw [← hper]; simp [DecisionPath.perAction, List.map_map, Function.comp_def]
  generalize hG : groupByKey (fun p : EntityUID × List Item => DecisionPath.classKey p.2) per = G at hbr ⊢
  by_cases hnil : largestLast (·.2.length) G = []
  · rw [hnil]
    exact ⟨0, Nat.zero_le _, fun h => absurd rfl h, by simp [dispatchIn, bound]⟩
  have hne : (largestLast (·.2.length) G).map (·.2) ≠ [] := by simpa using hnil
  refine ⟨((largestLast (·.2.length) G).map fun cl =>
      width (IR.envsOf envs (cl.2.map Prod.fst))).sum, ?_, ?_, ?_⟩
  · rw [perm_sum_eq _ (largestLast_perm _ _)]
    have hnd : (G.map fun g => g.2.map Prod.fst).flatten.Nodup := by
      have : (G.map fun g => g.2.map Prod.fst) = (G.map (·.2)).map (List.map Prod.fst) := by
        simp [List.map_map, Function.comp_def]
      have hperm : ((G.map (·.2)).flatten).Perm per := by rw [← hG]; exact groupByKey_perm _ per
      rw [this, ← List.map_flatten]
      refine ((hperm.map Prod.fst).nodup_iff.2 ?_)
      rw [hfst]; exact nodup_eraseDups _
    have := width_classes (envs := envs) (cs := G.map fun g => g.2.map Prod.fst) hnd
      (fun c hc => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
        obtain ⟨ao, hao⟩ := List.exists_mem_of_ne_nil _ (groupByKey_ne _ (hG ▸ hg))
        have hper : ao ∈ per := groupByKey_sub _ (hG ▸ hg) hao
        have : ao.1 ∈ IR.envActions envs := hfst ▸ List.mem_map_of_mem hper
        simp only [IR.envActions, List.mem_eraseDups, List.mem_map] at this
        obtain ⟨env, he, hea⟩ := this
        exact ⟨ao.1, List.mem_map_of_mem hao, env, he, hea⟩)
    simpa [List.map_map, Function.comp_def] using this
  · intro _
    obtain ⟨cl, hcl⟩ := List.exists_mem_of_ne_nil _ hnil
    have h1 := one_le_width (IR.envsOf envs (cl.2.map Prod.fst))
    have h2 : width (IR.envsOf envs (cl.2.map Prod.fst)) ≤
        ((largestLast (·.2.length) G).map fun cl =>
          width (IR.envsOf envs (cl.2.map Prod.fst))).sum :=
      le_sum_of_mem' (List.mem_map_of_mem hcl)
    omega
  · refine Nat.le_trans (bound_dispatchIn _ (by simpa using hnil)) ?_
    simp only [List.map_map, Function.comp_def]
    have h1 := sum_le_sum (l := largestLast (·.2.length) G)
      (g := fun cl => bound (lowerTree (fun _ => DecisionPath.block) DecisionPath.block (mk cl.2)) + 2)
      (h := fun cl => width (IR.envsOf envs (cl.2.map Prod.fst)) * (K + 2))
      (fun cl hcl' => by
        have := hbr cl.2 (List.mem_map.2 ⟨cl, hcl', rfl⟩)
        have := one_le_width (IR.envsOf envs (cl.2.map Prod.fst))
        rw [Nat.mul_add]
        omega)
    rw [sum_map_mul] at h1
    omega

theorem sum_map_le_of_forall {α : Type} (f g : α → Nat) {l : List α} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := sum_le_sum h

/-- The decision program of items whose blocks total at most `dsize ps`: at most `E` branches,
    each with every item at most once. -/
theorem _root_.Cedarc.DecisionPath.codeOfItems_bound {envs : List TypeEnv} {ps : Policies}
    {all : List Item}
    (hsz : (all.map fun it => 5 * mnodes it.2.2 + 12).sum ≤ dsize ps) :
    bound (DecisionPath.codeOfItems envs all) ≤ envs.length * (dsize ps + 11) + 1 := by
  unfold DecisionPath.codeOfItems DecisionPath.lowerItems
  refine Nat.le_trans (mergeAction_bound _) ?_
  dsimp only [DecisionPath.decisionTree]
  split
  · rename_i hS
    obtain ⟨W, hW, -, hb⟩ := action_bound (envs := envs) (all := all) (dsize ps + 9)
      (fun g => DecisionPath.splitBranch IR.splitVars (IR.envsOf envs (g.map Prod.fst))
        (DecisionPath.classItems envs all g))
      (fun g hg => by
        have hL : ((DecisionPath.classItems envs all g).map fun it => 5 * mnodes it.2.2 + 12).sum ≤
            dsize ps := by
          rw [DecisionPath.classList_items envs all g hg, ← DecisionPath.filterMap_eq_map]
          exact Nat.le_trans (restrict_size _ all) hsz
        have := splitBranch_bound ps IR.splitVars (IR.envsOf envs (g.map Prod.fst)) _ hL
        simpa [IR.splitVars] using this)
    have h1 := Nat.mul_le_mul_right (dsize ps + 11) hW
    have h2 : dsize ps + 9 + 2 = dsize ps + 11 := by omega
    rw [h2] at hb
    omega
  · rename_i hS
    have hcs : DecisionPath.classList envs all ≠ [] := by
      intro hnil
      apply hS
      unfold DecisionPath.sharedPositions
      rw [hnil]
      simp
    generalize hSdef : DecisionPath.sharedPositions envs all (DecisionPath.classList envs all) = S at hS ⊢
    have hpart := sum_filter_add (fun it : Item => S.contains it.1) (fun it => 5 * mnodes it.2.2 + 12) all
    generalize hKK : ((all.filter fun it => !S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum = KK
      at hpart
    generalize hdH : ((all.filter fun it => S.contains it.1).map fun it => 5 * mnodes it.2.2 + 12).sum = dH
      at hpart
    obtain ⟨W, hW, hW1, hb⟩ := action_bound (envs := envs) (all := all) (KK + 8)
      (fun g => DecisionPath.splitFall S IR.splitVars (IR.envsOf envs (g.map Prod.fst))
        (DecisionPath.classItems envs all g))
      (fun g hg => by
        have hL : (((DecisionPath.classItems envs all g).filter fun it => !S.contains it.1).map
            fun it => 5 * mnodes it.2.2 + 12).sum ≤ KK := by
          rw [DecisionPath.classList_items envs all g hg, ← DecisionPath.filterMap_eq_map, ← hKK]
          exact restrict_filter_size S _ all
        have := splitFall_bound S IR.splitVars (IR.envsOf envs (g.map Prod.fst)) _ KK hL
        simpa [IR.splitVars] using this)
    have hH := branchTree_bound (fun it : Item => it.2.1) DecisionPath.allowOf DecisionPath.stops
      (fun _ => DecisionPath.block) DecisionPath.block (fun it => 5 * mnodes it.2.2 + 8) envs
      (all.filter fun it => S.contains it.1) (fun it _ => block_bound it)
    simp only [DecisionPath.branchTree, phaseTree_eq, lowerTree_seq, lowerTree_halt, bound] at hH
    have hH' : ((all.filter fun it => S.contains it.1).map fun it => (5 * mnodes it.2.2 + 8) + 4).sum
        = dH := hdH ▸ rfl
    unfold DecisionPath.factoredTree
    simp only [phaseTree_eq]
    simp only [lowerTree_seq, lowerTree_halt, bound]
    have hW1' := hW1 hcs
    have h1 : W * (dsize ps + 11) ≤ envs.length * (dsize ps + 11) := Nat.mul_le_mul_right _ hW
    have h2 : W * (KK + 8 + 2) + W * (dH + 1) ≤ W * (dsize ps + 11) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : dH + 1 ≤ W * (dH + 1) := Nat.le_mul_of_pos_left _ hW1'
    omega

/-- The decision program: at most `E` branches, each with every policy at
    most once. -/
theorem _root_.Cedarc.DecisionPath.codeOf_bound {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    bound (DecisionPath.codeOf envs (ps.zip ms)) ≤ envs.length * (dsize ps + 11) + 1 :=
  DecisionPath.codeOfItems_bound (Nat.le_of_eq (zip_dsize hF))

/-! ### Compiled policy sets -/

open Cedarx Cedarx.Packed in
section
/-- The number of nodes of the expressions of the policies. -/
def policyNodes (ps : Policies) : Nat := (ps.map fun p => exprNodes p.toExpr).sum

theorem policyNodes_normed {ps qs : Policies} (h : List.Forall₂ Proof.Normed ps qs) :
    policyNodes qs = policyNodes ps := by
  simp only [policyNodes, Proof.exprNodes_normed h]

theorem sum_lin (ps : Policies) (a b : Nat) :
    (ps.map fun p => a * exprNodes p.toExpr + b).sum = a * policyNodes ps + b * ps.length := by
  induction ps with
  | nil => simp [policyNodes]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, policyNodes, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

theorem compileProg_size {ets : EntitySchema} {nres : Nat} {c : IR.Code} {pp : PProg}
    (h : compileProg ets nres c = .ok pp) : pp.prog.size ≤ IR.bound c := by
  unfold compileProg at h
  obtain ⟨cp, hcp, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq] at h
  subst h
  unfold assembleProg at hcp
  obtain ⟨cp₀, h₀, hcp⟩ := except_bind_ok_iff.1 hcp
  simp only [Except.ok.injEq] at hcp
  subst hcp
  simpa [Packed.toPackedProg, resolveHints] using
    Nat.le_trans (IR.progCode_size cp₀) (IR.assemble_length h₀)

theorem zip_sum {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) (f : Policy → Nat) :
    ((ps.zip ms).map fun pm => f pm.1).sum = (ps.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem zip_typed {envs : List TypeEnv} {ps : Policies} {ms : List MTypedExpr}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    ∀ pm ∈ ps.zip ms, mnodes pm.2 ≤ exprNodes pm.1.toExpr := by
  induction h with
  | nil => simp
  | cons hpm _ ih =>
    intro pm hpm'
    simp only [List.zip_cons_cons, List.mem_cons] at hpm'
    rcases hpm' with rfl | hpm'
    · exact Nat.le_of_eq (mergedIn_nodes hpm)
    · exact ih pm hpm'

/-- The full program has at most `E + 1` copies of each policy, at five
    instructions per node and five more per policy, plus a constant per
    environment. -/
theorem compilePolicySet_full_size {ps : Policies} {schema : Schema} {mode : FullPath.Mode} {cps : PCompiledPolicySet}
    (h : compilePolicySet ps schema .full mode = .ok cps) :
    cps.prog.prog.size ≤
      (schema.environments.length + 1) * (5 * policyNodes ps + 9 * ps.length + 10) + 1 := by
  obtain ⟨-, -, qs, ms, hN, hms, hc⟩ := Proof.compilePolicySet_full_inv h
  have hn : policyNodes qs ≤ policyNodes ps := Proof.policyNodes_le_sim hN
  have hl := Proof.simLength hN
  have h1 := compileProg_size hc
  have h2 := FullPath.codeOf_bound schema.environments mode (qs.zip ms) (zip_typed hms)
  rw [zip_sum hms (fun p => 5 * exprNodes p.toExpr + 9), sum_lin] at h2
  rw [← hl] at h2
  have h3 := Nat.mul_le_mul_left (schema.environments.length + 1)
    (show 5 * policyNodes qs + 9 * ps.length + 10 ≤ 5 * policyNodes ps + 9 * ps.length + 10 by omega)
  omega

/-- The decision program has at most `E` branches, each with every policy at
    most once. -/
theorem compilePolicySet_decision_size {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compilePolicySet ps schema .decision mode = .ok cps) :
    cps.prog.prog.size ≤
      schema.environments.length * (5 * policyNodes ps + 12 * ps.length + 11) + 1 := by
  obtain ⟨-, -, ms₀, hty, hp⟩ := Proof.compilePolicySet_decision_inv h
  obtain ⟨qs, ms, hN, hF, hc⟩ := Proof.decisionProg_inv (Proof.typePolicies_inv hty).2.2 hp
  have h1 := compileProg_size hc
  have hsub : (Steps.decisionItems schema.environments (index 0 (qs.zip ms))).Sublist
      (index 0 (qs.zip ms)) := OptPasses.dropDom_sublist _ _
  have hsum := sublist_sum_le (fun it : Item => 5 * mnodes it.2.2 + 12) hsub
  have hdq : dsize qs ≤ dsize ps := by
    simp only [dsize]
    have e : ∀ l : Policies, (l.map fun p => 5 * exprNodes p.toExpr + 12) =
        (l.map fun p => exprNodes p.toExpr).map (fun n => 5 * n + 12) := by
      intro l; simp only [List.map_map, Function.comp_def]
    rw [e qs, e ps]
    have := Proof.policyNodes_le_sim hN
    have key : ∀ (l : List Nat), (l.map fun n => 5 * n + 12).sum = 5 * l.sum + 12 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [key, key]
    simp only [List.length_map, Proof.simLength hN]
    omega
  have h2 := DecisionPath.codeOfItems_bound (envs := schema.environments)
    (Nat.le_trans (Nat.le_trans hsum (Nat.le_of_eq (zip_dsize hF))) hdq)
  simp only [dsize] at h2
  rw [sum_lin] at h2
  omega

theorem sum_const {α : Type} (l : List α) (k : Nat) : (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul]; omega

/-- The environments of a schema: for each action, its principal types times
    its resource types. -/
theorem environments_length (schema : Schema) :
    schema.environments.length =
      (schema.acts.toList.map fun ae =>
        ae.2.appliesToPrincipal.toList.length * ae.2.appliesToResource.toList.length).sum := by
  simp only [Schema.environments, List.length_map, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro ae _
  show (List.map _ (ae.2.appliesToPrincipal.toList.product ae.2.appliesToResource.toList)).length = _
  rw [List.length_map]
  simp only [List.product, List.length_flatMap, List.length_map]
  exact sum_const _ _

theorem sum_mul_le_sq : ∀ (l : List (Nat × Nat)),
    (l.map fun x => x.1 * x.2).sum ≤ (l.map fun x => x.1 + x.2).sum * (l.map fun x => x.1 + x.2).sum
  | [] => by simp
  | (a, b) :: l => by
    have ih := sum_mul_le_sq l
    simp only [List.map_cons, List.sum_cons]
    generalize (l.map fun x => x.1 * x.2).sum = S at ih ⊢
    generalize (l.map fun x => x.1 + x.2).sum = T at ih ⊢
    have h1 : a * b ≤ (a + b) * (a + b) := Nat.mul_le_mul (Nat.le_add_right a b) (Nat.le_add_left b a)
    generalize a + b = X at h1 ⊢
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega

/-- The environments are at most the square of the number of principal and
    resource types the actions apply to. -/
theorem environments_sq (schema : Schema) :
    schema.environments.length ≤
      (schema.acts.toList.map fun ae =>
        ae.2.appliesToPrincipal.toList.length + ae.2.appliesToResource.toList.length).sum ^ 2 := by
  rw [environments_length, Nat.pow_two]
  have := sum_mul_le_sq (schema.acts.toList.map fun ae =>
    (ae.2.appliesToPrincipal.toList.length, ae.2.appliesToResource.toList.length))
  simpa [List.map_map, Function.comp_def] using this

end

end Cedarc.Pass
