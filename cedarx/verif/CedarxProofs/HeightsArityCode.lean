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
import CedarxProofs.HeightsArity
import CedarxProofs.HeightsAsm
import CedarcSpec.Thm.Pass.Pinned
import CedarcSpec.Thm.Pass.Simplify
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Pass.Tree

/-!
# `CodeAr` of the generated code

The expressions of the code that `Steps.fullCode`, `Steps.decisionCode` and the template blocks
build satisfy `ArityOk` (`HeightsArity.lean`): every expression is the typing of an item, a
sub-typing of it that `peel` takes apart, or its restriction to some environments, and none of
these rewrites adds a call or changes the number of arguments of one.

* `restrict_ar`: `Merged.restrict` keeps `ArityOk`.
* `peel_ar`, `mergeAction_ar`, the lemmas on `seqs`, `dispatchIn`, `typeChain`, `uidChain`.
* the dispatch trees: `indexTree`, `splitTree`, the decision tree and the full-path arrangement.
-/

open Cedarx Cedarc Cedarc.IR Cedarc.Pass Cedarc.Merged
open Cedar.Spec Cedar.Validation
open CedarxProofs.HCompile CedarxProofs.HAsm

namespace CedarxProofs.HArityCode

theorem pick_mem {α : Type} (keep : List Bool) (l : List α) {x : α} (h : x ∈ Merged.pick keep l) : x ∈ l := by
  unfold Merged.pick at h
  obtain ⟨⟨b, a⟩, hm, hx⟩ := List.mem_filterMap.1 h
  have := (List.of_mem_zip hm).2
  cases b <;> simp at hx
  cases hx
  exact this

theorem restrictList_length (keep : List Bool) :
    ∀ xs : List MTypedExpr, (restrictList keep xs).length = xs.length
  | [] => by simp [restrictList]
  | x :: xs => by simp [restrictList, restrictList_length keep xs]

theorem restrictList_snd (keep : List Bool) :
    ∀ axs : List (Attr × MTypedExpr), (restrictRec keep axs).map Prod.snd = restrictList keep (axs.map Prod.snd)
  | [] => by simp [restrictRec, restrictList]
  | (a, x) :: axs => by simp [restrictRec, restrictList, restrictList_snd keep axs]

theorem restrictList_ar (keep : List Bool) :
    ∀ xs : List MTypedExpr, (∀ x ∈ xs, ArityOk x → ArityOk (restrict keep x)) → ArityOkL xs →
      ArityOkL (restrictList keep xs)
  | [], _, _ => trivial
  | x :: xs, ih, h =>
    ⟨ih x (by simp) h.1, restrictList_ar keep xs (fun y hy => ih y (List.mem_cons_of_mem _ hy)) h.2⟩

theorem arityOkR_snd_iff : ∀ axs : List (Attr × MTypedExpr), ArityOkR axs ↔ ArityOkL (axs.map Prod.snd)
  | [] => by simp [ArityOkR, ArityOkL]
  | (a, x) :: axs => by simp [ArityOkR, ArityOkL, arityOkR_snd_iff axs]

theorem sizeOf_snd_lt {axs : List (Attr × MTypedExpr)} {y : MTypedExpr} (hy : y ∈ axs.map Prod.snd) :
    sizeOf y < 1 + sizeOf axs := by
  obtain ⟨⟨a, z⟩, hm, rfl⟩ := List.mem_map.1 hy
  have := List.sizeOf_lt_of_mem hm
  simp only [Prod.mk.sizeOf_spec] at this ⊢
  omega

theorem restrict_ar (keep : List Bool) : ∀ m : MTypedExpr, ArityOk m → ArityOk (restrict keep m)
  | .lit _ _, _ => by simp [restrict, ArityOk]
  | .var _ _, _ => by simp [restrict, ArityOk]
  | .ite a b c _, h => by
    rw [restrict]
    exact ⟨restrict_ar keep a h.1, restrict_ar keep b h.2.1, restrict_ar keep c h.2.2⟩
  | .and a b _, h => by
    rw [restrict]; exact ⟨restrict_ar keep a h.1, restrict_ar keep b h.2⟩
  | .or a b _, h => by
    rw [restrict]; exact ⟨restrict_ar keep a h.1, restrict_ar keep b h.2⟩
  | .unaryApp _ a _, h => by rw [restrict]; exact restrict_ar keep a h
  | .binaryApp _ a b _, h => by
    rw [restrict]; exact ⟨restrict_ar keep a h.1, restrict_ar keep b h.2⟩
  | .getAttr a _ _, h => by rw [restrict]; exact restrict_ar keep a h
  | .hasAttr a _ _, h => by rw [restrict]; exact restrict_ar keep a h
  | .extHasAttr a _ _ _, h => by rw [restrict]; exact restrict_ar keep a h
  | .set xs _, h => by
    rw [restrict]
    exact restrictList_ar keep xs (fun y hy => by
      have := List.sizeOf_lt_of_mem hy
      exact restrict_ar keep y) h
  | .record axs _, h => by
    rw [restrict]
    refine (arityOkR_snd_iff _).2 ?_
    rw [restrictList_snd]
    exact restrictList_ar keep (axs.map Prod.snd) (fun y hy => by
      have := sizeOf_snd_lt hy
      exact restrict_ar keep y) ((arityOkR_snd_iff _).1 h)
  | .call f xs a, h => by
    rw [restrict]
    refine ⟨fun hd => ?_, restrictList_ar keep xs (fun y hy => by
      have := List.sizeOf_lt_of_mem hy
      exact restrict_ar keep y) h.2⟩
    have hd' : (MTypedExpr.call f xs a).deadEverywhere = false := by
      simp only [MTypedExpr.deadEverywhere, MTypedExpr.anns, List.all_eq_false] at hd ⊢
      obtain ⟨x, hx, hn⟩ := hd
      exact ⟨x, pick_mem keep a hx, hn⟩
    rw [restrictList_length]
    exact h.1 hd'
termination_by m => sizeOf m
decreasing_by
  all_goals simp_wf
  all_goals omega

/-! ### Generic code builders -/

theorem car_seqs : ∀ cs : List Code, (∀ c ∈ cs, CodeAr c) → CodeAr (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), car_seqs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem car_dispatchIn : ∀ (bs : List (List EntityUID × Code)), (∀ g ∈ bs, CodeAr g.2) →
    CodeAr (dispatchIn bs)
  | [], _ => trivial
  | [(us, c)], h => h (us, c) (by simp)
  | (us, c) :: b :: rest, h =>
    ⟨h (us, c) (by simp), car_dispatchIn (b :: rest) (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem car_typeChain {v : Var} :
    ∀ (cs : List (EntityType × Code)), (∀ g ∈ cs, CodeAr g.2) → CodeAr (typeChain v cs)
  | [], _ => trivial
  | [(k, c)], h => h (k, c) (by simp)
  | (k, c) :: b :: rest, h =>
    ⟨h (k, c) (by simp), car_typeChain (b :: rest) (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem car_uidChain {v : Var} :
    ∀ (gs : List (EntityUID × Code)), (∀ g ∈ gs, CodeAr g.2) → CodeAr (uidChain v gs)
  | [], _ => trivial
  | (k, c) :: gs, h =>
    ⟨h (k, c) (by simp), car_uidChain gs (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem car_indexTree {α : Type} {P : α → Prop} {blkIn : List EntityUID → α → Code} {blk : α → Code}
    (hb : ∀ a, P a → CodeAr (blk a))
    (pol : α → Policy) (envs : List TypeEnv) :
    ∀ (vs : List Var) (L : List α), (∀ a ∈ L, P a) →
      CodeAr (lowerTree blkIn blk (indexTree pol envs vs L))
  | [], L, h => by
    rw [indexTree, lowerTree_leaf]
    exact car_seqs _ fun c hc => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc; exact hb it (h it hit)
  | v :: vs, L, h => by
    simp only [indexTree]
    split
    · rw [lowerTree_uid]
      refine ⟨car_indexTree hb pol envs vs _ fun it hit => h it (List.mem_filter.1 hit).1, ?_⟩
      refine car_uidChain _ fun g hg => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 hg'
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg''
      simp only [lowerTree_leaf]
      refine car_seqs _ fun c hc => ?_
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
      exact hb it (h it (List.mem_filter.1 hit).1)
    · exact car_indexTree hb pol envs vs L h

theorem car_splitTree {α : Type} {P : α → Prop} {blkIn : List EntityUID → α → Code} {blk : α → Code}
    (base : List TypeEnv → List α → Tree α) (refine : List Bool → List TypeEnv → α → Option α)
    (pays : List α → List ((EntityType × List TypeEnv) × List (Option α)) → Bool)
    (hbase : ∀ envs L, (∀ a ∈ L, P a) → CodeAr (lowerTree blkIn blk (base envs L)))
    (hr : ∀ keep genvs a a', refine keep genvs a = some a' → P a → P a') :
    ∀ (vs : List Var) (envs : List TypeEnv) (L : List α), (∀ a ∈ L, P a) →
      CodeAr (lowerTree blkIn blk (splitTree base refine pays vs envs L))
  | [], envs, L, h => by
    simp only [splitTree]
    exact hbase envs L h
  | v :: vs, envs, L, h => by
    simp only [splitTree]
    split
    · exact car_splitTree base refine pays hbase hr vs envs L h
    split
    · rw [lowerTree_typeIs]
      simp only [List.map_map, Function.comp_def]
      refine car_typeChain _ (fun g hg => ?_)
      obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
      refine car_splitTree base refine pays hbase hr vs _ _ (fun a ha => ?_)
      obtain ⟨a'', ha'', hid⟩ := List.mem_filterMap.1 ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha''
      exact hr _ _ _ _ hid (h a₀ ha₀)
    · exact car_splitTree base refine pays hbase hr vs envs L h

/-! ### `mergeAction` -/

theorem car_chainBuild : ∀ (bs : List (List EntityUID × Code)) (f : Code),
    CodeAr (chainBuild bs f) ↔ (∀ b ∈ bs, CodeAr b.2) ∧ CodeAr f
  | [], f => by simp [chainBuild]
  | (us, c) :: bs, f => by
    have ih := car_chainBuild bs f
    simp only [chainBuild, CodeAr, ih, List.mem_cons, forall_eq_or_imp]
    exact and_assoc.symm

theorem car_mergeChain {c : Code} (h : CodeAr c) : CodeAr (mergeChain c) := by
  unfold mergeChain
  split
  · rw [car_chainBuild]
    rw [← chainBuild_chainOf c, car_chainBuild] at h
    refine ⟨fun b hb => ?_, h.2⟩
    have hmem : b.2 ∈ (mergeEq ((chainOf c).1.filter fun b => !b.2.same (chainOf c).2)).map (·.2) :=
      List.mem_map_of_mem hb
    have := (mergeEq_codes _).subset hmem
    obtain ⟨b0, hb0, h0⟩ := List.mem_map.1 this
    rw [← h0]
    exact h.1 b0 (List.mem_filter.1 hb0).1
  · exact h

theorem car_mergeAction : ∀ (c : Code), CodeAr c → CodeAr (mergeAction c)
  | .seq a b, h => ⟨car_mergeAction a h.1, car_mergeAction b h.2⟩
  | .uidIn .action us t' e, h => car_mergeChain h
  | .expr _, h | .actionEq _, h | .uidIn .principal .., h
  | .uidIn .resource .., h | .uidIn .context .., h | .typeIs .., h
  | .lit _, h | .pick _, h | .setRes _, h | .setErr _, h
  | .cond .., h | .handle .., h | .halt, h | .skip, h | .guard .., h => h

/-! ### `peel` -/

theorem peel_ar {tail : MTypedExpr → Code} (ht : ∀ m, ArityOk m → CodeAr (tail m)) :
    ∀ (m : MTypedExpr), ArityOk m → CodeAr (peel tail m)
  | m, h => by
    by_cases hm : ∃ ml mr a, m = .and ml mr a
    · obtain ⟨ml, mr, a, rfl⟩ := hm
      rw [peel.eq_1]
      split
      · exact peel_ar ht mr h.2
      · split
        · exact ⟨h.1, peel_ar ht mr h.2⟩
        · exact ht _ h
    · rw [peel.eq_2 tail m (fun ml mr a hm' => hm ⟨ml, mr, a, hm'⟩)]
      exact ht m h
termination_by m => sizeOf m
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

/-! ### The blocks -/

theorem car_stop (allow : Bool) : CodeAr (DecisionPath.stop allow) := by
  cases allow <;> simp [DecisionPath.stop, CodeAr]

theorem car_handledRes (k : Nat) {m : MTypedExpr} (h : ArityOk m) : CodeAr (handledRes k m) :=
  ⟨⟨h, trivial⟩, trivial⟩

theorem car_block {decided : Bool} {it : Item} {m : MTypedExpr} (h : ArityOk m) :
    CodeAr (Pass.block decided it m) := by
  unfold Pass.block; split
  · exact peel_ar (tail := handledRes it.1) (fun m hm => car_handledRes _ hm) _ h
  · exact ⟨h, trivial⟩

theorem car_fullBlock {it : Item} (h : ArityOk it.2.2) : CodeAr (fullBlock it) := car_block h

theorem car_classBlock {envs : List TypeEnv} {us : List EntityUID} {it : Item} (h : ArityOk it.2.2) :
    CodeAr (classBlock envs us it) := by
  unfold classBlock
  split
  · exact car_block (restrict_ar _ _ h)
  · exact car_fullBlock h

theorem car_decBlock {it : Item} (h : ArityOk it.2.2) : CodeAr (DecisionPath.block it) := by
  unfold DecisionPath.block
  split
  · exact car_stop _
  split
  · exact ⟨h, car_stop _, trivial⟩
  · exact peel_ar (tail := DecisionPath.handledStop (DecisionPath.allowOf it))
      (fun m hm => ⟨⟨hm, car_stop _, trivial⟩, trivial⟩) _ h

/-! ### The full path -/

theorem liveRefine_eq {keep : List Bool} {genvs : List TypeEnv} {a a' : Item}
    (h : FullPath.liveRefine keep genvs a = some a') : a' = a := by
  unfold FullPath.liveRefine at h
  split at h
  · cases h; rfl
  · cases h

theorem car_splitFull {P : Item → Prop} {blkIn : List EntityUID → Item → Code} {blk : Item → Code}
    (hb : ∀ a, P a → CodeAr (blk a)) (vs : List Var) (envs : List TypeEnv) (L : List Item)
    (h : ∀ a ∈ L, P a) : CodeAr (lowerTree blkIn blk (FullPath.splitFull vs envs L)) :=
  car_splitTree (P := P) _ _ _ (fun envs L h => car_indexTree hb _ envs pinVars L h)
    (fun _ _ a a' hr hp => by rw [liveRefine_eq hr]; exact hp) vs envs L h

theorem car_arrange {P : Item → Prop} (envs : List TypeEnv) (mode : FullPath.Mode)
    (blk : Item → Code) (blkIn : List EntityUID → Item → Code) (items : List Item)
    (h : ∀ it ∈ items, P it) (hb : ∀ it, P it → CodeAr (blk it))
    (hbi : ∀ us it, P it → CodeAr (blkIn us it)) :
    CodeAr (FullPath.arrange envs mode blk blkIn items) := by
  have hs : ∀ L : List Item, (∀ it ∈ L, it ∈ items) → CodeAr (seqs (L.map blk)) := fun L hL =>
    car_seqs _ (fun c hc => by obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc; exact hb it (h _ (hL it hit)))
  unfold FullPath.arrange
  rw [schedule_id]
  unfold FullPath.fullTree
  cases mode with
  | plain =>
    rw [lowerTree_leaf]
    exact hs items (fun _ h => h)
  | dispatch =>
    rw [lowerTree_seq]
    refine ⟨?_, car_indexTree hb (fun it : Item => it.2.1) envs _ _
      (fun it hit => h it (List.mem_filter.1 hit).1)⟩
    unfold FullPath.dispatchTree
    split
    · rw [lowerTree_leaf]
      exact hs _ (fun _ h => (List.mem_filter.1 h).1)
    · rw [lowerTree_action, List.map_map]
      refine car_dispatchIn _ (fun g hg => ?_)
      obtain ⟨us, -, rfl⟩ := List.mem_map.1 hg
      unfold FullPath.classTree
      exact car_splitFull (hbi us) _ _ _ (fun it hit =>
        h it (List.mem_filter.1 (List.mem_filter.1 hit).1).1)

/-! ### The decision path -/

/-- The item's typing has well-formed calls. -/
def ItemAr (it : Item) : Prop := ArityOk it.2.2

theorem restrictItem_ar {keep : List Bool} {it it' : Item}
    (h : DecisionPath.restrictItem keep it = some it') (hi : ItemAr it) : ItemAr it' := by
  unfold DecisionPath.restrictItem at h
  split at h
  · cases h
  · cases h
    exact restrict_ar keep _ hi

theorem cut_mem {α : Type} (stops : α → Bool) : ∀ (L : List α) (x : α), x ∈ DecisionPath.cut stops L → x ∈ L
  | [], x, h => by simp [DecisionPath.cut] at h
  | it :: its, x, h => by
    unfold DecisionPath.cut at h
    split at h
    · simp at h; simp [h]
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (cut_mem stops its x h)

theorem runForbids_mem {α : Type} (allow stops : α → Bool) (L : List α) {x : α}
    (h : x ∈ DecisionPath.runForbids allow stops L) : x ∈ L :=
  (List.mem_filter.1 (cut_mem _ _ _ h)).1

theorem runPermits_mem {α : Type} (allow stops : α → Bool) (L : List α) {x : α}
    (h : x ∈ DecisionPath.runPermits allow stops L) : x ∈ L :=
  (List.mem_filter.1 (cut_mem _ _ _ h)).1

theorem sortByCost_mem {L : List Item} {x : Item} (h : x ∈ DecisionPath.sortByCost L) : x ∈ L :=
  List.mem_mergeSort.1 h

theorem addToClass_mem {α κ : Type} [BEq κ] (k : κ) (x : α) :
    ∀ (gs : List (κ × List α)) (g : κ × List α), g ∈ addToClass k x gs → ∀ y ∈ g.2,
      y = x ∨ ∃ g' ∈ gs, y ∈ g'.2
  | [], g, hg, y, hy => by
    simp only [addToClass, List.mem_singleton] at hg
    subst hg
    simp at hy
    exact Or.inl hy
  | (k', xs) :: gs, g, hg, y, hy => by
    unfold addToClass at hg
    split at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact Or.inr ⟨(k', xs), by simp, hy⟩
        · exact Or.inl hy
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hy⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact Or.inr ⟨_, by simp, hy⟩
      · rcases addToClass_mem k x gs g hg y hy with h | ⟨g', hg', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩

theorem foldl_addToClass_mem {α κ : Type} [BEq κ] (key : α → κ) :
    ∀ (xs : List α) (gs0 : List (κ × List α)) (g : κ × List α),
      g ∈ xs.foldl (fun gs x => addToClass (key x) x gs) gs0 → ∀ y ∈ g.2,
        y ∈ xs ∨ ∃ g' ∈ gs0, y ∈ g'.2
  | [], gs0, g, hg, y, hy => Or.inr ⟨g, hg, hy⟩
  | x :: xs, gs0, g, hg, y, hy => by
    rcases foldl_addToClass_mem key xs _ g hg y hy with h | ⟨g', hg', h⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases addToClass_mem (key x) x gs0 g' hg' y h with h | ⟨g'', hg'', h⟩
      · exact Or.inl (h ▸ List.mem_cons_self)
      · exact Or.inr ⟨g'', hg'', h⟩

theorem groupByKey_mem {α κ : Type} [BEq κ] (key : α → κ) (xs : List α) :
    ∀ g ∈ groupByKey key xs, ∀ y ∈ g.2, y ∈ xs := by
  intro g hg y hy
  rcases foldl_addToClass_mem key xs [] g hg y hy with h | ⟨g', hg', _⟩
  · exact h
  · simp at hg'

theorem largestLast_mem {β : Type} (size : β → Nat) (l : List β) : ∀ y ∈ largestLast size l, y ∈ l := by
  fun_induction largestLast size l with
  | case1 => simp
  | case2 => simp
  | case3 a b l h ih =>
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · have := ih y hy
      simp only [List.mem_cons] at this ⊢
      rcases this with h | h <;> simp [h]
  | case4 a b l h ih =>
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · have := ih y hy
      simp only [List.mem_cons] at this ⊢
      rcases this with h | h <;> simp [h]

theorem perAction_ar {envs : List TypeEnv} {all : List Item} (h : ∀ it ∈ all, ItemAr it) :
    ∀ g ∈ DecisionPath.perAction envs all, ∀ it ∈ g.2, ItemAr it := by
  intro g hg it hit
  unfold DecisionPath.perAction at hg
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
  obtain ⟨it0, hit0, hr⟩ := List.mem_filterMap.1 hit
  exact restrictItem_ar hr (h it0 hit0)

theorem classList_ar {envs : List TypeEnv} {all : List Item} (h : ∀ it ∈ all, ItemAr it) :
    ∀ cl ∈ DecisionPath.classList envs all, ∀ g ∈ cl, ∀ it ∈ g.2, ItemAr it := by
  intro cl hcl g hg it hit
  unfold DecisionPath.classList at hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
  have h1 := largestLast_mem _ _ c hc
  exact perAction_ar h _ (groupByKey_mem _ _ c h1 g hg) it hit

theorem classItems_ar {envs : List TypeEnv} {all : List Item} (h : ∀ it ∈ all, ItemAr it)
    {cl : List (EntityUID × List Item)} (hcl : ∀ g ∈ cl, ∀ it ∈ g.2, ItemAr it) :
    ∀ it ∈ DecisionPath.classItems envs all cl, ItemAr it := by
  intro it hit
  unfold DecisionPath.classItems at hit
  split at hit
  · rename_i _ u L
    exact hcl (u, L) (by simp) it hit
  · obtain ⟨it0, hit0, hr⟩ := List.mem_filterMap.1 hit
    exact restrictItem_ar hr (h it0 hit0)

theorem car_branchTree {α : Type} {P : α → Prop} {blkIn : List EntityUID → α → Code} {blk : α → Code}
    (hb : ∀ a, P a → CodeAr (blk a)) (pol : α → Policy) (allow stops : α → Bool)
    (envs : List TypeEnv) (L : List α) (h : ∀ a ∈ L, P a) :
    CodeAr (lowerTree blkIn blk (DecisionPath.branchTree pol allow stops envs L)) := by
  unfold DecisionPath.branchTree
  rw [lowerTree_seq, lowerTree_seq, phaseTree_eq, phaseTree_eq]
  refine ⟨car_indexTree hb pol envs _ _ (fun a ha => h a (runForbids_mem _ _ _ ha)),
    car_indexTree hb pol envs _ _ (fun a ha => h a (runPermits_mem _ _ _ ha)), trivial⟩

theorem car_branchFall {α : Type} {P : α → Prop} {blkIn : List EntityUID → α → Code} {blk : α → Code}
    (hb : ∀ a, P a → CodeAr (blk a)) (pol : α → Policy) (allow stops : α → Bool)
    (envs : List TypeEnv) (L : List α) (h : ∀ a ∈ L, P a) :
    CodeAr (lowerTree blkIn blk (DecisionPath.branchFall pol allow stops envs L)) := by
  unfold DecisionPath.branchFall
  rw [lowerTree_seq, phaseTree_eq, phaseTree_eq]
  exact ⟨car_indexTree hb pol envs _ _ (fun a ha => h a (runForbids_mem _ _ _ ha)),
    car_indexTree hb pol envs _ _ (fun a ha => h a (runPermits_mem _ _ _ ha))⟩

theorem car_splitBranch {blkIn : List EntityUID → Item → Code}
    (hb : ∀ a, ItemAr a → CodeAr (DecisionPath.block a)) (vs : List Var) (envs : List TypeEnv)
    (L : List Item) (h : ∀ a ∈ L, ItemAr a) :
    CodeAr (lowerTree blkIn DecisionPath.block (DecisionPath.splitBranch vs envs L)) :=
  car_splitTree (P := ItemAr) _ _ _
    (fun envs L h => car_branchTree hb _ _ _ envs _ (fun a ha => h a (sortByCost_mem ha)))
    (fun _ _ a a' hr hp => restrictItem_ar hr hp) vs envs L h

theorem car_splitFall {blkIn : List EntityUID → Item → Code}
    (hb : ∀ a, ItemAr a → CodeAr (DecisionPath.block a)) (S : List Nat) (vs : List Var)
    (envs : List TypeEnv) (L : List Item) (h : ∀ a ∈ L, ItemAr a) :
    CodeAr (lowerTree blkIn DecisionPath.block (DecisionPath.splitFall S vs envs L)) :=
  car_splitTree (P := ItemAr) _ _ _
    (fun envs L h => car_branchFall hb _ _ _ envs _ (fun a ha =>
      h a (List.mem_filter.1 (sortByCost_mem ha)).1))
    (fun _ _ a a' hr hp => restrictItem_ar hr hp) vs envs L h

theorem car_decisionTree (envs : List TypeEnv) (all : List Item) (h : ∀ it ∈ all, ItemAr it) :
    CodeAr (lowerTree (fun _ => DecisionPath.block) DecisionPath.block
      (DecisionPath.decisionTree envs all)) := by
  have hcl := fun cl hcl => classList_ar (envs := envs) h cl hcl
  unfold DecisionPath.decisionTree
  dsimp only
  split
  · rw [lowerTree_action, List.map_map]
    refine car_dispatchIn _ (fun g hg => ?_)
    obtain ⟨cl, hcl', rfl⟩ := List.mem_map.1 hg
    exact car_splitBranch (fun a ha => car_decBlock ha) _ _ _
      (classItems_ar h (hcl cl hcl'))
  · unfold DecisionPath.factoredTree
    rw [lowerTree_seq, lowerTree_seq, lowerTree_seq, phaseTree_eq, phaseTree_eq, lowerTree_action,
      List.map_map]
    refine ⟨car_indexTree (fun a ha => car_decBlock ha) _ _ _ _
      (fun a ha => (List.mem_filter.1 (runForbids_mem _ _ _ ha)).1 |> fun h' => h a h'), ?_,
      car_indexTree (fun a ha => car_decBlock ha) _ _ _ _
        (fun a ha => h a (List.mem_filter.1 (runPermits_mem _ _ _ ha)).1), trivial⟩
    refine car_dispatchIn _ (fun g hg => ?_)
    obtain ⟨cl, hcl', rfl⟩ := List.mem_map.1 hg
    exact car_splitFall (fun a ha => car_decBlock ha) _ _ _ _
      (classItems_ar h (hcl cl hcl'))

/-! ### The code of the two paths -/

theorem itemAr_index {pm : List (Policy × MTypedExpr)} (h : ∀ q ∈ pm, ArityOk q.2) (k : Nat) :
    ∀ it ∈ index k pm, ItemAr it := by
  intro it hit
  obtain ⟨i, hi, -⟩ := mem_index.1 hit
  exact h _ (List.mem_of_getElem? hi)

theorem car_codeOfItems (envs : List TypeEnv) (its : List Item) (h : ∀ it ∈ its, ItemAr it) :
    CodeAr (DecisionPath.codeOfItems envs its) :=
  car_mergeAction _ (car_decisionTree envs its h)

/-- The block of a template of a decision set, or the program of the forbids. -/
theorem decisionCodeOf_ar (envs : List TypeEnv) {pm : List (Policy × MTypedExpr)}
    (h : ∀ q ∈ pm, ArityOk q.2) : CodeAr (DecisionPath.codeOf envs pm) :=
  car_codeOfItems envs _ (itemAr_index h 0)

theorem fullCodeOf_ar (envs : List TypeEnv) (mode : FullPath.Mode) {pm : List (Policy × MTypedExpr)}
    (h : ∀ q ∈ pm, ArityOk q.2) : CodeAr (FullPath.codeOf envs mode pm) := by
  unfold FullPath.codeOf
  exact ⟨car_arrange (P := ItemAr) envs mode _ _ _
    (fun it hit => itemAr_index h 0 it (List.mem_filter.1 hit).1)
    (fun it hp => car_fullBlock hp) (fun us it hp => car_classBlock hp), trivial⟩

theorem dropDom_mem : ∀ (before its : List Item) (x : Item), x ∈ Rewrite.dropDom before its → x ∈ its
  | _, [], x, h => by simp [Rewrite.dropDom] at h
  | before, it :: rest, x, h => by
    unfold Rewrite.dropDom at h
    rw [List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h
      · simp at h; simp [h]
    · exact List.mem_cons_of_mem _ (dropDom_mem _ rest x h)

theorem policiesAll_ar {f : List TypeEnv → Policy × MTypedExpr → Policy × MTypedExpr}
    (hf : ∀ envs a, ArityOk a.2 → ArityOk (f envs a).2) (envs : List TypeEnv) (ps : Policies)
    {ms : List MTypedExpr} (h : ∀ m ∈ ms, ArityOk m) :
    ∀ q ∈ Steps.policiesAll f envs ps ms, ArityOk q.2 := by
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  exact hf envs a (h _ (List.of_mem_zip ha).2)

/-- The code of the decision program of the fixed sequences. -/
theorem decisionCode_ar (envs : List TypeEnv) (ps : Policies) {ms : List MTypedExpr}
    (h : ∀ m ∈ ms, ArityOk m) : CodeAr (Steps.decisionCode envs ps ms) := by
  unfold Steps.decisionCode Steps.decisionCode3
  refine car_mergeAction _ (car_decisionTree envs _ (fun it hit => ?_))
  unfold Steps.decisionItems at hit
  exact itemAr_index (policiesAll_ar (f := Steps.decisionPolicy)
    (fun envs a ha => CedarxProofs.HArity.decisionPolicy_ar envs ha) envs ps h) 0 it (dropDom_mem _ _ _ hit)

/-- The code of the full program of the fixed sequences. -/
theorem fullCode_ar (envs : List TypeEnv) (mode : FullPath.Mode) (ps : Policies)
    {ms : List MTypedExpr} (h : ∀ m ∈ ms, ArityOk m) : CodeAr (Steps.fullCode envs mode ps ms) := by
  unfold Steps.fullCode Steps.fullCode3
  exact fullCodeOf_ar envs mode (policiesAll_ar (f := Steps.fullPolicy)
    (fun envs a ha => CedarxProofs.HArity.fullPolicy_ar envs ha) envs ps h)

end CedarxProofs.HArityCode
