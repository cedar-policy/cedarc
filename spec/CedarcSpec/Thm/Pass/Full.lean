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
  CedarcSpec.Thm.Pass.Full — the full program of a policy set
  leaves in slot `k` the status of policy `k`, in every mode.

  `codeOf_exec`: if every policy's condition evaluates to a boolean or to an
  error other than `typeError` (`ItemOK`), the policies whose typing is safe evaluate to
  a boolean (`ItemSafe`: their blocks have no error handler), and every policy the full path
  drops (`falseEverywhere`) has status `0`, the full code, from the initial frame,
  halts with the slots `ps.map stat`.

  The proof tracks which slots hold their final status (`Inv r S`: the slots in
  `S` hold it, the others are still `0`), so the order in which the blocks run
  does not matter. A block adds its slot to `S`; the policies that the class of
  the request's action leaves out add their slots without running, because
  their status is `0` (`stat_not_mayHold`).
-/
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Pass.Pinned
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Program.Assemble

open Cedarx

namespace Cedarc.FullPath
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler Cedarc.Pass

/-! ### Targets -/

/-- The target of slot `k`. -/
def target (req : Request) (es : Entities) (ps : List (Policy × Merged.MTypedExpr)) (k : Nat) : UInt8 :=
  stat (ps[k]!).1.toExpr req es

theorem index_facts {req : Request} {es : Entities} {ps : List (Policy × Merged.MTypedExpr)} {it : Item}
    (h : it ∈ index 0 ps) : it.1 < ps.length ∧ target req es ps it.1 = stat it.2.1.toExpr req es := by
  obtain ⟨i, hi, he⟩ := mem_index.1 h
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hi
  simp only [Nat.zero_add] at he
  subst he
  refine ⟨hlt, ?_⟩
  simp [target, getElem!_pos ps it.1 hlt, heq]

/-! ### The invariant -/

/-- The slots in `S` hold their target, the others `0`. -/
def Inv (n : Nat) (T : Nat → UInt8) (r : Array UInt8) (S : Nat → Prop) : Prop :=
  r.size = n ∧ ∀ k < n, (S k → r[k]! = T k) ∧ (¬ S k → r[k]! = 0)

theorem inv_init (n : Nat) (T : Nat → UInt8) : Inv n T (Array.replicate n 0) (fun _ => False) := by
  refine ⟨by simp, fun k hk => ⟨fun h => h.elim, fun _ => ?_⟩⟩
  simp [getElem!_pos (Array.replicate n (0 : UInt8)) k (by simpa using hk)]

theorem inv_set {n : Nat} {T : Nat → UInt8} {r : Array UInt8} {S : Nat → Prop} (h : Inv n T r S)
    {k : Nat} (hk : k < n) : Inv n T (r.set! k (T k)) (fun j => j = k ∨ S j) := by
  obtain ⟨hs, hr⟩ := h
  refine ⟨by simp [hs], fun j hj => ?_⟩
  have hjs : j < r.size := by omega
  by_cases hjk : j = k
  · subst hjk
    refine ⟨fun _ => ?_, fun h => absurd (Or.inl rfl) h⟩
    simp [hjs]
  · have hne : (r.set! k (T k))[j]! = r[j]! := by simp [hjs, Ne.symm hjk]
    rw [hne]
    exact ⟨fun h => (hr j hj).1 (h.resolve_left hjk), fun h => (hr j hj).2 (fun h' => h (Or.inr h'))⟩

theorem inv_skip {n : Nat} {T : Nat → UInt8} {r : Array UInt8} {S : Nat → Prop} (h : Inv n T r S)
    {k : Nat} (h0 : T k = 0) : Inv n T r (fun j => j = k ∨ S j) := by
  obtain ⟨hs, hr⟩ := h
  refine ⟨hs, fun j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    refine ⟨fun _ => ?_, fun h => absurd (Or.inl rfl) h⟩
    by_cases hS : S j
    · exact (hr j hj).1 hS
    · rw [(hr j hj).2 hS, h0]
  · exact ⟨fun h => (hr j hj).1 (h.resolve_left hjk), fun h => (hr j hj).2 (fun h' => h (Or.inr h'))⟩

theorem inv_mono {n : Nat} {T : Nat → UInt8} {r : Array UInt8} {S S' : Nat → Prop} (h : Inv n T r S)
    (he : ∀ k, S k ↔ S' k) : Inv n T r S' :=
  ⟨h.1, fun k hk => ⟨fun h' => (h.2 k hk).1 ((he k).2 h'), fun h' => (h.2 k hk).2 (fun h'' => h' ((he k).1 h''))⟩⟩

theorem inv_done {ps : List (Policy × Merged.MTypedExpr)} {req : Request} {es : Entities} {r : Array UInt8}
    {S : Nat → Prop} (h : Inv ps.length (target req es ps) r S) (hall : ∀ k < ps.length, S k) :
    r = (ps.map fun pm => stat pm.1.toExpr req es).toArray := by
  obtain ⟨hs, hr⟩ := h
  apply Array.ext
  · simp [hs]
  · intro k h₁ h₂
    have hk : k < ps.length := by omega
    have := (hr k hk).1 (hall k hk)
    rw [getElem!_pos r k h₁] at this
    rw [this]
    simp [target, getElem!_pos ps k hk]

/-! ### Blocks -/

/-- A block that stores the target of its item's slot. -/
def StoresTarget (req : Request) (es : Entities) (ps : List (Policy × Merged.MTypedExpr)) (blk : Item → Code)
    (it : Item) : Prop :=
  it.1 < ps.length ∧ ∀ f : Frame, it.1 < f.res.size →
    (f.res[it.1]! = 0 ∨ f.res[it.1]! = target req es ps it.1) →
    ∃ err, (blk it).exec req es false f =
      .ok { stack := f.stack, res := f.res.set! it.1 (target req es ps it.1), err }

/-- Blocks that store their targets add their slots. -/
theorem blocks_run {req : Request} {es : Entities} {ps : List (Policy × Merged.MTypedExpr)}
    (blk : Item → Code) :
    ∀ (L : List Item), (∀ it ∈ L, StoresTarget req es ps blk it) → ∀ (f : Frame) (S : Nat → Prop),
      Inv ps.length (target req es ps) f.res S →
      ∃ f', (seqs (L.map blk)).exec req es false f = .ok f' ∧ f'.stack = f.stack ∧
        Inv ps.length (target req es ps) f'.res (fun j => (∃ it ∈ L, it.1 = j) ∨ S j)
  | [], _, f, S, hinv => ⟨f, seqs_nil_exec, rfl, inv_mono hinv (by simp)⟩
  | it :: L, hL, f, S, hinv => by
    obtain ⟨hlt, hb⟩ := hL it (by simp)
    obtain ⟨err, he⟩ := hb f (by rw [hinv.1]; exact hlt) (by
      by_cases hS : S it.1
      · exact Or.inr ((hinv.2 it.1 hlt).1 hS)
      · exact Or.inl ((hinv.2 it.1 hlt).2 hS))
    have hinv' := inv_set hinv hlt
    obtain ⟨f', h₁, h₂, h₃⟩ := blocks_run blk L (fun x hx => hL x (by simp [hx]))
      { stack := f.stack, res := f.res.set! it.1 (target req es ps it.1), err } _ hinv'
    refine ⟨f', ?_, h₂, inv_mono h₃ ?_⟩
    · rw [List.map_cons, seqs_cons_exec, he]; exact h₁
    · intro k
      simp only [List.mem_cons]
      constructor
      · rintro (⟨x, hx, rfl⟩ | rfl | hS)
        · exact Or.inl ⟨x, Or.inr hx, rfl⟩
        · exact Or.inl ⟨it, Or.inl rfl, rfl⟩
        · exact Or.inr hS
      · rintro (⟨x, rfl | hx, rfl⟩ | hS)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr (Or.inr hS)

/-- Two arrays of the same invariant, for sets of slots that agree, are equal. -/
theorem inv_ext {n : Nat} {T : Nat → UInt8} {r r' : Array UInt8} {S S' : Nat → Prop}
    (h : Inv n T r S) (h' : Inv n T r' S') (he : ∀ k, S k ↔ S' k) : r = r' := by
  obtain ⟨hs, hr⟩ := h
  obtain ⟨hs', hr'⟩ := h'
  apply Array.ext
  · omega
  · intro k h₁ h₂
    have hk : k < n := by omega
    rw [← getElem!_pos r k h₁, ← getElem!_pos r' k h₂]
    by_cases hS : S k
    · rw [(hr k hk).1 hS, (hr' k hk).1 ((he k).1 hS)]
    · rw [(hr k hk).2 hS, (hr' k hk).2 (fun h => hS ((he k).2 h))]

/-- Any order of the blocks of a leaf leaves the same result slots (the schedule of a
    leaf, `Exec/Schedule.lean`, may be any permutation of its items). -/
theorem blocks_perm {req : Request} {es : Entities} {ps : List (Policy × Merged.MTypedExpr)}
    (blk : Item → Code) {L L' : List Item} (hp : L.Perm L')
    (hL : ∀ it ∈ L, StoresTarget req es ps blk it) (f : Frame) (S : Nat → Prop)
    (hinv : Inv ps.length (target req es ps) f.res S) :
    ∃ f₁ f₂, (seqs (L.map blk)).exec req es false f = .ok f₁ ∧
      (seqs (L'.map blk)).exec req es false f = .ok f₂ ∧ f₁.res = f₂.res := by
  obtain ⟨f₁, h₁, -, i₁⟩ := blocks_run blk L hL f S hinv
  obtain ⟨f₂, h₂, -, i₂⟩ := blocks_run blk L' (fun it h => hL it (hp.mem_iff.2 h)) f S hinv
  refine ⟨f₁, f₂, h₁, h₂, inv_ext i₁ i₂ fun k => ?_⟩
  constructor
  · rintro (⟨it, h, e⟩ | hS)
    · exact .inl ⟨it, hp.mem_iff.1 h, e⟩
    · exact .inr hS
  · rintro (⟨it, h, e⟩ | hS)
    · exact .inl ⟨it, hp.mem_iff.2 h, e⟩
    · exact .inr hS

/-- The full block of an item of the set stores its target. -/
theorem fullBlock_stores {envs : List TypeEnv} {req : Request} {es : Entities}
    {ps : List (Policy × Merged.MTypedExpr)} {it : Item} (hmem : it ∈ index 0 ps)
    (hok : ItemOK req es it) (hsafe : ItemSafe envs req es it) :
    StoresTarget req es ps fullBlock it := by
  obtain ⟨hlt, ht⟩ := index_facts (req := req) (es := es) hmem
  refine ⟨hlt, fun f hk hz => ?_⟩
  rw [ht]
  rw [ht] at hz
  exact fullBlock_exec hok hsafe f hk hz

/-- Full blocks of items of the set add their slots. -/
theorem blocks_full {envs : List TypeEnv} {req : Request} {es : Entities}
    {ps : List (Policy × Merged.MTypedExpr)}
    (hok : ∀ it ∈ index 0 ps, ItemOK req es it) (hsafe : ∀ it ∈ index 0 ps, ItemSafe envs req es it)
    (L : List Item) (hL : ∀ it ∈ L, it ∈ index 0 ps) :
    ∀ (f : Frame) (S : Nat → Prop),
      Inv ps.length (target req es ps) f.res S →
      ∃ f', (seqs (L.map fullBlock)).exec req es false f = .ok f' ∧ f'.stack = f.stack ∧
        Inv ps.length (target req es ps) f'.res (fun j => (∃ it ∈ L, it.1 = j) ∨ S j) :=
  blocks_run fullBlock L (fun it h => fullBlock_stores (hL it h) (hok it (hL it h)) (hsafe it (hL it h)))

/-- Items whose target is `0` can be added without running. -/
theorem inv_skips {n : Nat} {T : Nat → UInt8} :
    ∀ (L : List Item), (∀ it ∈ L, T it.1 = 0) → ∀ (r : Array UInt8) (S : Nat → Prop),
      Inv n T r S → Inv n T r (fun j => (∃ it ∈ L, it.1 = j) ∨ S j)
  | [], _, r, S, h => inv_mono h (by simp)
  | it :: L, hL, r, S, h => by
    have := inv_skips L (fun x hx => hL x (by simp [hx])) r _ (inv_skip h (hL it (by simp)))
    refine inv_mono this ?_
    intro k
    simp only [List.mem_cons]
    constructor
    · rintro (⟨x, hx, rfl⟩ | rfl | hS)
      · exact Or.inl ⟨x, Or.inr hx, rfl⟩
      · exact Or.inl ⟨it, Or.inl rfl, rfl⟩
      · exact Or.inr hS
    · rintro (⟨x, rfl | hx, rfl⟩ | hS)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inr hS)

/-! ### Groups by type -/

theorem resource_bool (p : Policy) (req : Request) (es : Entities) :
    ∃ b, evaluate p.resourceScope.toExpr req es = .ok (.prim (.bool b)) := by
  obtain ⟨b, hb⟩ := scope_bool p.resourceScope.scope .resource req es ⟨req.resource, by simp [evaluate]⟩
  exact ⟨b, by cases hp : p.resourceScope; simp_all [ResourceScope.toExpr, ResourceScope.scope]⟩

/-- A boolean typed `false` is `false`. -/
theorem ff_false {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {x : Expr}
    (h : Merged.isFF (Merged.typeIn env x) = true)
    (hb : ∃ b, evaluate x req es = .ok (.prim (.bool b))) :
    evaluate x req es = .ok (.prim (.bool false)) := by
  obtain ⟨b, hb⟩ := hb
  cases b
  · exact hb
  · exact absurd hb (DecisionPath.ff_unsat henv h)

/-- A policy with a scope typed `false` is not satisfied and does not err: its
    status is `0`. -/
theorem stat_scopeFF {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {p : Policy} (h : scopeFF env p = true) :
    stat p.toExpr req es = 0 := by
  have hx : evaluate p.toExpr req es = .ok (.prim (.bool false)) := by
    rw [show p.toExpr = .and p.principalScope.toExpr (.and p.actionScope.toExpr
      (.and p.resourceScope.toExpr p.condition.toExpr)) from rfl]
    obtain ⟨bp, hp⟩ := principal_bool p req es
    obtain ⟨br, hr⟩ := resource_bool p req es
    have ha := actionScope_eval henv p.actionScope
    simp only [scopeFF, Bool.or_eq_true] at h
    rcases h with h | h
    · exact and_ff (ff_false henv h ⟨bp, hp⟩)
    · have hr' := ff_false henv h ⟨br, hr⟩
      cases bp
      · exact and_ff hp
      · refine and_tt hp ?_
        cases hb : actionHolds env.acts req.action p.actionScope
        · rw [hb] at ha; exact and_ff ha
        · rw [hb] at ha; exact and_tt ha (and_ff hr')
  simp [stat, hx]

/-- What a group makes of the items of its branch is the items it runs (`liveFor`). -/
theorem filterMap_liveRefine (keep : List Bool) (genvs : List TypeEnv) :
    ∀ L : List Item, (L.map (liveRefine keep genvs)).filterMap id = L.filter (liveFor genvs)
  | [] => rfl
  | it :: L => by
    cases h : liveFor genvs it <;> simp [liveRefine, h, filterMap_liveRefine keep genvs L]

/-- The blocks of `L`, indexed on the principal and the resource (`uid` nodes), add
    their slots, on a request of an environment: the blocks of the policies pinned
    to another UID are skipped, and their status is `0`. -/
theorem indexTree_run {req : Request} {es : Entities} {env : TypeEnv}
    {ps : List (Policy × Merged.MTypedExpr)} {blkIn : List EntityUID → Item → Code} {blk : Item → Code}
    (henv : InstanceOfWellFormedEnvironment req es env) (tenvs : List TypeEnv) :
    ∀ (vs : List Var), (∀ v ∈ vs, v = .principal ∨ v = .resource) → ∀ (L : List Item),
      (∀ it ∈ L, StoresTarget req es ps blk it) → (∀ it ∈ L, it ∈ index 0 ps) →
      ∀ (f : Frame) (S : Nat → Prop), Inv ps.length (target req es ps) f.res S →
        ∃ f', (lowerTree blkIn blk (indexTree (fun it : Item => it.2.1) tenvs vs L)).exec req es false f = .ok f' ∧
          f'.stack = f.stack ∧
          Inv ps.length (target req es ps) f'.res (fun j => (∃ it ∈ L, it.1 = j) ∨ S j)
  | [], _, L, hst, _, f, S, hinv => by
    rw [indexTree, lowerTree_leaf]
    exact blocks_run blk L hst f S hinv
  | v :: vs, hv, L, hst, hL, f, S, hinv => by
    have hv' : v = .principal ∨ v = .resource := hv v (by simp)
    have hvs : ∀ w ∈ vs, w = .principal ∨ w = .resource := fun w hw => hv w (by simp [hw])
    simp only [indexTree]
    split
    · generalize hL0 : L.filter (fun it => (pinOf v it.2.1).isNone) = L0
      have hm0 : ∀ it, it ∈ L0 ↔ it ∈ L ∧ (pinOf v it.2.1).isNone = true := fun it => by
        rw [← hL0, List.mem_filter]
      obtain ⟨f₁, h₁, hs₁, hinv₁⟩ := indexTree_run (blkIn := blkIn) henv tenvs vs hvs L0
        (fun it h => hst it ((hm0 it).1 h).1) (fun it h => hL it ((hm0 it).1 h).1) f S hinv
      obtain ⟨u, hu, -⟩ := entityVar_type henv (v := v) (by rcases hv' with rfl | rfl <;> simp)
      have hchain := uidChain_pinned_exec (req := req) (es := es) hu
        (fun it : Item => pinOf v it.2.1) L (fun l => seqs (l.map blk))
        (fun t f => by simp [seqs_nil_exec]) false f₁
      generalize hLu : L.filter (fun it => pinOf v it.2.1 == some u) = Lu at hchain
      have hmu : ∀ it, it ∈ Lu ↔ it ∈ L ∧ (pinOf v it.2.1 == some u) = true := fun it => by
        rw [← hLu, List.mem_filter]
      obtain ⟨f₂, h₂, hs₂, hinv₂⟩ := blocks_run blk Lu
        (fun it h => hst it ((hmu it).1 h).1) f₁ _ hinv₁
      let oth := L.filter fun it => (pinOf v it.2.1).isSome && pinOf v it.2.1 != some u
      have hz : ∀ it ∈ oth, target req es ps it.1 = 0 := by
        intro it h
        obtain ⟨hm, hn⟩ := List.mem_filter.1 h
        rw [(index_facts (hL it hm)).2]
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hn).1
        have hne : k ≠ u := by
          have := (Bool.and_eq_true_iff.1 hn).2
          simpa [hk] using this
        exact stat_pinned henv hv' hk hu hne
      refine ⟨f₂, ?_, hs₂.trans hs₁, inv_mono (inv_skips oth hz _ _ hinv₂) fun k => ?_⟩
      · have hconv : ((pinnedGroups (fun it : Item => pinOf v it.2.1) L).map
            fun g => (g.1, Tree.leaf tenvs g.2)).map (fun g => (g.1, lowerTree blkIn blk g.2)) =
            (pinnedGroups (fun it : Item => pinOf v it.2.1) L).map
              fun p => (p.1, seqs (p.2.map blk)) := by
          simp [List.map_map, Function.comp_def, lowerTree_leaf]
        rw [lowerTree_uid]
        simp only [Code.exec, h₁, hconv]
        rw [hchain]
        exact h₂
      · constructor
        · rintro (⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩ | hS)
          · exact .inl ⟨it, (List.mem_filter.1 hit).1, rfl⟩
          · exact .inl ⟨it, ((hmu it).1 hit).1, rfl⟩
          · exact .inl ⟨it, ((hm0 it).1 hit).1, rfl⟩
          · exact .inr hS
        · rintro (⟨it, hit, rfl⟩ | hS)
          · cases hp : pinOf v it.2.1 with
            | none =>
              exact .inr (.inr (.inl ⟨it, (hm0 it).2 ⟨hit, by simp [hp]⟩, rfl⟩))
            | some k =>
              by_cases hku : k = u
              · subst hku
                exact .inr (.inl ⟨it, (hmu it).2 ⟨hit, by simp [hp]⟩, rfl⟩)
              · exact .inl ⟨it, List.mem_filter.2 ⟨hit, by simp [hp, hku]⟩, rfl⟩
          · exact .inr (.inr (.inr hS))
    · exact indexTree_run (blkIn := blkIn) henv tenvs vs hvs L hst hL f S hinv

/-- The blocks of `L`, split by type (`typeIs` nodes), add their slots, on a request
    of an environment of `cenvs`: the blocks of the request's group run, and the
    others have status `0`. -/
theorem splitTree_run {req : Request} {es : Entities} {env : TypeEnv}
    {ps : List (Policy × Merged.MTypedExpr)} {blkIn : List EntityUID → Item → Code} {blk : Item → Code}
    (henv : InstanceOfWellFormedEnvironment req es env) :
    ∀ (vs : List Var), (∀ v ∈ vs, v ≠ .context) → ∀ (cenvs : List TypeEnv) (L : List Item),
      env ∈ cenvs → (∀ it ∈ L, StoresTarget req es ps blk it) → (∀ it ∈ L, it ∈ index 0 ps) →
      ∀ (f : Frame) (S : Nat → Prop), Inv ps.length (target req es ps) f.res S →
        ∃ f', (lowerTree blkIn blk (splitFull vs cenvs L)).exec req es false f = .ok f' ∧
          f'.stack = f.stack ∧
          Inv ps.length (target req es ps) f'.res (fun j => (∃ it ∈ L, it.1 = j) ∨ S j)
  | [], _, cenvs, L, _, hst, hL, f, S, hinv => by
    simp only [splitFull, splitTree]
    exact indexTree_run (blkIn := blkIn) henv cenvs pinVars pinVars_ok L hst hL f S hinv
  | v :: vs, hv, cenvs, L, hmem, hst, hL, f, S, hinv => by
    have hvs : ∀ w ∈ vs, w ≠ .context := fun w hw => hv w (by simp [hw])
    simp only [splitFull, splitTree]
    split
    · exact splitTree_run (blkIn := blkIn) henv vs hvs cenvs L hmem hst hL f S hinv
    split
    · obtain ⟨u, hu, hut⟩ := entityVar_type henv (hv v (by simp))
      obtain ⟨g, hg, hgt⟩ := groupsOf_cover (v := v) hmem
      rw [lowerTree_typeIs]
      simp only [List.map_map, Function.comp_def, filterMap_liveRefine]
      obtain ⟨e, he, het, hx⟩ := typeChain_exec (es := es) hu
        ((groupsOf v cenvs).map
          fun g => (g.1, lowerTree blkIn blk (splitFull vs g.2 (L.filter (liveFor g.2)))))
        ⟨(g.1, lowerTree blkIn blk (splitFull vs g.2 (L.filter (liveFor g.2)))),
          List.mem_map.2 ⟨g, hg, rfl⟩, by show g.1 = u.ty; rw [hgt, hut]⟩
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 he
      rw [hx]
      have hin : env ∈ g'.2 := by
        rw [mem_groupsOf hg']
        have het' : g'.1 = u.ty := het
        exact List.mem_filter.2 ⟨hmem, by simp [het', hut]⟩
      let L' := L.filter (liveFor g'.2)
      obtain ⟨f₁, h₁, hs₁, hinv₁⟩ := splitTree_run (blkIn := blkIn) henv vs hvs g'.2 L' hin
        (fun it h => hst it (List.mem_filter.1 h).1) (fun it h => hL it (List.mem_filter.1 h).1)
        f S hinv
      let other := L.filter fun it => !liveFor g'.2 it
      have hz : ∀ it ∈ other, target req es ps it.1 = 0 := by
        intro it h
        obtain ⟨hm, hn⟩ := List.mem_filter.1 h
        rw [(index_facts (hL it hm)).2]
        simp only [liveFor, Bool.not_not, List.all_eq_true] at hn
        exact stat_scopeFF henv (hn env hin)
      refine ⟨f₁, h₁, hs₁, inv_mono (inv_skips other hz _ _ hinv₁) fun k => ?_⟩
      constructor
      · rintro (⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩ | hS)
        · exact .inl ⟨it, (List.mem_filter.1 hit).1, rfl⟩
        · exact .inl ⟨it, (List.mem_filter.1 hit).1, rfl⟩
        · exact .inr hS
      · rintro (⟨it, hit, rfl⟩ | hS)
        · cases hc : liveFor g'.2 it
          · exact .inl ⟨it, List.mem_filter.2 ⟨hit, by simp [hc]⟩, rfl⟩
          · exact .inr (.inl ⟨it, List.mem_filter.2 ⟨hit, hc⟩, rfl⟩)
        · exact .inr (.inr hS)
    · exact splitTree_run (blkIn := blkIn) henv vs hvs cenvs L hmem hst hL f S hinv

/-- The dispatch of `L` over the classes of actions: the policies that may hold
    for the request's action run, and the others are not satisfied. -/
theorem dispatch_full {envs : List TypeEnv} {env : TypeEnv} {req : Request} {es : Entities}
    {ps : List (Policy × Merged.MTypedExpr)} (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env)
    (hok : ∀ it ∈ index 0 ps, ItemOK req es it)
    (hsafe : ∀ it ∈ index 0 ps, ItemSafe envs req es it) (blkIn : List EntityUID → Item → Code)
    (hblk : ∀ us, req.action ∈ us → ∀ it ∈ index 0 ps, StoresTarget req es ps (blkIn us) it)
    (L : List Item) (hL : ∀ it ∈ L, it ∈ index 0 ps)
    (f : Frame) (S : Nat → Prop) (hinv : Inv ps.length (target req es ps) f.res S) :
    ∃ f', (lowerTree blkIn fullBlock (dispatchTree envs L)).exec req es false f = .ok f' ∧
      f'.stack = f.stack ∧
      Inv ps.length (target req es ps) f'.res (fun j => (∃ it ∈ L, it.1 = j) ∨ S j) := by
  unfold dispatchTree
  split
  · rw [lowerTree_leaf]
    exact blocks_full hok hsafe L hL f S hinv
  · generalize hcs : actionClasses envs L = cs
    -- the request's action is in a class
    have hact : req.action ∈ envActions envs := by
      simp only [envActions, List.mem_eraseDups, List.mem_map]
      exact ⟨env, hmem, henv.2.1.2.1.symm⟩
    obtain ⟨g, hg, hu⟩ := groupByKey_cover (fun a => (L.filter (mayHold envs a)).map (·.1)) hact
    have hg' := (largestLast_perm (fun g : List Nat × List EntityUID => g.2.length) _).mem_iff.2 hg
    have hus : g.2 ∈ cs := by
      rw [← hcs]; exact List.mem_map.2 ⟨g, hg', rfl⟩
    rw [lowerTree_action, List.map_map]
    simp only [Function.comp_def]
    obtain ⟨b, hb, hbu, hx⟩ := dispatchIn_exec (req := req) (es := es)
      (cs.map fun us => (us, lowerTree blkIn (blkIn us) (classTree envs us L)))
      ⟨_, List.mem_map.2 ⟨g.2, hus, rfl⟩, hu⟩
    obtain ⟨us, -, rfl⟩ := List.mem_map.1 hb
    simp only at hbu hx
    rw [hx]
    unfold classTree
    have hlive : ∀ it ∈ liveIn envs us L, it ∈ index 0 ps := fun it h => hL it (List.mem_filter.1 h).1
    obtain ⟨f₁, h₁, hs₁, hinv₁⟩ := splitTree_run (blkIn := blkIn) (blk := blkIn us) henv IR.splitVars DecisionPath.splitVars_ne
      (IR.envsOf envs us) (liveIn envs us L) (DecisionPath.mem_envsOf henv hmem hbu)
      (fun it h => hblk us hbu it (hlive it h)) hlive f S hinv
    let other := L.filter fun it => !(us.any (mayHold envs · it))
    have hz : ∀ it ∈ other, target req es ps it.1 = 0 := by
      intro it h
      obtain ⟨hm, hn⟩ := List.mem_filter.1 h
      rw [(index_facts (hL it hm)).2]
      apply stat_not_mayHold hmem henv
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at hn
      simpa using hn _ hbu
    refine ⟨f₁, h₁, hs₁, inv_mono (inv_skips other hz _ _ hinv₁) fun k => ?_⟩
    constructor
    · rintro (⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩ | hS)
      · exact .inl ⟨it, (List.mem_filter.1 hit).1, rfl⟩
      · exact .inl ⟨it, (List.mem_filter.1 hit).1, rfl⟩
      · exact .inr hS
    · rintro (⟨it, hit, rfl⟩ | hS)
      · cases hc : us.any (mayHold envs · it)
        · exact .inl ⟨it, List.mem_filter.2 ⟨hit, by simp [hc]⟩, rfl⟩
        · exact .inr (.inl ⟨it, List.mem_filter.2 ⟨hit, hc⟩, rfl⟩)
      · exact .inr (.inr hS)

/-- The block of an item in the class of the request's action stores its target. If
    the dispatch decided the action scope, the scope holds for the request's action,
    which is what `needsHandler_bool` needs for the decision `needsHandler true`. -/
theorem classBlock_stores {envs : List TypeEnv} {env : TypeEnv} {req : Request} {es : Entities}
    {ps : List (Policy × Merged.MTypedExpr)} (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env)
    (hok : ∀ it ∈ index 0 ps, ItemOK req es it)
    (hsafe : ∀ it ∈ index 0 ps, ItemSafe envs req es it)
    {us : List EntityUID} (hu : req.action ∈ us) {it : Item} (hit : it ∈ index 0 ps) :
    StoresTarget req es ps (classBlock envs us) it := by
  have hdef := fullBlock_stores hit (hok it hit) (hsafe it hit)
  by_cases hall : (us.all fun x => mustHold envs x it) = true
  · have hreq : req.action = env.reqty.action := henv.2.1.2.1
    have hh : actionHolds env.acts req.action it.2.1.actionScope = true := by
      have := (List.all_eq_true.1 hall) req.action hu
      simp only [mustHold, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
      have := this env hmem
      simpa [hreq] using this
    have hact : evaluate it.2.1.actionScope.toExpr req es = .ok (.prim (.bool true)) := by
      rw [actionScope_eval henv, hh]
    obtain ⟨hlt, ht⟩ := index_facts (req := req) (es := es) hit
    refine ⟨hlt, fun f hk hz => ?_⟩
    have hc : classBlock envs us it = block true it (classTyping envs us it.2.2) := by
      simp [classBlock, hall]
    rw [ht] at hz
    obtain ⟨err, he⟩ := block_exec (decided := true) (it := it) (m := classTyping envs us it.2.2)
      (hok it hit) (fun hs => noHandler_bool (fun _ => hact) ((hsafe it hit).cls us hu) hs)
      ((hsafe it hit).validCls us hu) f hk hz
    exact ⟨err, by rw [hc, he, ht]⟩
  · have : classBlock envs us it = fullBlock it := by simp [classBlock, hall]
    exact ⟨hdef.1, fun f hk hz => by rw [this]; exact hdef.2 f hk hz⟩

/-- The full code halts with the statuses of the policies, in every mode, on a
    request of an environment of `envs`. The policies that the path drops
    (`falseEverywhere`) have status `0` (`hdrop`), which their slots start with. -/
theorem codeOf_exec {envs : List TypeEnv} (mode : Mode) {env : TypeEnv} {req : Request}
    {es : Entities} {ps : List (Policy × Merged.MTypedExpr)} (hmem : env ∈ envs)
    (henv : InstanceOfWellFormedEnvironment req es env)
    (hok : ∀ it ∈ index 0 ps, ItemOK req es it)
    (hsafe : ∀ it ∈ index 0 ps, ItemSafe envs req es it)
    (hdrop : ∀ it ∈ index 0 ps, falseEverywhere it = true → stat it.2.1.toExpr req es = 0) :
    (codeOf envs mode ps).exec req es false (Frame.init ps.length) =
      .error (.halt (ps.map fun pm => stat pm.1.toExpr req es).toArray) := by
  have hinv0 := inv_init ps.length (target req es ps)
  have hz : ∀ it ∈ (index 0 ps).filter falseEverywhere, target req es ps it.1 = 0 := by
    intro it h
    obtain ⟨hm, hf⟩ := List.mem_filter.1 h
    rw [(index_facts hm).2]
    exact hdrop it hm hf
  cases mode with
  | plain =>
    obtain ⟨f', h₁, -, hinv⟩ := blocks_full hok hsafe ((index 0 ps).filter (!falseEverywhere ·))
      (fun _ h => (List.mem_filter.1 h).1) (Frame.init ps.length) _ hinv0
    have hinv' := inv_skips _ hz _ _ hinv
    simp only [codeOf, arrange, schedule_id, fullTree, lowerTree_leaf, Code.exec, h₁]
    rw [inv_done hinv' fun k hk => ?_]
    obtain ⟨it, hit, rfl⟩ := index_cover hk
    cases hf : falseEverywhere it
    · exact Or.inr (Or.inl ⟨it, List.mem_filter.2 ⟨hit, by simp [hf]⟩, rfl⟩)
    · exact Or.inl ⟨it, List.mem_filter.2 ⟨hit, hf⟩, rfl⟩
  | dispatch =>
    obtain ⟨f₁, h₁, -, hinv₁⟩ := dispatch_full hmem henv hok hsafe (classBlock envs)
      (fun us hu it hit => classBlock_stores hmem henv hok hsafe hu hit)
      (((index 0 ps).filter (!falseEverywhere ·)).filter (!anyAction ·.2.1))
      (fun _ h => (List.mem_filter.1 (List.mem_filter.1 h).1).1) (Frame.init ps.length) _ hinv0
    obtain ⟨f₂, h₂, -, hinv₂⟩ := indexTree_run (blkIn := classBlock envs) henv envs pinVars pinVars_ok
      (((index 0 ps).filter (!falseEverywhere ·)).filter (anyAction ·.2.1))
      (fun it h => fullBlock_stores (List.mem_filter.1 (List.mem_filter.1 h).1).1
        (hok it (List.mem_filter.1 (List.mem_filter.1 h).1).1)
        (hsafe it (List.mem_filter.1 (List.mem_filter.1 h).1).1))
      (fun _ h => (List.mem_filter.1 (List.mem_filter.1 h).1).1) f₁ _ hinv₁
    have hinv' := inv_skips _ hz _ _ hinv₂
    simp only [codeOf, arrange, schedule_id, fullTree, lowerTree_seq, Code.exec, h₁, h₂]
    rw [inv_done hinv' fun k hk => ?_]
    obtain ⟨it, hit, rfl⟩ := index_cover hk
    cases hf : falseEverywhere it
    · have hlv : it ∈ (index 0 ps).filter (!falseEverywhere ·) :=
        List.mem_filter.2 ⟨hit, by simp [hf]⟩
      cases hk : anyAction it.2.1
      · exact Or.inr (Or.inr (Or.inl ⟨it, List.mem_filter.2 ⟨hlv, by simp [hk]⟩, rfl⟩))
      · exact Or.inr (Or.inl ⟨it, List.mem_filter.2 ⟨hlv, hk⟩, rfl⟩)
    · exact Or.inl ⟨it, List.mem_filter.2 ⟨hit, hf⟩, rfl⟩

end Cedarc.FullPath
