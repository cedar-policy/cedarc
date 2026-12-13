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
  CedarcSpec.Thm.Pass.Decision — the decision-only program
  (`Exec/DecisionPath.lean`) computes Cedar's decision.

  `codeOf_exec`: for a request of an environment `env ∈ envs`, the program
  `codeOf envs (ps.zip ms)`, where `ms` are the merged typings of `ps` over `envs`
  (`mergedIn`), from the initial frame with one slot, halts with slot `0`
  equal to `1` exactly when `isAuthorized` allows; `codeOf_leaves`: the
  expressions it runs on such a request are compiled correctly (`LeavesOK`);
  `codeOf_ok` gives both, and that the leaves compile (`LeavesCompile`).

  The tree-level facts (leaf, index on UIDs, split on types, dispatch on classes of
  actions) are in `Thm/Pass/DecisionTree.lean`, for any items: the meaning of the tree
  without early exit is Cedar's decision (`Decides`, `decisionTree_decides` here), and
  its code, with the early exit, computes it (`Sound`, `decisionTree_ok`). Here the items are those
  of `Exec/DecisionPath.lean`: `Over ps envs L` says that `L` has, for each policy of `ps`, an
  item with the policy's typing over `envs`, or the policy is never satisfied on a
  request of `envs`; `over_faithful` says such items run as `ps` does there, and
  `over_restrict` that restricting them to some of the environments gives items that
  are again such items. The facts it rests on, all from Cedar's `type_of_is_sound`:

  * a policy typed `false` in `env` is not satisfied (`ff_unsat`), and one the typing
    decides `true` by a safe typing is (`bool_value`);
  * an expression typed as a boolean evaluates to a boolean or to an error
    other than `typeError` (`bool_facts`), and to a boolean if the typing is also
    safe (no error handler is needed).

  Not a `module`: Cedar's typing theorems are in non-module files.
-/
import CedarcSpec.Exec.DecisionPath
import CedarcSpec.Thm.Pass.Blocks
import CedarcSpec.Thm.Pass.Peel
import CedarcSpec.Thm.Pass.Pinned
import CedarcSpec.Thm.Pass.DecisionTree
import CedarcSpec.Thm.Pass.Factor
import CedarcSpec.Thm.Pass.Simplify
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.Thm.Compiler.CompileCorrect
import CedarcSpec.Thm.Compiler.Safe
import CedarcSpec.Thm.Compiler.SafeGuard
import CedarcSpec.Thm.Compilation.CompileTotal
import CedarcSpec.Thm.Authorization.PolicyP
import Cedar.Thm.Validation.Validator
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.List.Lemmas

open Cedarx

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarc.IR Cedarx.InstrSem Cedarc.Compiler Cedarc.Pass
open Cedarc.Merged (typeIn isFF isBool)

/-! ### Typing -/

theorem typeIn_some {env : TypeEnv} {x : Expr} {ty : CedarType} (h : typeIn env x = some ty) :
    ∃ tx c, typeOf (Merged.subst env x) ∅ env = .ok (tx, c) ∧ tx.typeOf = ty := by
  rw [Cedarc.Proof.Merged.typeIn_eq] at h
  split at h
  · rename_i tx c hty; cases h; exact ⟨tx, c, hty, rfl⟩
  · cases h

theorem typeIn_sound {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {x : Expr} {ty : CedarType}
    (h : typeIn env x = some ty) : ∃ v, EvaluatesTo x req es v ∧ InstanceOfType env v ty := by
  obtain ⟨tx, c, hty, rfl⟩ := typeIn_some h
  have ⟨_, v, h₄, h₅⟩ := type_of_is_sound (empty_capabilities_invariant req es) henv hty
  refine ⟨v, ?_, h₅⟩
  rw [← substitute_action_preserves_evaluates_to, action_matches_env henv]
  exact h₄

theorem isFF_some {t : Option CedarType} (h : isFF t = true) : t = some (.bool .ff) := by
  revert h; unfold isFF; split <;> simp_all

theorem isBool_some {t : Option CedarType} (h : isBool t = true) :
    ∃ ty, t = some ty ∧ (ty ⊑ .bool .anyBool) = true := by
  revert h; unfold isBool; split <;> simp_all

/-- A policy typed `false` is not satisfied. -/
theorem ff_unsat {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {x : Expr}
    (h : isFF (typeIn env x) = true) : evaluate x req es ≠ .ok (.prim (.bool true)) := by
  obtain ⟨v, hv, hi⟩ := typeIn_sound henv (isFF_some h)
  have := instance_of_ff_is_false hi
  subst this
  intro hx
  unfold EvaluatesTo at hv
  rcases hv with h | h | h | h <;> rw [hx] at h <;> cases h

/-- An expression typed as a boolean evaluates to a boolean or to one of the
    errors the typing allows. -/
theorem bool_facts {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) {x : Expr}
    (h : isBool (typeIn env x) = true) :
    (∀ v, evaluate x req es = .ok v → ∃ b, v = .prim (.bool b)) ∧
    (∀ e, evaluate x req es = .error e → Bad e) := by
  obtain ⟨ty, hty, hsub⟩ := isBool_some h
  obtain ⟨v, hv, hi⟩ := typeIn_sound henv hty
  obtain ⟨b, rfl⟩ := instance_of_type_bool_is_bool v ty hi hsub
  unfold EvaluatesTo at hv
  refine ⟨fun w hw => ?_, fun e he => ?_⟩
  · rcases hv with h | h | h | h <;> rw [hw] at h <;> cases h; exact ⟨b, rfl⟩
  · rcases hv with h | h | h | h <;> rw [he] at h <;> cases h <;> simp [Bad]


/-! ### The items of a policy set -/

/-- The typing of the policy `p` over the environments `envs`: what `mergedIn` returns. -/
def typedOver (envs : List TypeEnv) (p : Policy) : Merged.MTypedExpr :=
  Merged.merge p.toExpr (envs.map fun env => Merged.atype env p.toExpr ∅)

/-- The item has the typing of its policy over `envs`. -/
def Typed (envs : List TypeEnv) (it : Item) : Prop := it.2.2 = typedOver envs it.2.1

/-- No request of the environments `envs` satisfies `p`. -/
def Unsat (envs : List TypeEnv) (p : Policy) : Prop :=
  ∀ {req : Request} {es : Entities} {env : TypeEnv},
    InstanceOfWellFormedEnvironment req es env → env ∈ envs → ¬ PSat req es p

/-- The typing of the policy in `env` is an annotation of the item's typing. -/
theorem ann_mem {envs : List TypeEnv} {env : TypeEnv} (hmem : env ∈ envs) {it : Item}
    (h : Typed envs it) :
    Merged.slimAnn (some (typeOf (Merged.subst env it.2.1.toExpr) ∅ env)) ∈ it.2.2.anns := by
  unfold Typed typedOver at h
  rw [h]
  exact Cedarc.Proof.Merged.sann_mem_merge (List.mem_map.2 ⟨env, hmem, rfl⟩)
    (Cedarc.Proof.Merged.atype_ann _ _ _)

/-- What the block of an item needs of it, on a request of an environment where the
    policy is typed as a boolean. -/
theorem item_ok {envs : List TypeEnv} {env : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) {it : Item}
    (hT : Typed envs it) (hb : isBool (typeIn env it.2.1.toExpr) = true) :
    (∀ v, evaluate it.2.1.toExpr req es = .ok v → ∃ b, v = .prim (.bool b)) ∧
    (∀ e, evaluate it.2.1.toExpr req es = .error e → Bad e) ∧
    (safeItem it = true → NoErr req es it.2.1.toExpr) ∧
    (stops it = true → PSat req es it.2.1) := by
  obtain ⟨h1, h2⟩ := bool_facts henv hb
  obtain ⟨ty, hty, -⟩ := isBool_some hb
  obtain ⟨tx, c, htyp, -⟩ := typeIn_some hty
  have hann := ann_mem hmem hT
  rw [htyp] at hann
  refine ⟨h1, h2, fun hs => ?_, fun hs => ?_⟩
  · have := List.all_eq_true.1 hs _ hann
    rw [Cedarc.Proof.Merged.annSafe_ok] at this
    exact safeTC_noErr_of_typeOf henv (empty_capabilities_invariant req es) htyp this
  · have h := List.all_eq_true.1 hs _ hann
    rw [Cedarc.Proof.Merged.annIs_slimAnn] at h
    simp only [Cedarc.Proof.Merged.annIsR, Bool.and_eq_true] at h
    have htype : tx.typeOf = .bool (if true then .tt else .ff) := by
      have h2 := h.2
      split at h2 <;> simp_all
    exact bool_value henv (empty_capabilities_invariant req es) htyp htype h.1

/-- An item typed `false` in every environment of its typing is not satisfied there. -/
theorem dropped_unsat {envs : List TypeEnv} {it : Item} (hT : Typed envs it)
    (hd : dropped it = true) : Unsat envs it.2.1 := by
  intro req es env henv hmem
  have hann := List.all_eq_true.1 hd _ (ann_mem hmem hT)
  rw [Cedarc.Proof.Merged.annFF_slimAnn] at hann
  cases hr : typeOf (Merged.subst env it.2.1.toExpr) ∅ env with
  | error e => rw [hr] at hann; simp [Cedarc.Proof.Merged.annFFR] at hann
  | ok r =>
    obtain ⟨tx, c⟩ := r
    rw [hr] at hann
    simp only [Cedarc.Proof.Merged.annFFR] at hann
    have hff : isFF (typeIn env it.2.1.toExpr) = true := by
      rw [Cedarc.Proof.Merged.typeIn_eq]
      rw [hr]
      simp only [isFF]
      split at hann <;> simp_all
    exact ff_unsat henv hff

/-! ### Blocks -/

theorem stop_exec {req : Request} {es : Entities} {t : Bool} (allow : Bool) (f : Frame)
    (h0 : 0 < f.res.size) :
    (stop allow).exec req es t f = .error (.halt (stopRes allow f.res)) := by
  cases allow <;> simp [stop, Code.exec, Frame.push, stopRes, h0]

/-- The block of an item ends the run with its decision when its policy is satisfied,
    and otherwise leaves the stack and the slots. -/
theorem block_exec {req : Request} {es : Entities} {it : Item}
    (hv : ∀ v, evaluate it.2.1.toExpr req es = .ok v → ∃ b, v = .prim (.bool b))
    (he : ∀ e, evaluate it.2.1.toExpr req es = .error e → Bad e)
    (hsafe : safeItem it = true → NoErr req es it.2.1.toExpr)
    (hstop : stops it = true → PSat req es it.2.1)
    (hval : Valid req es it.2.1.toExpr it.2.2)
    (f : Frame) (h0 : 0 < f.res.size) :
    (PSat req es it.2.1 → (block it).exec req es false f =
      .error (.halt (stopRes (allowOf it) f.res))) ∧
    (¬ PSat req es it.2.1 → ∃ err, (block it).exec req es false f =
      .ok { stack := f.stack, res := f.res, err }) := by
  have hu := hval.untyped
  unfold block
  split
  · rename_i ht
    exact ⟨fun _ => stop_exec _ f h0, fun h => absurd (hstop ht) h⟩
  split
  · rename_i _ hs
    have hb : ∃ b, evaluate it.2.1.toExpr req es = .ok (.prim (.bool b)) := by
      cases hx : evaluate it.2.1.toExpr req es with
      | ok v => obtain ⟨b, rfl⟩ := hv v hx; exact ⟨b, rfl⟩
      | error e => exact absurd (he e hx) (hsafe hs e hx)
    obtain ⟨b, hx⟩ := hb
    cases b
    · refine ⟨fun h => by simp [PSat, hx] at h, fun _ => ⟨f.err, ?_⟩⟩
      simp [Code.exec, hx, Frame.push, erase, hu]
    · refine ⟨fun _ => ?_, fun h => absurd hx h⟩
      simp only [Code.exec, hx, hu, Frame.push, erase]
      exact stop_exec _ _ h0
  · have htail : (PSat req es it.2.1 → (handledStop (allowOf it) it.2.2).exec req es false f =
        .error (.halt (stopRes (allowOf it) f.res))) ∧
        (¬ PSat req es it.2.1 → ∃ err, (handledStop (allowOf it) it.2.2).exec req es false f =
          .ok { stack := f.stack, res := f.res, err }) := by
      simp only [handledStop, Code.exec, hu, Bool.false_eq_true, ↓reduceIte]
      cases hx : evaluate it.2.1.toExpr req es with
      | ok v =>
        obtain ⟨b, rfl⟩ := hv v hx
        cases b
        · refine ⟨fun h => by simp [PSat, hx] at h, fun _ => ⟨f.err, ?_⟩⟩
          simp [Frame.push, erase]
        · refine ⟨fun _ => ?_, fun h => absurd hx h⟩
          simp only [Frame.push, erase]
          rw [stop_exec _ _ h0]
      | error e =>
        have hne := he e hx
        refine ⟨fun h => by simp [PSat, hx] at h, fun _ => ⟨errStatus e, ?_⟩⟩
        rcases hne with rfl | rfl | rfl <;> simp_all
    have hok : OkE req es it.2.1.toExpr :=
      ⟨hv, fun e h => by rcases he e h with rfl | rfl | rfl <;> decide⟩
    rcases peel_exec (tail := handledStop (allowOf it)) (req := req) (es := es)
      (fun ml mr a f hl hl' => by
        simp [handledStop, Code.exec, Merged.MTypedExpr.untyped, eval_and_of_true hl hl'])
      it.2.1.toExpr it.2.2 f hval hok with h | ⟨h1, h2⟩
    · rw [h]; exact htail
    · exact ⟨fun hp => by simp [PSat, h1] at hp, fun _ => ⟨f.err, h2⟩⟩

theorem leaves_seqs {E : Env} : ∀ (cs : List Code), (∀ c ∈ cs, LeavesOK E c) → LeavesOK E (seqs cs)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (by simp), leaves_seqs cs (fun x hx => h x (by simp [hx]))⟩

theorem leaves_stop {E : Env} (allow : Bool) : LeavesOK E (stop allow) := by
  cases allow <;> simp [stop, LeavesOK]

theorem leaves_handledStop {E : Env} (allow : Bool) {m : Merged.MTypedExpr}
    (h : LeafOK E m.untyped m) : LeavesOK E (handledStop allow m) := by
  unfold handledStop
  exact ⟨⟨h, leaves_stop _, trivial⟩, trivial⟩

theorem leaves_block {E : Env} {it : Item} (hin : InputsCanonical E.req E.es)
    (h : Valid E.req E.es it.2.1.toExpr it.2.2) :
    LeavesOK E (block it) := by
  unfold block
  split
  · exact leaves_stop _
  · split
    · exact ⟨h.leafOK hin, leaves_stop _, trivial⟩
    · exact peel_leaves hin (tail := handledStop (allowOf it))
        (fun x m hv => leaves_handledStop _ (hv.leafOK hin)) _ _ h

/-- The typing of a policy over `envs` is valid for a request of an environment of `envs` where
    the policy is typed as a boolean. -/
theorem valid_typed {envs : List TypeEnv} {env : TypeEnv} {x : Expr} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es env)
    (hmem : env ∈ envs) (hb : isBool (typeIn env x) = true) :
    Valid req es x (Merged.merge x (envs.map fun env => Merged.atype env x ∅)) := by
  obtain ⟨ty, hty, -⟩ := isBool_some hb
  obtain ⟨tx, c', htyp, -⟩ := typeIn_some hty
  obtain ⟨k, hk⟩ : ∃ k, (envs.map fun env => Merged.atype env x ∅)[k]? = some (Merged.atype env x ∅) := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hmem
    exact ⟨k, by rw [List.getElem?_map, hk]; rfl⟩
  exact ⟨env, _, k, ∅, c', tx, henv, hk, htyp, empty_capabilities_invariant req es, rfl⟩

theorem compiles_stop (allow : Bool) : LeavesCompile (stop allow) := by
  cases allow <;> simp [stop, LeavesCompile]

theorem compiles_handledStop (allow : Bool) {x : Expr} {m : Merged.MTypedExpr} (h : Compilable x m) :
    LeavesCompile (handledStop allow m) := by
  unfold handledStop
  exact ⟨⟨h.total, compiles_stop _, trivial⟩, trivial⟩

theorem compiles_block {it : Item} (h : Compilable it.2.1.toExpr it.2.2) :
    LeavesCompile (block it) := by
  unfold block
  split
  · exact compiles_stop _
  · split
    · exact ⟨h.total, compiles_stop _, trivial⟩
    · exact peel_compiles (tail := handledStop (allowOf it))
        (fun x m hm => compiles_handledStop _ hm) _ _ h

/-! ### Items over some environments -/

/-- `L` has, for each policy of `ps`, an item with its typing over `envs`, or the policy
    is not satisfied by any request of `envs`; and every policy is typed as a boolean in
    every environment of `envs`. -/
structure Over (ps : Policies) (envs : List TypeEnv) (L : List Item) : Prop where
  bool : ∀ p ∈ ps, ∀ env ∈ envs, isBool (typeIn env p.toExpr) = true
  typed : ∀ it ∈ L, it.2.1 ∈ ps ∧ Typed envs it
  cover : ∀ p ∈ ps, (∃ it ∈ L, it.2.1 = p) ∨ Unsat envs p

/-- What the items of an environment's group are for the policies. -/
def bOps : Ops Item where
  pol := fun it => it.2.1
  allow := allowOf
  stp := stops
  code := block
  sat := fun req es it => PSat req es it.2.1

/-- Items over `envs` are sane on the requests of `envs`: each runs as its policy does. -/
theorem over_sane {ps : Policies} {envs : List TypeEnv} {L : List Item}
    (h : Over ps envs L) : Sane bOps envs L := by
  refine ⟨fun {req es env} henv hmem it hit f h0 => ?_, fun {req es env} henv hmem it hit => ?_,
    fun {req es env} henv hmem it hit hs => ?_, fun {E env} henv hin hmem it hit => ?_,
    fun it hit => ?_⟩
  · obtain ⟨hp, hT⟩ := h.typed it hit
    obtain ⟨h1, h2, h3, h4⟩ := item_ok henv hmem hT (h.bool _ hp env hmem)
    exact block_exec h1 h2 h3 h4 (by rw [hT]; exact valid_typed henv hmem (h.bool _ hp env hmem)) f h0
  · obtain ⟨hp, hT⟩ := h.typed it hit
    intro v hv k u hpin hu hs
    have hpin' : pinOf v it.2.1 = some k := hpin
    by_contra hne
    have := eval_pinned_false henv hv hpin' hu hne
    have h2 : PSat req es it.2.1 := hs
    simp only [PSat] at h2
    rw [this] at h2
    simp at h2
  · obtain ⟨hp, hT⟩ := h.typed it hit
    exact (item_ok henv hmem hT (h.bool _ hp env hmem)).2.2.2 hs
  · obtain ⟨hp, hT⟩ := h.typed it hit
    refine leaves_block hin ?_
    show Valid E.req E.es it.2.1.toExpr it.2.2
    rw [hT]
    exact valid_typed henv hmem (h.bool _ hp env hmem)
  · obtain ⟨hp, hT⟩ := h.typed it hit
    show LeavesCompile (block it)
    apply compiles_block
    rw [hT]
    refine compilable_typed (x := it.2.1.toExpr) (envs := envs)
      (fun env henv => ?_)
    obtain ⟨ty, hty, -⟩ := isBool_some (h.bool _ hp env henv)
    obtain ⟨tx, c, htyp, -⟩ := typeIn_some hty
    exact ⟨_, htyp⟩

/-- Items over `envs` run, on the requests of `envs`, as the policies do. -/
theorem over_faithful {ps : Policies} {envs : List TypeEnv} {L : List Item}
    (h : Over ps envs L) : Faithful bOps ps envs L where
  toSane := over_sane h
  iff {req es env} henv hmem a := by
    constructor
    · rintro ⟨it, hit, ha, hs⟩
      refine ⟨it.2.1, (h.typed it hit).1, ?_, hs⟩
      rw [← ha]; rfl
    · rintro ⟨p, hp, ha, hs⟩
      rcases h.cover p hp with ⟨it, hit, rfl⟩ | hu
      · exact ⟨it, hit, ha, hs⟩
      · exact absurd hs (hu henv hmem)

theorem restrict_anns (keep : List Bool) (m : Merged.MTypedExpr) :
    (Merged.restrict keep m).anns = Merged.pick keep m.anns := by
  cases m <;> rfl

/-- The items over some of the environments (`restrictItem`) are items over those. -/
theorem restrictItem_spec {envs : List TypeEnv} (k : TypeEnv → Bool) {it : Item}
    (hT : Typed envs it) :
    (restrictItem (envs.map k) it = none → Unsat (envs.filter k) it.2.1) ∧
    (∀ it', restrictItem (envs.map k) it = some it' → it'.2.1 = it.2.1 ∧ Typed (envs.filter k) it') := by
  have hty : Merged.restrict (envs.map k) it.2.2 = typedOver (envs.filter k) it.2.1 := by
    rw [hT]
    exact Cedarc.Proof.Merged.restrict_merge_filter envs k _ _
  unfold restrictItem
  constructor
  · intro h
    split at h
    · rename_i hd
      refine dropped_unsat (it := (it.1, it.2.1, Merged.restrict (envs.map k) it.2.2)) hty ?_
      simpa [dropped, restrict_anns] using hd
    · cases h
  · intro it' h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, hty⟩

theorem over_restrict {ps : Policies} {envs : List TypeEnv} {L : List Item} (k : TypeEnv → Bool)
    (h : Over ps envs L) :
    Over ps (envs.filter k) ((L.map (restrictItem (envs.map k))).filterMap id) := by
  refine ⟨fun p hp env he => h.bool p hp env (List.mem_filter.1 he).1, fun it' hit' => ?_,
    fun p hp => ?_⟩
  · obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hit'
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ho
    obtain ⟨hp, hT⟩ := h.typed it hit
    obtain ⟨h1, h2⟩ := (restrictItem_spec k hT).2 it' hoe
    exact ⟨h1 ▸ hp, h2⟩
  · rcases h.cover p hp with ⟨it, hit, rfl⟩ | hu
    · obtain ⟨-, hT⟩ := h.typed it hit
      cases hr : restrictItem (envs.map k) it with
      | none => exact .inr ((restrictItem_spec k hT).1 hr)
      | some it' =>
        left
        refine ⟨it', List.mem_filterMap.2 ⟨some it', List.mem_map.2 ⟨it, hit, hr⟩, rfl⟩, ?_⟩
        exact ((restrictItem_spec k hT).2 it' hr).1
    · exact .inr fun {req es env} henv hmem => hu henv (List.mem_filter.1 hmem).1

theorem splitVars_ne : ∀ v ∈ splitVars, v ≠ .context := by decide

/-- Items over `envs` in another order are items over `envs`. -/
theorem over_perm {ps : Policies} {envs : List TypeEnv} {L L' : List Item}
    (hp : L'.Perm L) (h : Over ps envs L) : Over ps envs L' :=
  ⟨h.bool, fun it hit => h.typed it (hp.mem_iff.1 hit), fun p hp' => by
    rcases h.cover p hp' with ⟨it, hit, e⟩ | hu
    · exact .inl ⟨it, hp.mem_iff.2 hit, e⟩
    · exact .inr hu⟩

theorem sortByCost_perm (L : List Item) : (sortByCost L).Perm L := List.mergeSort_perm _ _

/-- A split branch over items over `envs` is sound over `envs`: its meaning is Cedar's
    decision (`Decides`), and its code halts with it. -/
theorem splitBranch_ok {ps : Policies} {envs : List TypeEnv} {L : List Item}
    (h : Over ps envs L) :
    Sound bOps ps envs (fun _ => block) (splitBranch splitVars envs L) :=
  splitTree_ok bOps (cI := fun _ => block) (Over ps)
    (fun envs L hR => branchTree_ok bOps (over_faithful (over_perm (sortByCost_perm L) hR)))
    (fun v envs L g hg hR => by
      rw [mem_groupsOf hg]
      exact over_restrict (fun env => varType v env == g.1) hR)
    splitVars splitVars_ne envs L h

/-! ### The classes of actions -/

/-- A request's environment is an environment of the class it takes. -/
theorem mem_envsOf {envs : List TypeEnv} {us : List EntityUID} {req : Request} {es : Entities}
    {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs)
    (hu : req.action ∈ us) : env ∈ envsOf envs us :=
  List.mem_filter.2 ⟨hmem, List.contains_iff_mem.2 (action_matches_env henv ▸ hu)⟩

theorem mem_perAction {envs : List TypeEnv} {all : List Item} {p : EntityUID × List Item}
    (hp : p ∈ perAction envs all) : p.1 ∈ envActions envs ∧
      p.2 = all.filterMap (restrictItem (envs.map fun env => [p.1].contains env.reqty.action)) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  exact ⟨ha, rfl⟩

/-- The items of a class are the items restricted to the environments of its actions. -/
theorem classItems_eq {envs : List TypeEnv} {all : List Item}
    {g : List (EntityUID × List Item)} (hg : ∀ p ∈ g, p ∈ perAction envs all) :
    classItems envs all g =
      all.filterMap (restrictItem (envs.map fun env => (g.map Prod.fst).contains env.reqty.action)) := by
  match g, hg with
  | [], _ => rfl
  | [(a, L)], hg => exact (mem_perAction (hg (a, L) (by simp))).2
  | _ :: _ :: _, _ => rfl

theorem filterMap_eq_map {α β : Type} (f : α → Option β) (l : List α) :
    (l.map f).filterMap id = l.filterMap f := by
  simp [List.filterMap_map]

/-- Every action of `envs` is in a class of `classList`. -/
theorem classList_cover (envs : List TypeEnv) (all : List Item) :
    ∀ a ∈ envActions envs, ∃ g ∈ classList envs all, a ∈ g.map Prod.fst := by
  intro a ha
  have hmem : ∃ p ∈ perAction envs all, p.1 = a :=
    ⟨(a, _), List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpa⟩ := hmem
  obtain ⟨g, hg, hpg⟩ := groupByKey_cover (fun p => classKey p.2) hp
  have hg' := (largestLast_perm (·.2.length) _).mem_iff.2 hg
  exact ⟨g.2, List.mem_map.2 ⟨g, hg', rfl⟩, List.mem_map.2 ⟨p, hpg, hpa⟩⟩

/-- The items of a class are the items restricted to the environments of its actions. -/
theorem classList_items (envs : List TypeEnv) (all : List Item) :
    ∀ g ∈ classList envs all, classItems envs all g =
      all.filterMap (restrictItem (envs.map fun env => (g.map Prod.fst).contains env.reqty.action)) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact classItems_eq (fun p hp => groupByKey_sub _
    ((largestLast_perm _ _).mem_iff.1 hg0) hp)

/-- A class's items over the environments of its actions are items over them. -/
theorem classList_over {envs : List TypeEnv} {ps : Policies} {all : List Item}
    (h : Over ps envs all) {g : List (EntityUID × List Item)} (hg : g ∈ classList envs all) :
    Over ps (envsOf envs (g.map Prod.fst)) (classItems envs all g) := by
  rw [classList_items envs all g hg, ← filterMap_eq_map]
  exact over_restrict (fun env => (g.map Prod.fst).contains env.reqty.action) h

/-- The dispatch tree of the decision program, without the items it shares, is sound over
    `envs`. -/
theorem splitClass_ok {envs : List TypeEnv} {ps : Policies} {all : List Item}
    (h : Over ps envs all) :
    ∀ c ∈ (classList envs all).map (fun g => (g.map Prod.fst,
        splitBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g))),
      Decides bOps ps (envsOf envs c.1) c.2 ∧
        BranchOK (envsOf envs c.1) ps (lowerTree (fun _ => block) (block) c.2) := by
  intro c hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
  exact splitBranch_ok (classList_over h hg)

/-! ### The items every class shares

For any positions `S`, the tree with the items at those positions run once
(`factoredTree`) computes Cedar's decision. The class branches and the split on types
have the items that are not at `S`; the items at `S` are those of `all`, and each branch
that had one has the same policy at the same position (`PosOK`). -/

/-- Every item of `L` is a restriction of an item of `all`: the same position and policy. -/
def PosOK (all L : List Item) : Prop :=
  ∀ it ∈ L, ∃ a ∈ all, a.1 = it.1 ∧ a.2.1 = it.2.1

theorem restrictItem_pos {keep : List Bool} {it it' : Item}
    (h : restrictItem keep it = some it') : it'.1 = it.1 ∧ it'.2.1 = it.2.1 := by
  unfold restrictItem at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem posOK_restrict {all L : List Item} (keep : List Bool) (h : PosOK all L) :
    PosOK all ((L.map (restrictItem keep)).filterMap id) := by
  intro it' hit'
  obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.1 hit'
  obtain ⟨it, hit, rfl⟩ := List.mem_map.1 ho
  obtain ⟨a, ha, h1, h2⟩ := h it hit
  obtain ⟨e1, e2⟩ := restrictItem_pos hoe
  exact ⟨a, ha, by rw [e1, h1], by rw [e2, h2]⟩

/-- On a leaf over `envs` of the items `L`, what the items at `S` and the items of `L` that
    are not at `S` are satisfied for, together, is Cedar's pair. -/
theorem leaf_context {ps : Policies} {envs0 envs : List TypeEnv} {all L : List Item}
    (hall : Over ps envs0 all) (hO : Over ps envs L) (hP : PosOK all L) (S : List Nat)
    {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) (a : Bool) :
    ((∃ h ∈ all.filter (fun it => S.contains it.1), bOps.allow h = a ∧ bOps.sat req es h) ∨
      ∃ it ∈ L.filter (fun it => !S.contains it.1), bOps.allow it = a ∧ bOps.sat req es it) ↔
      CedarSat req es ps a := by
  constructor
  · rintro (⟨it, hit, ha, hs⟩ | ⟨it, hit, ha, hs⟩)
    · exact ⟨it.2.1, (hall.typed it (List.mem_filter.1 hit).1).1, by rw [← ha]; rfl, hs⟩
    · exact ⟨it.2.1, (hO.typed it (List.mem_filter.1 hit).1).1, by rw [← ha]; rfl, hs⟩
  · rintro ⟨p, hp, ha, hs⟩
    rcases hO.cover p hp with ⟨it, hit, rfl⟩ | hu
    · by_cases hS : S.contains it.1 = true
      · obtain ⟨a', ha', h1, h2⟩ := hP it hit
        refine Or.inl ⟨a', List.mem_filter.2 ⟨ha', by rw [h1]; exact hS⟩, ?_, ?_⟩
        · show allowOf a' = a
          rw [← ha]; unfold allowOf; rw [h2]
        · show PSat req es a'.2.1
          rw [h2]; exact hs
      · exact Or.inr ⟨it, List.mem_filter.2 ⟨hit, by simpa using hS⟩, by rw [← ha]; rfl, hs⟩
    · exact absurd hs (hu henv hmem)

/-- The items at the positions `S`, as the context the classes leave to them: some item of
    them of effect `a` is satisfied. -/
def CH (all : List Item) (S : List Nat) : Request → Entities → Bool → Prop :=
  fun req es a => ∃ h ∈ all.filter (fun it => S.contains it.1), bOps.allow h = a ∧ bOps.sat req es h

/-- A class split by type, without the items at `S`, has the meaning with the context
    `CH all S` over the environments of its items, and its code falls through. -/
theorem splitFall_fsound {ps : Policies} {envs0 : List TypeEnv} {all : List Item}
    (hall : Over ps envs0 all) (S : List Nat) {envs : List TypeEnv} {L : List Item}
    (hO : Over ps envs L) (hP : PosOK all L) :
    FSound bOps ps envs (CH all S) (fun _ => block) (splitFall S splitVars envs L) := by
  refine splitTree_gen (Q := fun envs' t => FSound bOps ps envs' (CH all S) (fun _ => block) t)
    (fun v envs' f hv hf => typeIs_fsound bOps v envs' f hv hf)
    (R := fun envs' L' => Over ps envs' L' ∧ PosOK all L') ?_ ?_ splitVars splitVars_ne envs L
    ⟨hO, hP⟩
  · intro envs' L' hR
    refine branchFall_ok bOps (L := sortByCost (L'.filter fun it => !S.contains it.1))
      ((over_sane hR.1).sub fun it hit =>
        (List.mem_filter.1 ((sortByCost_perm _).mem_iff.1 hit)).1) ?_
    intro req es env' henv hmem a
    have h := leaf_context hall hR.1 hR.2 S henv hmem a
    rw [← h]
    constructor
    · rintro (h1 | ⟨it, hit, h2⟩)
      · exact .inl h1
      · exact .inr ⟨it, (sortByCost_perm _).mem_iff.1 hit, h2⟩
    · rintro (h1 | ⟨it, hit, h2⟩)
      · exact .inl h1
      · exact .inr ⟨it, (sortByCost_perm _).mem_iff.2 hit, h2⟩
  · intro v envs' L' g' hg' hR
    rw [mem_groupsOf hg']
    exact ⟨over_restrict (fun env => varType v env == g'.1) hR.1, posOK_restrict _ hR.2⟩

/-- The tree with the items at the positions `S` run once is sound over `envs`, for any `S`. -/
theorem factoredTree_ok {envs : List TypeEnv} {ps : Policies} {all : List Item}
    (h : Over ps envs all) (S : List Nat) :
    Sound bOps ps envs (fun _ => block) (factoredTree envs all S (classList envs all)) := by
  have hSane : Sane bOps envs (all.filter fun it => S.contains it.1) :=
    (over_sane h).sub fun it hit => (List.mem_filter.1 hit).1
  unfold factoredTree
  simp only [phaseTree_eq]
  refine factored_ok bOps (cI := fun _ => block) _ hSane _ ?_
  refine action_fsound bOps (fun _ => rfl) (fun a ha => ?_) (fun c hc => ?_)
  · obtain ⟨g, hg, hag⟩ := classList_cover envs all a ha
    exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, hag⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    refine splitFall_fsound h S (classList_over h hg) ?_
    rw [classList_items envs all g hg, ← filterMap_eq_map]
    exact posOK_restrict _ fun it hit => ⟨it, hit, rfl, rfl⟩

/-- The dispatch tree of the decision program is sound over `envs`: its meaning without early
    exit is Cedar's decision (`Decides`), stated for the tree, and its code, with the early
    exit, halts with it. -/
theorem decisionTree_ok {envs : List TypeEnv} {ps : Policies} {all : List Item}
    (h : Over ps envs all) :
    Sound bOps ps envs (fun _ => block) (decisionTree envs all) := by
  dsimp only [decisionTree]
  split
  · refine dispatch_ok_tree bOps (fun a ha => ?_) (splitClass_ok h)
    obtain ⟨g, hg, hag⟩ := classList_cover envs all a ha
    exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, hag⟩
  · exact factoredTree_ok h _

/-- The meaning of the dispatch tree, without early exit, is Cedar's decision: for a request
    of an environment of `envs`, no forbid and some permit of the leaves it reaches is
    satisfied exactly when `isAuthorized` allows. -/
theorem decisionTree_decides {envs : List TypeEnv} {ps : Policies} {all : List Item}
    (h : Over ps envs all) : Decides bOps ps envs (decisionTree envs all) :=
  (decisionTree_ok h).1

/-! ### The code -/

theorem typecheck_isBool {p : Policy} {env : TypeEnv} {tx : TypedExpr}
    (h : typecheckPolicy p env = .ok tx) : isBool (typeIn env p.toExpr) = true := by
  unfold typecheckPolicy at h
  dsimp only at h
  split at h
  · rename_i tx₀ c hty
    split at h
    · rename_i hsub
      rw [Cedarc.Proof.Merged.typeIn_eq]
      simp only [Merged.subst]
      rw [hty]
      simpa [isBool] using hsub
    · cases h
  · cases h

theorem zip_forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {x : α × β}, x ∈ l₁.zip l₂ → R x.1 x.2
  | [], [], .nil, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, x, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hab
    · exact zip_forall₂_mem hr h

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [forall₂_length h]

/-- The items of a policy set that `code` makes are items over `envs`. -/
theorem over_index {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (h : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    Over ps envs (index 0 (ps.zip ms)) := by
  refine ⟨fun p hp env he => ?_, fun it hit => ?_, fun p hp => ?_⟩
  · obtain ⟨m, hm⟩ := List.forall₂_implies_all_left h p hp
    obtain ⟨tx, htx⟩ := Cedarc.Proof.Merged.mergedIn_typechecks hm.2 env he
    exact typecheck_isBool htx
  · obtain ⟨i, hi, -⟩ := mem_index.1 hit
    have hmem := List.mem_of_getElem? hi
    have hm := zip_forall₂_mem h hmem
    exact ⟨(List.of_mem_zip hmem).1, Cedarc.Proof.mergedIn_inv hm⟩
  · left
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    have hl : ps.length = ms.length := forall₂_length h
    have hlt : i < ps.length := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨it, hit, hk⟩ := index_cover (ps := ps.zip ms) (k := i) (by simp [List.length_zip, ← hl, hlt])
    refine ⟨it, hit, ?_⟩
    obtain ⟨j, hj, he⟩ := mem_index.1 hit
    have hji : j = i := by omega
    subst hji
    rw [List.getElem?_zip_eq_some] at hj
    exact Option.some.inj (hj.1.symm.trans hi)

/-- The decision-only code of policies with their merged typings is a branch over `envs`. -/
theorem codeOf_ok {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms) :
    BranchOK envs ps (codeOf envs (ps.zip ms)) := by
  have h := (decisionTree_ok (over_index hF)).2
  exact ⟨fun {req es env} henv hmem => by
      rw [codeOf, codeOfItems, mergeAction_exec]; exact h.1 henv hmem,
    fun {E env} henv hinp hmem => mergeAction_leavesOK E _ (h.2.1 henv hinp hmem),
    mergeAction_leavesCompile _ h.2.2⟩

/-- The decision-only code halts with `1` in slot `0` exactly when Cedar
    allows, on a request of an environment of `envs`. -/
theorem codeOf_exec {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms)
    {req : Request} {es : Entities} {env : TypeEnv}
    (henv : InstanceOfWellFormedEnvironment req es env) (hmem : env ∈ envs) :
    (codeOf envs (ps.zip ms)).exec req es false (Frame.init 1) =
      .error (.halt #[if (isAuthorized req es ps).decision = .allow then 1 else 0]) :=
  (codeOf_ok hF).1 henv hmem

/-- The code's expressions on the path of a request of an environment of
    `envs` are compiled correctly. -/
theorem codeOf_leaves {envs : List TypeEnv} {ps : Policies} {ms : List Merged.MTypedExpr}
    (hF : List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms)
    {E : Env} {env : TypeEnv} (henv : InstanceOfWellFormedEnvironment E.req E.es env)
    (hin : InputsCanonical E.req E.es) (hmem : env ∈ envs) : LeavesOK E (codeOf envs (ps.zip ms)) :=
  (codeOf_ok hF).2.1 henv hin hmem

end Cedarc.DecisionPath
