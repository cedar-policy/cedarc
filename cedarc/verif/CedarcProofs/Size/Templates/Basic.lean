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
import CedarcProofs.Size.Defs

/-!
# Sizes of the trueified templates, the slot candidates and the live environments

We bound the parts of the template pass that `setTMeas` and `linkTypesMeas` measure by sizes of
the input (`CP/Size/Defs.lean`):

* the size and the atom measure of the expression of a trueified template are at most the size
  and the atom measure of the template (`trueified_size`, `trueified_atoms`);
* the length of `freshEid s` is at most `schemaSize s + 1` (`freshEid_length_le`), the number of
  `slotCandidates s` is at most `schemaSize s` (`slotCandidates_length_le`), and
  `typeCandidates s` is no longer (`typeCandidates_length_le`, in `Complete/Templates/Set.lean`);
* `candidateEnvs t cs` has at most `max 1 (cs.length * cs.length)` elements
  (`candidateEnvs_length_le`), and `envsLive t s` at most `s.environments.length`
  (`envsLive_length_le`);
* every uid of `slotCandidates s` and of `typeCandidates s` has its type atom at most
  `schemaAtomMax s` and its key at most `schemaAtomMax s + (freshEid s).length + 8`
  (`candidate_ty_le`, `candidate_atoms_le`);
* the header of the static policies of `compileTyped` has one entry per policy
  (`compileTyped_policies_length`).

The last section replaces the template components of `setTMeas` by one function of the input
(`setTMeas_tpl_le`).
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarx.Packed

namespace CedarcProofs.SzT

/-! ### Strings -/

theorem utf8Encode_length_le : ∀ l : List Char, l.length ≤ l.utf8Encode.size
  | [] => by simp
  | c :: l => by
    rw [← List.singleton_append, List.utf8Encode_append, ByteArray.size_append,
      List.utf8Encode_singleton]
    have := utf8Encode_length_le l; have := c.utf8Size_pos
    simp; omega

/-- For every string `s`, the number of characters of `s` is at most its number of UTF-8 bytes. -/
theorem length_le_toUTF8_size (s : String) : s.length ≤ s.toUTF8.size := by
  have := utf8Encode_length_le s.toList
  rw [String.utf8Encode_toList] at this
  simpa [String.length_toList] using this

theorem utf8Encode_replicate_x : ∀ n, (List.replicate n 'x').utf8Encode.size = n
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, ← List.singleton_append, List.utf8Encode_append, ByteArray.size_append,
      List.utf8Encode_singleton, utf8Encode_replicate_x n]
    show 'x'.utf8Size + n = n + 1
    rw [show 'x'.utf8Size = 1 from rfl]; omega

end SzT

open SzT

/-! ### The trueified template -/

namespace SzT

theorem exprsMeas_map_lit (es : List EntityUID) :
    exprsMeas (es.map fun e => Expr.lit (.entityUID e)) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, exprsMeas, exprMeas, ih, List.length_cons]; omega

theorem exprsAtomMax_map_lit (es : List EntityUID) :
    exprsAtomMax (es.map fun e => Expr.lit (.entityUID e)) =
      es.foldr (fun u n => max (uidAtom u) n) 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, exprsAtomMax, exprAtomMax, primAtom, ih, List.foldr_cons]

theorem scope_meas (st : ScopeTemplate) (v : Var) :
    exprMeas ((trueifyScope st).toExpr v) ≤ scopeTSize st ∧
      exprAtomMax ((trueifyScope st).toExpr v) ≤ scopeTAtom st := by
  cases st with
  | any => simp [trueifyScope, Scope.toExpr, exprMeas, exprAtomMax, scopeTSize, scopeTAtom, primAtom]
  | eq u =>
    cases u <;>
      simp [trueifyScope, Scope.toExpr, Var.eqEntityUID, exprMeas, exprAtomMax, scopeTSize,
        scopeTAtom, primAtom, slotAtom]
  | mem u =>
    cases u <;>
      simp [trueifyScope, Scope.toExpr, Var.inEntityUID, exprMeas, exprAtomMax, scopeTSize,
        scopeTAtom, primAtom, slotAtom]
  | is ety =>
    simp [trueifyScope, Scope.toExpr, Var.isEntityType, exprMeas, exprAtomMax, scopeTSize,
      scopeTAtom, unaryAtom]
  | isMem ety u =>
    cases u <;>
      simp [trueifyScope, Scope.toExpr, Var.isEntityType, Var.inEntityUID, exprMeas, exprAtomMax,
        scopeTSize, scopeTAtom, primAtom, slotAtom, unaryAtom]

theorem actionScope_meas (asc : ActionScope) :
    exprMeas asc.toExpr ≤ actionScopeSize asc ∧ exprAtomMax asc.toExpr ≤ actionScopeAtom asc := by
  cases asc with
  | actionScope s =>
    cases s <;>
      simp [ActionScope.toExpr, Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, Var.isEntityType,
        exprMeas, exprAtomMax, actionScopeSize, actionScopeAtom, scopeSize, scopeAtom, primAtom,
        unaryAtom]
  | actionInAny es =>
    simp only [ActionScope.toExpr, exprMeas, exprAtomMax, actionScopeSize, actionScopeAtom,
      exprsMeas_map_lit, exprsAtomMax_map_lit, List.length_map]
    omega

theorem condition_meas (c : Condition) :
    exprMeas c.toExpr ≤ exprMeas c.body + 1 ∧ exprAtomMax c.toExpr ≤ exprAtomMax c.body := by
  unfold Condition.toExpr
  split <;> simp [exprMeas, exprAtomMax, unaryAtom]

theorem conds_foldl_meas : ∀ (l : List Condition) (acc : Expr),
    exprMeas (l.foldl (fun e c => .and c.toExpr e) acc) ≤
      exprMeas acc + (l.map fun c => exprMeas c.body + 2).sum
  | [], acc => by simp
  | c :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := conds_foldl_meas l (.and c.toExpr acc)
    have := (condition_meas c).1
    simp only [exprMeas] at *
    omega

theorem conds_foldl_atoms (B : Nat) : ∀ (l : List Condition) (acc : Expr),
    (∀ c ∈ l, exprAtomMax c.body ≤ B) → exprAtomMax acc ≤ B →
      exprAtomMax (l.foldl (fun e c => .and c.toExpr e) acc) ≤ B
  | [], acc, _, h => h
  | c :: l, acc, hl, h => by
    simp only [List.foldl_cons]
    apply conds_foldl_atoms B l _ (fun c hc => hl c (by simp [hc]))
    have := (condition_meas c).2
    have := hl c (by simp)
    simp only [exprAtomMax]; omega

theorem conditions_meas (cs : Conditions) :
    exprMeas cs.toExpr ≤ condSize cs ∧ exprAtomMax cs.toExpr ≤ condAtom cs := by
  unfold Conditions.toExpr
  have hs : condSize cs = (cs.reverse.map fun c => exprMeas c.body + 2).sum := by
    rw [condSize, List.map_reverse, List.sum_reverse]
  have ha : ∀ c ∈ cs.reverse, exprAtomMax c.body ≤ condAtom cs := fun c hc =>
    le_foldr_max_of_mem (fun c : Condition => exprAtomMax c.body) (List.mem_reverse.1 hc)
  generalize cs.reverse = l at hs ha
  cases l with
  | nil => simp [exprMeas, exprAtomMax, primAtom]
  | cons c rest =>
    dsimp only
    simp only [List.map_cons, List.sum_cons] at hs
    refine ⟨?_, ?_⟩
    · have := conds_foldl_meas rest c.toExpr
      have := (condition_meas c).1
      omega
    · apply conds_foldl_atoms _ rest _ (fun c hc => ha c (by simp [hc]))
      exact Nat.le_trans (condition_meas c).2 (ha c (by simp))

end SzT

/-- For every policy id `id` and template `t`, the size (`exprMeas`) of the expression of the
    trueified template `trueified id t` is at most `templateSize t`. -/
theorem trueified_size (id : PolicyID) (t : Template) :
    exprMeas (trueified id t).toExpr ≤ templateSize t := by
  obtain ⟨eff, ⟨ps⟩, asc, ⟨rs⟩, cs⟩ := t
  have h1 := (scope_meas ps .principal).1
  have h2 := (actionScope_meas asc).1
  have h3 := (scope_meas rs .resource).1
  have h4 := (conditions_meas cs).1
  simp only [trueified, Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr, exprMeas,
    templateSize]
  omega

/-- For every policy id `id` and template `t`, the atom measure of the expression of the
    trueified template `trueified id t` is at most `templateAtomMax t`. -/
theorem trueified_atoms (id : PolicyID) (t : Template) :
    exprAtomMax (trueified id t).toExpr ≤ templateAtomMax t := by
  obtain ⟨eff, ⟨ps⟩, asc, ⟨rs⟩, cs⟩ := t
  have h1 := (scope_meas ps .principal).2
  have h2 := (actionScope_meas asc).2
  have h3 := (scope_meas rs .resource).2
  have h4 := (conditions_meas cs).2
  simp only [trueified, Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr, exprAtomMax,
    templateAtomMax]
  omega

/-! ### Slot candidates -/

namespace SzT

/-- Returns the eids that `freshEid s` is longer than: the eids of the actions and of the
    members of the enumerations of `s`. -/
def schemaEids (s : Schema) : List String :=
  s.acts.toList.map (·.1.eid) ++
    s.ets.toList.flatMap fun (_, e) => match e with
      | .enum eids => eids.toList
      | .standard _ => []

theorem foldl_max_le (B : Nat) : ∀ (l : List String) (n : Nat), n ≤ B →
    (∀ x ∈ l, x.length ≤ B) → l.foldl (fun n s => max n s.length) n ≤ B
  | [], _, h, _ => h
  | x :: l, n, h, hl => by
    simp only [List.foldl_cons]
    exact foldl_max_le B l _ (Nat.max_le.2 ⟨h, hl x (by simp)⟩) (fun y hy => hl y (by simp [hy]))

theorem sum_le_of_mem {α : Type} (f : α → Nat) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | _ :: _, _, .head _ => by simp
  | _ :: l, x, .tail _ h => by
    have := sum_le_of_mem f (l := l) h
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_le_length_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    have := sum_le_length_mul f B l (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

theorem length_le_sum_strSz (l : List String) : l.length ≤ (l.map SchOk.strSz).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, SchOk.strSz]; omega

theorem entSz_ge_eids {x : EntityType × EntitySchemaEntry} {eids : Cedar.Data.Set String}
    (h : x.2 = .enum eids) : 5 + (eids.toList.map SchOk.strSz).sum ≤ SchOk.entSz x := by
  unfold SchOk.entSz
  rw [h]
  simp only [SchOk.entryEids, SchOk.eidsSz]
  omega

theorem schemaEids_le (s : Schema) : ∀ e ∈ schemaEids s, e.length ≤ SchOk.schemaSize s := by
  intro e he
  have hle := length_le_toUTF8_size e
  unfold schemaEids at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have h1 := sum_le_of_mem SchOk.actW hx
    have h2 : SchOk.strSz x.1.eid ≤ SchOk.actW x := by
      simp only [SchOk.actW, SchOk.uidSz]; omega
    simp only [SchOk.strSz] at h2
    unfold SchOk.schemaSize; omega
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    obtain ⟨ety, entry⟩ := x
    cases entry with
    | standard _ => simp at he
    | enum eids =>
      simp only at he
      have h1 := sum_le_of_mem SchOk.entSz hx
      have h2 := entSz_ge_eids (x := (ety, .enum eids)) rfl
      have h3 := sum_le_of_mem SchOk.strSz he
      simp only [SchOk.strSz] at h3
      unfold SchOk.schemaSize; omega

theorem freshEid_eq (s : Schema) :
    freshEid s = String.ofList (List.replicate ((schemaEids s).foldl (fun n s => max n s.length) 0 + 1) 'x') :=
  rfl

end SzT

/-- For every schema `s`, the length of the fresh eid `freshEid s` is at most `schemaSize s + 1`:
    it is one more than the length of the longest eid of an action or of an enumeration member,
    or 1 if there is none, and each such eid is counted in `schemaSize s`. -/
theorem freshEid_length_le (s : Schema) : (freshEid s).length ≤ SchOk.schemaSize s + 1 := by
  rw [freshEid_eq, String.length_ofList, List.length_replicate]
  have := foldl_max_le (SchOk.schemaSize s) (schemaEids s) 0 (Nat.zero_le _) (schemaEids_le s)
  omega

/-- For every schema `s`, the number of UTF-8 bytes of `freshEid s` is its length. -/
theorem freshEid_utf8 (s : Schema) : (freshEid s).toUTF8.size = (freshEid s).length := by
  rw [freshEid_eq, String.length_ofList, List.length_replicate, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList, utf8Encode_replicate_x]

/-- For every schema `s`, the number of `slotCandidates s` is at most `schemaSize s`: each
    standard entity type gives one candidate, each enumeration one per member, each action one. -/
theorem slotCandidates_length_le (s : Schema) : (slotCandidates s).length ≤ SchOk.schemaSize s := by
  unfold slotCandidates SchOk.schemaSize
  rw [List.length_append, List.length_map, List.length_flatMap]
  apply Nat.add_le_add
  · apply List.sum_le_sum
    intro x _
    obtain ⟨ety, entry⟩ := x
    cases entry with
    | standard _ => simp only [List.length_singleton]; unfold SchOk.entSz; omega
    | enum eids =>
      simp only [List.length_map]
      have := entSz_ge_eids (x := (ety, .enum eids)) rfl
      have := length_le_sum_strSz eids.toList
      omega
  · generalize s.acts.toList = l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, SchOk.actW]; omega

namespace SzT

theorem mem_of_mem_eraseDupsBy {α : Type} (r : α → α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l.eraseDupsBy r → x ∈ l
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rw [List.eraseDupsBy_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := mem_of_mem_eraseDupsBy r (l.filter fun b => r b a = false) x h
      exact List.mem_cons_of_mem _ (List.mem_filter.1 this).1
termination_by l => l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Every uid of `typeCandidates s` is a uid of `slotCandidates s`. -/
theorem mem_slotCandidates_of_typeCandidates {s : Schema} {u : EntityUID}
    (h : u ∈ typeCandidates s) : u ∈ slotCandidates s :=
  (List.mem_filter.1 (mem_of_mem_eraseDupsBy _ _ _ h)).1

end SzT

/-- For every template `t` and list of uids `cs`, the number of slot environments
    `candidateEnvs t cs` is at most `max 1 (cs.length * cs.length)`: one without a slot, one per
    uid of `cs` with one slot, one per pair of uids with two. -/
theorem candidateEnvs_length_le (t : Template) (cs : List EntityUID) :
    (candidateEnvs t cs).length ≤ max 1 (cs.length * cs.length) := by
  unfold candidateEnvs
  split
  split
  · simp
  · simp only [List.length_map]
    rcases Nat.eq_zero_or_pos cs.length with h | h
    · omega
    · have := Nat.le_mul_of_pos_left cs.length h; omega
  · simp only [List.length_map]
    rcases Nat.eq_zero_or_pos cs.length with h | h
    · omega
    · have := Nat.le_mul_of_pos_left cs.length h; omega
  · simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      smul_eq_mul]
    omega

/-- For every template `t` and schema `s`, the number of live environments `envsLive t s` is at
    most the number of environments of `s`: it is a sublist of `s.environments`. -/
theorem envsLive_length_le (t : Template) (s : Schema) :
    (envsLive t s).length ≤ s.environments.length := by
  unfold envsLive liveEnvsOf
  simp only [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [List.length_zip])

/-- For every schema `s` and uid `u` of `slotCandidates s`, the atom of the entity type of `u` is
    at most `schemaAtomMax s`: it is a declared entity type of `s` or the type of an action. -/
theorem candidate_ty_le {s : Schema} {u : EntityUID} (h : u ∈ slotCandidates s) :
    tyAtom u.ty ≤ schemaAtomMax s := by
  unfold slotCandidates at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, hx, hu⟩ := List.mem_flatMap.1 h
    have h1 : entAtom x ≤ etsAtomMax s.ets := le_foldr_max_of_mem entAtom hx
    obtain ⟨ety, entry⟩ := x
    have : u.ty = ety := by
      cases entry with
      | standard _ => simp at hu; rw [hu]
      | enum eids =>
        simp only [List.mem_map] at hu
        obtain ⟨_, _, rfl⟩ := hu; rfl
    rw [this]
    simp only [entAtom, schemaAtomMax] at *
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have h1 : actAtom x ≤ actsAtomMax s.acts := le_foldr_max_of_mem actAtom hx
    simp only [actAtom, uidAtom, schemaAtomMax, tyAtom] at *
    omega

/-- For every schema `s` and uid `u` of `slotCandidates s`, the key size `uidAtom u` is at most
    `schemaAtomMax s + (freshEid s).length + 8`. An enumeration member and an action are atoms of
    `s`; the uid of a standard entity type has the eid `freshEid s`, which is not. -/
theorem candidate_atoms_le {s : Schema} {u : EntityUID} (h : u ∈ slotCandidates s) :
    uidAtom u ≤ schemaAtomMax s + (freshEid s).length + 8 := by
  unfold slotCandidates at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, hx, hu⟩ := List.mem_flatMap.1 h
    have h1 : entAtom x ≤ etsAtomMax s.ets := le_foldr_max_of_mem entAtom hx
    obtain ⟨ety, entry⟩ := x
    cases entry with
    | standard _ =>
      simp at hu; subst hu
      have := freshEid_utf8 s
      simp only [entAtom, schemaAtomMax, uidAtom, tyAtom] at *
      omega
    | enum eids =>
      simp only [List.mem_map] at hu
      obtain ⟨eid, heid, rfl⟩ := hu
      have h2 := le_foldr_max_of_mem (fun eid => uidAtom ⟨ety, eid⟩) heid
      simp only [entAtom, schemaAtomMax] at *
      omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have h1 : actAtom x ≤ actsAtomMax s.acts := le_foldr_max_of_mem actAtom hx
    simp only [actAtom, schemaAtomMax] at *
    omega

/-- For every schema `s` and uid `u` of `typeCandidates s`, `tyAtom u.ty ≤ schemaAtomMax s` and
    `uidAtom u ≤ schemaAtomMax s + (freshEid s).length + 8`. -/
theorem typeCandidate_atoms_le {s : Schema} {u : EntityUID} (h : u ∈ typeCandidates s) :
    tyAtom u.ty ≤ schemaAtomMax s ∧ uidAtom u ≤ schemaAtomMax s + (freshEid s).length + 8 :=
  have h' := mem_slotCandidates_of_typeCandidates h
  ⟨candidate_ty_le h', candidate_atoms_le h'⟩

/-! ### The header of the static policies -/

/-- For all policies `ps`, typings `ms`, schema `s`, kind and mode, if `compileTyped` returns the
    compiled set `c`, then `c` has one header entry per policy of `ps`. -/
theorem compileTyped_policies_length {ps : Policies} {ms : List Merged.MTypedExpr} {s : Schema}
    {kind : Kind} {mode : FullPath.Mode} {c : PCompiledPolicySet}
    (h : compileTyped ps ms s kind mode = .ok c) : c.policies.length = ps.length := by
  unfold compileTyped at h
  cases kind <;>
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h; simp

end CedarcProofs

/-!
## The template components of `setTMeas`

`setTMeas_tpl_le` replaces, in the bound `setTMeas` of the compilation of a set with templates,
the components that come from the templates and the header (the sizes of the trueified
templates, the length of `freshEid s`, the number of `slotCandidates s`, and the header count)
by one function of the input,
`setTplBound`. The other components of `setTMeas` are kept as they are.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx.Packed Cedarc

namespace CedarcProofs

open SzT

/-- Returns the bound of the template components and of the header count of `setTMeas` on the
    input `inp` and the schema `s`: the largest `templateSize` of a template; with templates,
    `schemaSize s + 1`; and the number of static policies plus the number of links. -/
def setTplBound (inp : TInput) (s : Schema) : Nat :=
  max (inp.templates.foldr (fun p n => max (templateSize p.2) n) 0)
    (max (if inp.templates = [] then 0 else SchOk.schemaSize s + 1)
      (inp.statics.length + inp.links.length))

/-- For all stage measures `M`, inputs `inp`, schema `s`, kind and mode, `setTMeas M inp s kind
    mode` is at most the maximum of the typing measure of the static policies, `setTplBound inp
    s`, and, when the static policies type with the typings `ms`, the stage measure of
    `compileTyped`, the stage measures of the template blocks and, on `.decision` with templates,
    those of the forbids program. -/
theorem setTMeas_tpl_le (M : StageMeas) (inp : TInput) (s : Schema) (kind : Kind)
    (mode : FullPath.Mode) :
    setTMeas M inp s kind mode ≤
      max (typingMeasL inp.statics s) (max (setTplBound inp s)
        (match typePolicies inp.statics s with
         | .ok ms =>
           max (M.typed inp.statics ms s kind mode)
             (max (inp.templates.foldr (fun p n => max (blockMeas M s kind mode p.1 p.2) n) 0)
               (match kind with
                | .decision => if inp.templates = [] then 0 else forbidsMeas M inp.statics ms s
                | .full => 0))
         | .error _ => 0)) := by
  unfold setTMeas setTplBound
  have h1 := foldr_max_mono (fun p : TemplateID × Template => trueified_size default p.2) inp.templates
  have h2 : (if inp.templates = [] then 0 else max (freshEid s).length (slotCandidates s).length) ≤
      (if inp.templates = [] then 0 else SchOk.schemaSize s + 1) := by
    split
    · exact Nat.le_refl _
    · have := freshEid_length_le s
      have := slotCandidates_length_le s
      omega
  cases hty : typePolicies inp.statics s with
  | error e => simp only; omega
  | ok ms =>
    cases kind <;> by_cases ht : inp.templates = [] <;> simp only [ht, ↓reduceIte] at h1 h2 ⊢ <;>
      split
    all_goals first
      | (rename_i c hc; have := compileTyped_policies_length hc; omega)
      | omega

/-! ### Atoms of a schema -/

namespace SzT

end SzT

end CedarcProofs
