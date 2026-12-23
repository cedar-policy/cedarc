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
  CedarcSpec.Thm.CheckedAuthorization — the top-level theorems of
  `Thm/Authorization.lean` with the conformance hypothesis replaced by the
  run-time checks of a compiled schema (`Exec/SchemaCheck.lean`): if the
  request check and the entity check accept, the VM's run of the compiled
  policy set returns Cedar's response (or decision), or runs out of memory.

  The remaining hypotheses are that the inputs are canonical
  (`InputsCanonical`, `docs/DESIGN.md` §3.4) and that the store builds. The same
  holds for sets with templates (`checked_authorization_correct_t`,
  `checked_decision_correct_t`).
-/
import CedarcSpec.Thm.Authorization
import CedarcSpec.Thm.SchemaCheck
import CedarcSpec.Thm.InsertActions
import CedarcSpec.Exec.Checked

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedarx Cedarx.Packed Cedarc.Compiler Cedarc.Schema

/-- `authorization_correct` with the checks of the compiled schema in place of the
    instance hypothesis: if `checkRequest cs req` and `checkEntities cs es` accept, with
    canonical inputs, `isAuthorizedP` returns Cedar's response or runs out of memory. -/
theorem checked_authorization_correct {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request} {es : Entities}
    {store : Store}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hreq : checkRequest cs req = true) (hent : checkEntities cs es = true)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store) :
    isAuthorizedP cps req store = .ok (isAuthorized req es ps) ∨
    isAuthorizedP cps req store = .error .outOfMemory := by
  obtain ⟨_, hmem, henv⟩ := Schema.Thm.checked_instance hcs hreq hent hin
  exact authorization_correct hcps hmem henv hin hs

/-- `decision_correct` with the checks of the compiled schema in place of the instance
    hypothesis: if both checks accept, with canonical inputs, `decideP` returns Cedar's
    decision or runs out of memory. -/
theorem checked_decision_correct {ps : Policies} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request} {es : Entities}
    {store : Store}
    (hcps : compilePolicySet ps schema .decision mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hreq : checkRequest cs req = true) (hent : checkEntities cs es = true)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store) :
    decideP cps req store = .ok (isAuthorized req es ps).decision ∨
    decideP cps req store = .error .outOfMemory := by
  obtain ⟨_, hmem, henv⟩ := Schema.Thm.checked_instance hcs hreq hent hin
  exact decision_correct hcps hmem henv hin hs

/-- `authorization_correct_t` with the checks of the compiled schema in place of the
    instance hypothesis: if both checks accept, with canonical inputs, `isAuthorizedP`
    returns Cedar's response on the static policies followed by the linked policies, or
    runs out of memory. -/
theorem checked_authorization_correct_t {inp : TInput} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request} {es : Entities}
    {store : Store}
    (hcps : compileSetT inp schema .full mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hreq : checkRequest cs req = true) (hent : checkEntities cs es = true)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (isAuthorizedP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)) ∨
       isAuthorizedP cps req store = .error .outOfMemory) := by
  obtain ⟨_, hmem, henv⟩ := Schema.Thm.checked_instance hcs hreq hent hin
  exact authorization_correct_t hcps hmem henv hin hs

/-- `decision_correct_t` with the checks of the compiled schema in place of the instance
    hypothesis: if both checks accept, with canonical inputs, `decideP` returns Cedar's
    decision on the static policies followed by the linked policies, or runs out of
    memory. -/
theorem checked_decision_correct_t {inp : TInput} {schema : Schema} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request} {es : Entities}
    {store : Store}
    (hcps : compileSetT inp schema .decision mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hreq : checkRequest cs req = true) (hent : checkEntities cs es = true)
    (hin : InputsCanonical req es) (hs : Store.ofEntities es = some store) :
    ∃ lps, inp.linked = .ok lps ∧
      (decideP cps req store = .ok (isAuthorized req es (inp.statics ++ lps)).decision ∨
       decideP cps req store = .error .outOfMemory) := by
  obtain ⟨_, hmem, henv⟩ := Schema.Thm.checked_instance hcs hreq hent hin
  exact decision_correct_t hcps hmem henv hin hs

/-- `checkStore` checks `addActions cs es` and returns the store of `closeActions cs es` with
    the schema's action table. -/
theorem checkStore_ok {cs : CompiledSchema} {es : Entities} {store : Store}
    (h : checkStore cs es = .ok store) :
    checkEntities cs (addActions cs es) = true ∧
    ∃ s, Store.ofEntities (closeActions cs es) = some s ∧ store = { s with acts := actionTable cs } := by
  unfold checkStore at h
  split at h
  · rename_i he
    split at h
    · rename_i s hs; cases h; exact ⟨he, s, hs, rfl⟩
    · cases h
  · cases h

/-- The store `checkStore` returns holds the entities it checked, `addActions cs es`: the
    store of `closeActions cs es` answers its entities, the action table the actions
    `insertActions` adds. -/
theorem checkStore_storeCorr {cs : CompiledSchema} {es : Entities} {store : Store}
    {req : Request} {env : TypeEnv} (h : checkStore cs es = .ok store)
    (henv : Cedar.Thm.InstanceOfWellFormedEnvironment req (addActions cs es) env)
    (hin : InputsCanonical req (addActions cs es)) : StoreCorr store (addActions cs es) := by
  obtain ⟨-, s, hs, rfl⟩ := checkStore_ok h
  have hents := Proof.entities_inputOK henv hin
  have hsc : StoreCorr s (closeActions cs es) := ofEntities_storeCorr
    (fun ud hud =>
      have h := hents ud (Schema.Thm.insertActions_mem cs hud)
      ⟨fun kv hkv => (h.1 kv hkv).1, fun kv hkv => (h.2 kv hkv).1⟩) hs
  have := storeCorr_withActs (cs.acts.map fun a => (a.uid, Cedar.Data.Set.make a.ancestors)) hsc
    (ofEntities_acts hs) (es' := addActions cs es) (fun u => by
      rw [addActions, Schema.Thm.insertActions_find?, List.find?_map, Option.map_map]
      rfl)
  rw [List.map_map] at this
  exact this

/-- **The checked entry point.** On a store `checkStore` returned for `es`, with canonical
    inputs, `isAuthorizedChecked` returns Cedar's response on `es` with the schema's action
    entities it lacks (`addActions cs es`), or runs out of memory, or rejects a request the
    checker rejects. -/
theorem checked_store_authorization_correct {ps : Policies} {schema : Schema}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request}
    {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .full mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hst : checkStore cs es = .ok store) (hin : InputsCanonical req (addActions cs es)) :
    isAuthorizedChecked cps cs req store = .ok (isAuthorized req (addActions cs es) ps) ∨
    isAuthorizedChecked cps cs req store = .error (.vm .outOfMemory) ∨
    (isAuthorizedChecked cps cs req store = .error .request ∧ checkRequest cs req = false) := by
  have hent := (checkStore_ok hst).1
  unfold isAuthorizedChecked
  cases hreq : checkRequest cs req
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · simp only [↓reduceIte]
    obtain ⟨_, hmem, henv⟩ := Schema.Thm.checked_instance hcs hreq hent hin
    rcases Proof.isAuthorizedP_correct_corr hcps hmem henv hin
      (checkStore_storeCorr hst henv hin) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- `decideChecked` returns Cedar's decision on `addActions cs es`, or runs out of memory,
    or rejects a request the checker rejects. -/
theorem checked_store_decision_correct {ps : Policies} {schema : Schema}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} {cs : CompiledSchema} {req : Request}
    {es : Entities} {store : Store}
    (hcps : compilePolicySet ps schema .decision mode = .ok cps) (hcs : compileSchema schema = .ok cs)
    (hst : checkStore cs es = .ok store) (hin : InputsCanonical req (addActions cs es)) :
    decideChecked cps cs req store = .ok (isAuthorized req (addActions cs es) ps).decision ∨
    decideChecked cps cs req store = .error (.vm .outOfMemory) ∨
    (decideChecked cps cs req store = .error .request ∧ checkRequest cs req = false) := by
  have hent := (checkStore_ok hst).1
  unfold decideChecked
  cases hreq : checkRequest cs req
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · simp only [↓reduceIte]
    obtain ⟨_, hmem, henv⟩ := Schema.Thm.checked_instance hcs hreq hent hin
    rcases Proof.decideP_correct_corr hcps hmem henv hin
      (checkStore_storeCorr hst henv hin) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

end Cedarc.Thm
