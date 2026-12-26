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
  CedarcSpec.Thm.Template — top-level theorems: link validity (`docs/DESIGN.md`
  §9.3) is static validation of the linked policy.

  A slot environment `σ : SlotEnv` gives the UIDs bound to `?principal` and
  `?resource`; the linked policy of the template `t` is `t.link? id σ`. The
  trueified template (`trueified`) is `t` with each slot test replaced by `true`.

  `linkValid t σ schema` (`Exec/Template.lean`) checks a link of the template `t`
  with `σ` from data computed once per template (`Cedar.Validation.checkEntities`,
  Cedar's check that the entity literals of an expression are in the schema, on
  the trueified template, and `failEnvs`) and a test of the slot uids' types in
  the environments of `failEnvs` (`slotFF`). It accepts the link iff the linked
  static policy passes `validatePolicy` (`linkValid_iff`), that is iff Cedar's
  `validate` accepts it or rejects it only as impossible (`linkValid_iff_validate`).
  `failEnvs` is the set of environments in which the trueified template does not
  typecheck (`failEnvs_spec`); in an environment of the schema, a link with valid
  slot uids typechecks iff the trueified template does or `slotFF` holds
  (`typecheck_link`). Lemmas: `Thm/Template/Link.lean`, `Thm/Template/LinkScopes.lean`.

  `hasValidLink t schema`, which `compileSetT` requires of every template, holds
  iff some slot environment passes `linkValid` (`hasValidLink_iff`), that is iff
  some link of the template passes `validatePolicy` (`hasValidLink_iff_validate`).

  `linkTypes t schema` lists the slot types of the valid links of `t`; `cedarc`
  writes it in section 2 of the compiled policy set. A link passes `linkTypeCheck` (its slot
  uids are valid and their types are in the table) iff it is valid
  (`linkTypes_iff`, `linkTypes_iff_validate`). Lemmas:
  `Thm/Template/LinkTypes.lean`.

  A link evaluates as the trueified template guarded by its slot tests
  (`linkTests`), with no typing hypothesis (`link_stat`); on a request of an
  environment of the schema whose valid link's tests hold, that environment is
  not in `failEnvs` (`live_not_failEnvs`). These two facts make the block of a
  template, compiled over the environments outside `failEnvs`, give the status
  of every link (`Thm/Authorization.lean`, `authorization_correct_t`). Lemmas:
  `Thm/Template/Blocks.lean`, `Thm/Template/HasValidLink.lean`.
-/
import CedarcSpec.Thm.Template.Link
import CedarcSpec.Thm.Template.Blocks
import CedarcSpec.Thm.Template.Compile
import CedarcSpec.Thm.Template.HasValidLink
import CedarcSpec.Thm.Template.LinkTypes

open Cedarx

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation

/-- `failEnvs` holds the environments of the schema in which the trueified template does
    not typecheck. -/
theorem failEnvs_spec (t : Template) (schema : Schema) (env : TypeEnv) :
    env ∈ failEnvs t schema ↔
      env ∈ schema.environments ∧ ¬ ∃ tx, typecheckPolicy (trueified default t) env = .ok tx :=
  Proof.failEnvs_mem_iff t schema env

/-- In an environment of the schema, a link whose slot uids are valid typechecks iff the
    trueified template does, or a slot test makes the link typed `false` (`slotFF`). -/
theorem typecheck_link {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} {env : TypeEnv} (hp : t.link? id σ = .ok p) (hmem : env ∈ schema.environments)
    (hσ : slotsValid t σ schema = true) :
    (∃ tx, typecheckPolicy p env = .ok tx) ↔
      (∃ tx, typecheckPolicy (trueified default t) env = .ok tx) ∨ slotFF env t σ = true :=
  Proof.typecheck_link_iff hp hmem hσ

/-- A link is valid iff the linked static policy passes `validatePolicy`. -/
theorem linkValid_iff {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    linkValid t σ schema = true ↔ validatePolicy p schema = .ok () :=
  Proof.linkValid_ok_iff hp

/-- A link is valid iff Cedar's validator accepts the linked policy, or rejects it only
    because it is typed `false` in every environment. -/
theorem linkValid_iff_validate {schema : Schema} {t : Template} {id : PolicyID}
    {σ : SlotEnv} {p : Policy} (hp : t.link? id σ = .ok p) :
    linkValid t σ schema = true ↔
      validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy p.id) := by
  rw [linkValid_iff hp]
  exact Proof.validatePolicy_ok_iff p schema

/-- A template has a valid link (`hasValidLink`, checked over `slotCandidates`)
    iff some slot environment passes `linkValid`. -/
theorem hasValidLink_iff (t : Template) (schema : Schema) :
    hasValidLink t schema = true ↔ ∃ σ, linkValid t σ schema = true :=
  Proof.hasValidLink_ok_iff t schema

/-- A template has a valid link iff some link of it passes `validatePolicy`. -/
theorem hasValidLink_iff_validate (t : Template) (schema : Schema) (id : PolicyID) :
    hasValidLink t schema = true ↔
      ∃ σ p, t.link? id σ = .ok p ∧ validatePolicy p schema = .ok () := by
  rw [hasValidLink_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨p, hp⟩ := Proof.link_ok_of_linkValid hσ id
    exact ⟨σ, p, hp, (linkValid_iff hp).1 hσ⟩
  · rintro ⟨σ, p, hp, hv⟩
    exact ⟨σ, (linkValid_iff hp).2 hv⟩

/-- A link passes the table lookup and the uid validity iff it is valid: the
    slot uids are valid and their types are in `linkTypes t schema` iff
    `linkValid` holds. -/
theorem linkTypes_iff (t : Template) (σ : SlotEnv) (schema : Schema) :
    linkTypeCheck (linkTypes t schema) t σ schema = true ↔ linkValid t σ schema = true :=
  Proof.linkTypes_iff t σ schema

/-- A link passes the table lookup and the uid validity iff the linked policy
    passes `validatePolicy`. -/
theorem linkTypes_iff_validate {schema : Schema} {t : Template} {id : PolicyID} {σ : SlotEnv}
    {p : Policy} (hp : t.link? id σ = .ok p) :
    linkTypeCheck (linkTypes t schema) t σ schema = true ↔ validatePolicy p schema = .ok () :=
  Proof.linkTypes_iff_validate hp

/-- A link evaluates as the trueified template if its slot tests hold, and to
    `false` otherwise; its status is that of the trueified template or `0`. No
    typing is needed: every scope evaluates to a boolean. -/
theorem link_stat {t : Template} {id : PolicyID} {σ : SlotEnv} {p : Policy}
    (hp : t.link? id σ = .ok p) (id' : PolicyID) (req : Request) (es : Entities) :
    IR.stat p.toExpr req es =
      if linkTests t σ req es then IR.stat (trueified id' t).toExpr req es else 0 :=
  Proof.link_stat hp id' req es

/-- On a request of an environment of the schema, if the slot tests of a valid
    link hold, the environment is not in `failEnvs`: the trueified template
    typechecks there. -/
theorem live_not_failEnvs {t : Template} {σ : SlotEnv} {schema : Schema} {env : TypeEnv}
    {req : Request} {es : Entities} (hv : linkValid t σ schema = true)
    (henv : Cedar.Thm.InstanceOfWellFormedEnvironment req es env)
    (ht : linkTests t σ req es = true) :
    env ∉ failEnvs t schema :=
  Proof.live_not_failEnvs hv henv ht

end Cedarc.Thm
