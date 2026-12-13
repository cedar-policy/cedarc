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
  CedarcSpec.Exec.ActionHolds — whether the action scope of a policy holds for
  an action, decided at compile time from the schema's action hierarchy.

  On a request of an environment, the action entity's ancestors are the schema's
  (`InstanceOfActionSchemaEntry`), so the action scope of an item is decided for
  each action of the schema. The dispatch (`Exec/FullPath.lean`) groups the actions by
  the items whose scope `mayHold` for them, and the blocks (`Exec/Structure.lean`)
  take the scope as decided in a class where it `mustHold` for every action.
-/
module

public import CedarcSpec.Exec.Tree
public import Cedar.Spec.Policy
public import Cedar.Validation.Types

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation

/-- Whether the scope `s` holds for the action `a`, by the action hierarchy
    `acts`. `in` is `descendentOf`, which is Cedar's `inₑ` on a request of an
    environment with these actions (`Thm/Pass/Blocks.lean`, `actionScope_eval`). -/
public def scopeHolds (acts : ActionSchema) (a : EntityUID) : Scope → Bool
  | .any => true
  | .eq u => a == u
  | .mem u => acts.descendentOf a u
  | .is ety => ety == a.ty
  | .isMem ety u => ety == a.ty && acts.descendentOf a u

/-- Whether the action scope holds for the action `a`, by `acts`. -/
public def actionHolds (acts : ActionSchema) (a : EntityUID) : ActionScope → Bool
  | .actionScope s => scopeHolds acts a s
  | .actionInAny us => us.any (acts.descendentOf a ·)

/-- The item's scope may hold for the action `a` in some environment of `a`. -/
public def mayHold (envs : List TypeEnv) (a : EntityUID) (it : Item) : Bool :=
  envs.any fun env => env.reqty.action == a && actionHolds env.acts a it.2.1.actionScope

/-- The item's scope holds for the action `a` in every environment of `a`. -/
public def mustHold (envs : List TypeEnv) (a : EntityUID) (it : Item) : Bool :=
  envs.all fun env => env.reqty.action != a || actionHolds env.acts a it.2.1.actionScope

end Cedarc.Pass
