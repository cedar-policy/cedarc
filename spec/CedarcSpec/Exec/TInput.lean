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
  CedarcSpec.Exec.TInput — the input of the compiler with templates: the static
  policies, the templates and the links (`docs/DESIGN.md` §9).

  Cedar's protobuf `PolicySet` (`CedarProto/PolicySet.lean`) holds templates and
  links only: a static policy is a template with a link whose id is the
  template's id and whose slot environment is empty (the convention of the
  `TemplateLinkedPolicy` docstring, `Cedar/Spec/Template.lean`). `TInput.ofLists`
  splits the two lists of the message into

  * `statics`: the self-links (`id = templateId`), linked with `Template.link?`
    in input order. When the template ids are distinct and there is no other
    link, this is the list `Proto.PolicySet.toPolicies` gives;
  * `templates`: the templates that no self-link uses, in input order, compiled
    even when no link uses them;
  * `links`: the other links, in input order.

  `TInput.linked` links each link to the first template of its template id; a
  missing template or an unbound slot is an error. No rule is added on duplicate
  ids, or on one slot id used in both scopes.

  The protobuf side (`TInput.ofProto`, the message `ValidationRequestT`) is in
  `CedarxProto/TInput.lean`: `CedarProto` is not a `module` library, so a file of
  this library cannot import it.
-/
module

public import Cedar.Spec.Template

namespace Cedarc

open Cedar.Spec

/-- A policy set with templates: the static policies, the templates and the
    links. -/
public structure TInput where
  statics : Policies
  templates : List (TemplateID × Template)
  links : TemplateLinkedPolicies
deriving Inhabited

/-- Link `l` to the first template of `ts` of its template id. -/
public def linkWith (ts : List (TemplateID × Template)) (l : TemplateLinkedPolicy) :
    Except String Policy :=
  match ts.find? (·.1 == l.templateId) with
  | some (_, t) => t.link? l.id l.slotEnv
  | none => .error s!"templateId {l.templateId} not found"

/-- The policies of the links of the input, in the order of the links. -/
public def TInput.linked (inp : TInput) : Except String Policies :=
  inp.links.mapM (linkWith inp.templates)

/-- The input from the templates and links of Cedar's protobuf `PolicySet`, in
    message order. -/
public def TInput.ofLists (ts : List (TemplateID × Template)) (ls : TemplateLinkedPolicies) :
    Except String TInput := do
  let selfLinks := ls.filter fun l => l.id == l.templateId
  let statics ← selfLinks.mapM (linkWith ts)
  .ok { statics,
        templates := ts.filter fun t => !selfLinks.any (·.templateId == t.1),
        links := ls.filter fun l => l.id != l.templateId }

end Cedarc
