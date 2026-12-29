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
  Tests of templates compiled to blocks (`compileSetT`, `CedarcSpec/Exec/Authorizer.lean`),
  on the schema and templates of `Tests/Template.lean`:

  * `hasValidLink` agrees with a search for a valid link over the ten candidate uids
    of `Tests/Template.lean`, on T1–T9 (T6 and T9 have none);
  * `compileSetT` rejects T6, a template with no slot, and a link that is not valid;
  * on a set of two static policies, the templates T1–T5, T7, T8 with all their valid
    links over the candidates, and a forbid template `TF` with two links: `isAuthorizedP`
    of `compileSetT`
    (both modes) equals `isAuthorized` on the static policies followed by
    the linked ones, and equals `isAuthorizedP` of `compilePolicySet` on that list;
    the same for `decideP` on the decision kind. The requests cover an allow by links
    only (the decision program of the static policies denies), a static permit
    overridden by a forbid link, a static forbid over a permit link (the forbids
    program), and an erroring static policy;
  * decoding the compiled policy set (`Cli.Decode.decodeArtifact`) and encoding it again gives
    the same bytes, and the templates and links read back are those compiled;
  * `compilePolicySetEncodedH` rejects metadata sections whose ids are not increasing from 1 or
    that have the id 2 of the link types section, and inserts the link types section between the
    sections 1 and 5;
  * `compilePolicySetEncodedH` rejects a schema with one action over 1025 principal types and
    1025 resource types, which has 1050625 request environments, above `Limits.environmentsMax`.
-/
import Tests.Template
import Tests.Differential
import Cli.Decode
import Cli.Sha256
import UnitTest.Run

namespace Tests.TemplateBlocks

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx.Packed
open Tests.Template
open UnitTest
open Tests.Util

def t9 : Template := tmpl .any (.actionInAny []) (.eq (slot "?resource")) (.lit (.bool true))

def allTemplates : List (String × Template) := templates ++ [("T9 resource == ?resource, action in []", t9)]

/-- Some slot environment over the ten candidates passes `linkValid`. -/
def bruteForce (t : Template) : Bool :=
  (slotEnvs (slotsOf t)).any (Cedarc.linkValid t · schema)

/-- `forbid principal == ?principal, read, resource in ?resource`. -/
def tForbid : Template :=
  { tmpl (.eq (slot "?principal")) rd (.mem (slot "?resource")) (.lit (.bool true)) with
    effect := .forbid }

def short (n : String) : String := (n.takeWhile (· != ' ')).toString

def setTemplates : List (String × Template) :=
  ((templates.filter fun (n, _) => short n != "T6").map fun (n, t) => (short n, t)) ++
    [("TF", tForbid)]

/-- The valid links over the candidates of each template of `setTemplates` but
    `TF`, named `L<i>`, then two links of `TF`: `Admin::"a"` and `Doc::"d"`,
    `User::"v"` and `Folder::"f"`. -/
def setLinks : TemplateLinkedPolicies :=
  let ls := (setTemplates.filter (·.1 != "TF")).flatMap fun (id, t) =>
    ((slotEnvs (slotsOf t)).filter (Cedarc.linkValid t · schema)).map fun se => (id, se)
  (ls.zipIdx.map fun ((tid, se), i) => { id := s!"L{i}", templateId := tid, slotEnv := se }) ++
    [{ id := "F1", templateId := "TF",
       slotEnv := Map.make [("?principal", uid "Admin" "a"), ("?resource", uid "Doc" "d")] },
     { id := "F2", templateId := "TF",
       slotEnv := Map.make [("?principal", uid "User" "v"), ("?resource", uid "Folder" "f")] }]

def policy (id : String) (eff : Effect) (ps : Scope) (as : ActionScope) (rs : Scope)
    (body : Expr) : Policy :=
  { id, effect := eff, principalScope := .principalScope ps, actionScope := as,
    resourceScope := .resourceScope rs, condition := [{ kind := .when, body }] }

/-- `permit principal is User, read, resource when principal.age > 10`, and
    `forbid principal, paint, resource == Color::"red" when principal.age > 4`. -/
def statics : Policies := [
  policy "S1" .permit (.is (ety "User")) rd .any (gt (.var .principal) "age" 10),
  policy "S2" .forbid .any (.actionScope (.eq paintA)) (.eq (uid "Color" "red"))
    (gt (.var .principal) "age" 4)]

def inp : Cedarc.TInput := { statics, templates := setTemplates, links := setLinks }

def entity (ty eid : String) (anc : List EntityUID) (attrs : List (Attr × Value)) :
    EntityUID × EntityData :=
  (uid ty eid, { attrs := Map.make attrs, ancestors := Set.make anc, tags := Map.empty })

def entities : Entities := Map.make [
  entity "User" "u" [uid "Group" "g"] [("age", .prim (.int 5))],
  entity "User" "v" [] [("age", .prim (.int 11))],
  entity "Admin" "a" [] [("level", .prim (.int 2))],
  entity "Group" "g" [] [],
  entity "Doc" "d" [uid "Folder" "f"] [("owner", .prim (.entityUID (uid "User" "u")))],
  entity "Doc" "e" [] [("owner", .prim (.entityUID (uid "User" "v")))],
  entity "Folder" "f" [] [],
  entity "Color" "red" [] [],
  entity "Action" "read" [] [],
  entity "Action" "paint" [] []]

def req (p a r : EntityUID) : Request :=
  { principal := p, action := a, resource := r, context := Map.empty }

def requests : List Request := [
  req (uid "User" "u") readA (uid "Doc" "d"),
  req (uid "User" "u") readA (uid "Folder" "f"),
  req (uid "User" "v") readA (uid "Doc" "e"),
  req (uid "User" "v") readA (uid "Doc" "d"),
  req (uid "Admin" "a") readA (uid "Doc" "d"),
  req (uid "Admin" "a") readA (uid "Folder" "f"),
  req (uid "User" "u") paintA (uid "Color" "red"),
  req (uid "User" "v") paintA (uid "Color" "red"),
  req (uid "User" "w") readA (uid "Doc" "x")]

def showReq (r : Request) : String :=
  s!"{showUID r.principal} {showUID r.action} {showUID r.resource}"

def isErr {α} : Except String α → String → Bool
  | .error e, s => (e.splitOn s).length > 1
  | .ok _, _ => false

/-- The requests on which the compiled set does not agree with Cedar or with the
    static compilation of the linked set, on both kinds. -/
def mismatches (mode : Cedarc.FullPath.Mode) : Except String (List String) := do
  let lps ← inp.linked
  let all := statics ++ lps
  let full ← Cedarc.compileSetT inp schema .full mode
  let dec ← Cedarc.compileSetT inp schema .decision mode
  let fullA ← Cedarc.compilePolicySet all schema .full mode
  let decA ← Cedarc.compilePolicySet all schema .decision mode
  let some store := Store.ofEntities entities | .error "store"
  .ok (requests.filterMap fun r =>
    let spec := isAuthorized r entities all
    if isAuthorizedP full r store == .ok spec && isAuthorizedP fullA r store == .ok spec &&
       decideP dec r store == .ok spec.decision && decideP decA r store == .ok spec.decision
    then none else some (showReq r))

/-- The decisions on `requests`, to check that they are not all the same. -/
def decisions : List Decision :=
  match inp.linked with
  | .ok lps => requests.map fun r => (isAuthorized r entities (statics ++ lps)).decision
  | .error _ => []

def tinp (ps : Policies) (ts : List (String × Template)) (ls : TemplateLinkedPolicies) :
    Cedarc.TInput :=
  { statics := ps, templates := ts, links := ls }

def link (id tid : String) (us : List (SlotID × EntityUID)) : TemplateLinkedPolicy :=
  { id, templateId := tid, slotEnv := Map.make us }

def md : Wire.Metadata := { hash := Cli.Sha256.hash "input".toUTF8 }

/-- The schema with an enumeration `Big` of 65535 members, so that it has more than
    `slotCandidatesMax` slot candidates. -/
def bigSchema : Schema :=
  { schema with ets := Map.make (schema.ets.toList ++
      [(ety "Big", .enum (Set.make ((List.range 65535).map toString)))]) }

/-- Compile, encode, decode and encode again; the two encodings, and what was
    read back. -/
def roundTrip (kind : Kind) : Except String (Bool × Nat × List (String × Nat × List EntityUID) × Bool) := do
  let ld := Cli.Sha256.hash (← Wire.linksDigestInput (← Cedarc.compileSetT inp schema kind))
  let b ← Cedarc.compilePolicySetEncodedT inp schema kind md ld
  let (md', cps) ← Cli.Decode.decodeArtifact b
  let b' ← Wire.encodePolicySet md' cps
  let cps₀ ← Cedarc.compileSetT inp schema kind
  .ok (b == b', cps.templates.length,
    (cps.links.map fun l => (l.id, l.tpl, l.uids)).take 3,
    cps.linksDigest == ld && md'.sections.isEmpty && cps.forbids.isSome == (kind == .decision) &&
      cps.links.map (·.uids) == cps₀.links.map (·.uids))

/-- Compiles the static policies and T1 with `compilePolicySetEncodedH` and the metadata `md`
    with the sections `ss`, and returns the error message, or the ids of the sections read back. -/
def sectionIds (ss : List (UInt32 × ByteArray)) : Except String (List Nat) := do
  let b ← Cedarc.compilePolicySetEncodedH (tinp statics [("T1", find "T1")] []) schema .full
    { md with sections := ss } Cli.Sha256.hash
  let (md', _) ← Cli.Decode.decodeArtifact b
  pure (md'.sections.map (·.1.toNat))

/-- The schema with one action over 1025 principal types and 1025 resource types: it has
    1050625 request environments, above `Cedarc.Limits.environmentsMax`. -/
def wideSchema : Schema :=
  let ts (p : String) : Set EntityType := Set.make ((List.range 1025).map fun i => ety s!"{p}{i}")
  { ets := Map.empty,
    acts := Map.make [(uid "Action" "view",
      { appliesToPrincipal := ts "P", appliesToResource := ts "R", ancestors := Set.empty,
        context := Map.empty })] }

def expectedRows : List (String × Nat × List EntityUID) :=
  match Cedarc.compileSetT inp schema .full with
  | .ok cps => (cps.links.map fun l => (l.id, l.tpl, l.uids)).take 3
  | .error _ => []

def tests : List (TestSuite IO) := [
  suite "template blocks: hasValidLink ≡ a valid link over the candidates" (allTemplates.map
    fun (n, t) => test n ⟨fun _ =>
      checkEq (Cedarc.hasValidLink t schema, bruteForce t)
        (bruteForce t, short n != "T6" && short n != "T9")⟩),
  suite "template blocks: compileSetT rejects" [
    test "T6, which has no valid link" ⟨fun _ =>
      checkEq (isErr (Cedarc.compileSetT (tinp [] [("T6", find "T6")] []) schema .full)
        "template T6 has no valid link") true⟩,
    test "a template with no slot, unlinked or linked, full and decision" ⟨fun _ =>
      let t0 := tmpl .any rd .any (.lit (.bool true))
      checkEq ([Kind.full, .decision].flatMap fun k =>
        [isErr (Cedarc.compileSetT (tinp statics [("T0", t0)] []) schema k) "template T0 has no slot",
         isErr (Cedarc.compileSetT (tinp statics [("T0", t0)] [link "L" "T0" []]) schema k)
           "template T0 has no slot"]) [true, true, true, true]⟩,
    test "T4 linked to Color::\"green\"" ⟨fun _ =>
      checkEq (isErr (Cedarc.compileSetT (tinp [] [("T4", find "T4")]
        [link "L" "T4" [("?principal", uid "Color" "green")]]) schema .full)
        "link L is not valid") true⟩,
    test "a link to a missing template" ⟨fun _ =>
      checkEq (isErr (Cedarc.compileSetT (tinp [] [("T4", find "T4")] [link "L" "T0" []])
        schema .full) "not found") true⟩,
    test "T7, which has two slots, over a schema with more than 65535 slot candidates" ⟨fun _ =>
      checkEq (Cedarc.compileSetT (tinp [] [("T7", find "T7")] []) bigSchema .full |>.toOption.isNone,
        isErr (Cedarc.compileSetT (tinp [] [("T7", find "T7")] []) bigSchema .full)
          s!"template T7 has two slots and the schema has {(Cedarc.slotCandidates bigSchema).length} slot candidates, above the limit of 65535",
        isErr (Cedarc.compileSetT (tinp [] [("T5", find "T5")] []) bigSchema .full) "slot candidates")
        (true, true, false)⟩,
    test "a link with an unbound slot" ⟨fun _ =>
      checkEq (isErr (Cedarc.compileSetT (tinp [] [("T4", find "T4")] [link "L" "T4" []])
        schema .full) "missing binding") true⟩
  ],
  suite "template blocks: the VM on compileSetT ≡ isAuthorized on the linked set" [
    test "the set has links of every template, and both decisions occur" ⟨fun _ =>
      checkEq ((setTemplates.all fun (id, _) => setLinks.any (·.templateId == id)),
        decisions.contains .allow, decisions.contains .deny) (true, true, true)⟩,
    test "dispatch mode, full and decision" ⟨fun _ => checkEq (mismatches .dispatch) (.ok [])⟩,
    test "plain mode, full and decision" ⟨fun _ => checkEq (mismatches .plain) (.ok [])⟩,
    test "the requests conform to an environment of the schema" ⟨fun _ =>
      checkEq (requests.all fun r =>
        schema.environments.any (Tests.Differential.conformsTo · r entities)) true⟩,
    test "without templates the set is compilePolicySet's" ⟨fun _ =>
      checkEq (match Cedarc.compilePolicySetEncodedT (tinp statics [] []) schema .full md
          (Cli.Sha256.hash ByteArray.empty),
        Cedarc.compilePolicySetEncoded statics schema .full md with
        | .ok a, .ok b => a == b
        | _, _ => false) true⟩
  ],
  suite "template blocks: the sections of the metadata" [
    test "section ids out of order are rejected" ⟨fun _ =>
      checkEq (sectionIds [(3, .empty), (1, .empty)])
        (.error "the section ids of the metadata are not increasing from 1")⟩,
    test "a section with the id 2 of the link types section is rejected" ⟨fun _ =>
      checkEq (sectionIds [(2, .empty)])
        (.error "a section of the metadata has the id 2 of the link types section")⟩,
    test "the link types section is inserted between the sections 1 and 5" ⟨fun _ =>
      checkEq (sectionIds [(1, "a".toUTF8), (5, "b".toUTF8)]) (.ok [1, 2, 5])⟩
  ],
  suite "template blocks: the limits on the input" [
    test "a schema with 1050625 request environments is rejected" ⟨fun _ =>
      checkEq ((Cedarc.compilePolicySetEncodedH (tinp [] [] []) wideSchema .full md
          Cli.Sha256.hash).map (·.size))
        (.error "the number of request environments of the schema is above the limit of 1048576")⟩
  ],
  suite "template blocks: the links section" [
    test "full: decode then encode gives the same bytes" ⟨fun _ =>
      checkEq ((roundTrip .full).map fun (s, n, rows, ok) => (s, n, rows == expectedRows, ok))
        (.ok (true, setTemplates.length, true, true))⟩,
    test "decision: decode then encode gives the same bytes" ⟨fun _ =>
      checkEq ((roundTrip .decision).map fun (s, n, _, ok) => (s, n, ok))
        (.ok (true, setTemplates.length, true))⟩,
    test "a template with no link is compiled, and its section decodes" ⟨fun _ =>
      checkEq ((do
        let b ← Cedarc.compilePolicySetEncodedT (tinp statics [("T1", find "T1")] []) schema .full md (Cli.Sha256.hash ByteArray.empty)
        let (_, cps) ← Cli.Decode.decodeArtifact b
        pure (cps.templates.length, cps.links.length, cps.policies.length) : Except String _))
        (.ok (1, 0, 2))⟩
  ]
]

end Tests.TemplateBlocks
