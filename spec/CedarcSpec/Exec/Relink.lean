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
  CedarcSpec.Exec.Relink — relink a compiled policy set: remove links from it and add
  links to it, without compiling the policies again (`cedarc relink`).

  `compileRelink H art cesc A R` takes a compiled policy set `art` with templates, written
  by `cedarc` (`compilePolicySetEncodedH`), and the compiled schema `cesc` of the schema
  it was compiled for. It removes the links whose ids are in `R`, adds the links
  `A` after the others, and writes the compiled policy set again. The programs, the
  templates' blocks, the metadata and the other sections are copied as bytes;
  the rows, the header entries of the links and the links digest (`H` of
  `Wire.linksDigestInputRows` of the new rows) are written again. The intent is
  that the result is the compiled policy set `compilePolicySetEncodedH` writes for the input with
  the new links, `TInput.relinked I A R`.

  It reads the compiled policy set with `splitPolicySet`, and the link check of an added
  link uses the link types section (section 2, `decodeLinkTypes`) and the uid
  check on the decoded compiled schema (`Schema.uidValidIn`): the slot uids are
  valid and their types are a signature of the table of the template
  (`linkTypes_iff`). It fails if a removed id is not a link of the compiled policy set, if
  an added id is used twice, or is the id of a static policy, a template or a
  link that is kept, if an added link names no template of the compiled policy set or does
  not bind a slot of it, if the compiled policy set has no section 2, and if the compiled
  schema is for another schema.

  The functions are recursive or use `mapM`, `forM` and `foldlM`, so that the
  proofs can unfold them.
-/
module

public import CedarcSpec.Exec.TInput
public import CedarcSpec.Exec.SchemaDecode
import all CedarcSpec.Exec.SchemaDecode
import all CedarxSpec.Exec.Wire

namespace Cedarc

open Cedar.Spec Cedarx.Packed Cedarc.Read

/-- The input with the links of ids in `R` removed and the links `A` added after
    the others. -/
public def TInput.relinked (I : TInput) (A : TemplateLinkedPolicies) (R : List PolicyID) :
    TInput :=
  { I with links := I.links.filter (fun l => !R.contains l.id) ++ A }

/-- The ids of the added links `A` are pairwise distinct, and none is the id of
    a static policy, a template or a kept link of `I` (one whose id is not in
    `R`). -/
public def FreshIds (I : TInput) (R : List PolicyID) (A : TemplateLinkedPolicies) : Prop :=
  (A.map (·.id)).Nodup ∧ ∀ a ∈ A, a.id ∉ I.statics.map (·.id) ∧ a.id ∉ I.templates.map (·.1) ∧
    a.id ∉ (I.links.filter (fun l => !R.contains l.id)).map (·.id)

/-- A template of the links section, with its block as bytes: the block's
    program, as `Wire.encodeProg` writes it. -/
public structure RawTemplate where
  id : String
  effect : Effect
  ptest : SlotTest
  rtest : SlotTest
  block : ByteArray

/-- The links section, with the programs as bytes: the links digest, the
    templates, the rows and the forbids program (empty on the full kind). -/
public structure RawLinks where
  digest : ByteArray
  templates : List RawTemplate
  rows : List PLink
  forbids : ByteArray

/-- A compiled policy set with templates: its metadata, whose sections are all but the
    links section, its policy table, its kind, its program as bytes (the rest
    of the compiled policy set after the kind byte) and its links section. -/
public structure Split where
  md : Wire.Metadata
  policies : List (PolicyID × Effect)
  kind : Kind
  prog : ByteArray
  links : RawLinks

/-! ### Reading the compiled policy set -/

def rdEffect (b : ByteArray) : R Effect := do
  match ← u8 b with
  | 0 => pure .permit
  | 1 => pure .forbid
  | e => throw s!"effect code {e}"

def rdTest (b : ByteArray) : R SlotTest := do
  match ← u8 b with
  | 0 => pure .none
  | 1 => pure .eq
  | 2 => pure .mem
  | t => throw s!"slot test code {t}"

def rdKind (b : ByteArray) : R Kind := do
  match ← u8 b with
  | 0 => pure .full
  | 1 => pure .decision
  | k => throw s!"program kind {k}"

/-- The number of uids of a row: the tests that are not `none`. -/
def testCount : SlotTest → Nat
  | .none => 0
  | _ => 1

def rdPolicy (b : ByteArray) : R (PolicyID × Effect) := do
  let id ← str b
  let e ← rdEffect b
  pure (id, e)

/-- The sections of the metadata, `n` of them, whose ids increase from above
    `last`. The links section is returned apart; another critical section is
    rejected. -/
def rdSections (b : ByteArray) : Nat → Nat → R (List (UInt32 × ByteArray) × Option ByteArray)
  | 0, _ => pure ([], none)
  | n + 1, last => do
    let p ← get
    let id ← u32 b
    let s ← bytes b (← u32 b)
    if id ≤ last then throw s!"section {id} at byte {p}: ids start at 1 and increase"
    if id.toUInt32 == Wire.sectionLinks then do
      let (ss, _) ← rdSections b n id
      pure (ss, some s)
    else if id.toUInt32 &&& Wire.sectionCritical != 0 then
      throw s!"unknown critical section {id} at byte {p}"
    else do
      let (ss, l) ← rdSections b n id
      pure ((id.toUInt32, s) :: ss, l)

def rdTemplate (b : ByteArray) : R RawTemplate := do
  let id ← str b
  let effect ← rdEffect b
  let ptest ← rdTest b
  let rtest ← rdTest b
  if testCount ptest + testCount rtest = 0 then throw s!"template {id} with no slot"
  let n ← u32 b
  let block ← bytes b n
  pure { id, effect, ptest, rtest, block }

def rdRow (b : ByteArray) (ts : List RawTemplate) : R PLink := do
  let id ← str b
  let i ← u32 b
  let some t := ts[i]? | throw s!"link {id}: template index {i} of {ts.length}"
  let uids ← items (Schema.rdUid b) (testCount t.ptest + testCount t.rtest)
  pure { id, tpl := i, uids }

/-- The links section of a set of kind `kind` with `np` policies. -/
def rdLinks (s : ByteArray) (kind : Kind) (np : Nat) : R RawLinks := do
  let digest ← bytes s Wire.hashSize
  let nt ← u32 s
  if nt = 0 then throw "links section with no template"
  let templates ← items (rdTemplate s) nt
  let nl ← u32 s
  if nl > np then throw s!"{nl} links and {np} policies in the header"
  let rows ← items (rdRow s templates) nl
  let forbids ← match kind with
    | .full => do atEnd s; pure ByteArray.empty
    | .decision => do let p ← get; bytes s (s.size - p)
  pure { digest, templates, rows, forbids }

/-- The effect of the template of row `r`. -/
def rowEffect (ts : List RawTemplate) (r : PLink) : Effect :=
  (ts[r.tpl]?.map (·.effect)).getD .permit

def rdSplit (b : ByteArray) : R Split := do
  let m ← bytes b 4
  unless m.data == "CEPA".toUTF8.data do throw "not a CEPA compiled policy set (bad magic)"
  let v ← u32 b
  unless v == Wire.version.toNat do throw s!"format version {v}, expected {Wire.version}"
  let hash ← bytes b Wire.hashSize
  let schemaId ← bytes b Wire.hashSize
  let payload ← str b
  let n ← u32 b
  let (sections, lsec) ← rdSections b n 0
  let some ls := lsec | throw "no templates: the compiled policy set has no links section"
  let np ← u32 b
  let policies ← items (rdPolicy b) np
  let kind ← rdKind b
  let p ← get
  let prog ← bytes b (b.size - p)
  let links ← StateT.lift ((rdLinks ls kind policies.length).run' 0)
  let ns := policies.length - links.rows.length
  unless policies.drop ns == links.rows.map (fun r => (r.id, rowEffect links.templates r)) do
    throw "the last entries of the header are not the links' ids and template effects"
  pure { md := { hash, schemaId, payload, sections }, policies, kind, prog, links }

/-- Split a compiled policy set with templates of the current version into its parts. -/
public def splitPolicySet (b : ByteArray) : Except String Split :=
  (rdSplit b).run' 0

/-! ### The link types section -/

/-- `n` signatures of `k` types each, the bytes of each strictly greater
    (`Wire.bytesLe`) than those of the one before, `prev`. -/
def rdSigs (s : ByteArray) (k : Nat) : Nat → Option (List UInt8) → R (List (List EntityType))
  | 0, _ => pure []
  | n + 1, prev => do
    let p ← get
    let sig ← items (Schema.rdName s) k
    let q ← get
    let cur := (s.extract p q).data.toList
    if let some pr := prev then
      if Wire.bytesLe cur pr then throw s!"link types: the signature at byte {p} is not above the one before"
    let sigs ← rdSigs s k n (some cur)
    pure (sig :: sigs)

def rdTypesEntry (s : ByteArray) (t : RawTemplate) : R (List SlotID × List (List EntityType)) := do
  let k := testCount t.ptest + testCount t.rtest
  let slots ← items (str s) k
  let m ← u32 s
  let sigs ← rdSigs s k m none
  pure (slots, sigs)

/-- The link types section `s` (`Wire.encodeLinkTypes`) of the templates `ts`:
    per template, its slot ids and its signatures. -/
public def decodeLinkTypes (s : ByteArray) (ts : List RawTemplate) :
    Except String (List (List SlotID × List (List EntityType))) := (do
  let nt ← u32 s
  unless nt == ts.length do throw s!"link types: {nt} entries for {ts.length} templates"
  let es ← ts.mapM (rdTypesEntry s)
  atEnd s
  pure es).run' 0

/-! ### The checks -/

/-- The added ids `as` are pairwise distinct, and none is in `statics`, `tids`
    or `kept`. -/
def freshCheck (statics tids kept : List String) : List String → Except String Unit
  | [] => .ok ()
  | a :: as =>
    if as.contains a then .error s!"link {a} is added twice"
    else if statics.contains a then .error s!"link {a} is a static policy"
    else if tids.contains a then .error s!"link {a} is a template"
    else if kept.contains a then .error s!"link {a} is a link"
    else freshCheck statics tids kept as

/-- The checks on the ids: every id of `R` is a link of the compiled policy set, and the ids
    of `A` are pairwise distinct and none is the id of a static policy, a
    template or a link that is kept. -/
public def relinkCheck (sp : Split) (A : TemplateLinkedPolicies) (R : List PolicyID) :
    Except String Unit := do
  let rows := sp.links.rows
  R.forM fun r =>
    if rows.any (·.id == r) then .ok () else .error s!"link {r} is not in the compiled policy set"
  let ns := sp.policies.length - rows.length
  freshCheck ((sp.policies.take ns).map (·.1)) (sp.links.templates.map (·.id))
    ((rows.filter fun r => !R.contains r.id).map (·.id)) (A.map (·.id))

/-- The row of the added link `a`: the index of the first template of its id, and
    the uids of the template's slots. Fails if the template is not found, a slot
    is not bound, a uid is not valid (`uidValidIn`), or the types of the uids are
    not in the link types of the template. -/
public def addedRow (ts : List RawTemplate) (lt : List (List SlotID × List (List EntityType)))
    (cs : Schema.CompiledSchema) (a : TemplateLinkedPolicy) : Except String PLink := do
  let some i := ts.findIdx? (·.id == a.templateId)
    | .error s!"templateId {a.templateId} not found"
  let some (slots, sigs) := lt[i]?
    | .error s!"templateId {a.templateId}: no link types"
  let uids ← slots.mapM fun s => match a.slotEnv.find? s with
    | some u => .ok u
    | none => .error s!"link {a.id}: missing binding for slot {s}"
  uids.forM fun u =>
    if Schema.uidValidIn cs u then .ok () else .error s!"link {a.id}: {reprStr u} is not a valid uid"
  if sigs.contains (uids.map (·.ty)) then .ok { id := a.id, tpl := i, uids }
  else .error s!"link {a.id} is not valid"

/-! ### Writing the compiled policy set -/

def encRawTemplate (b : ByteArray) (t : RawTemplate) : Except String ByteArray := do
  let b ← Wire.str b t.id
  let b := pushU8 (pushU8 (pushU8 b (Wire.effectCode t.effect)) (Wire.slotTestCode t.ptest))
    (Wire.slotTestCode t.rtest)
  let b ← Wire.u32 b t.block.size
  .ok (pushBytes b t.block)

def encRow (b : ByteArray) (r : PLink) : Except String ByteArray := do
  let b ← Wire.str b r.id
  let b ← Wire.u32 b r.tpl
  r.uids.foldlM (fun b u => do Wire.str (← Wire.str b (encName u.ty)) u.eid) b

/-- The links section: the digest `d`, the templates, the rows, then the
    forbids program's bytes. -/
def encodeRawLinks (d : ByteArray) (ts : List RawTemplate) (rows : List PLink)
    (forbids : ByteArray) : Except String ByteArray := do
  if d.size ≠ Wire.hashSize then
    throw s!"a links digest of {d.size} bytes, expected {Wire.hashSize}"
  let b ← Wire.u32 (pushBytes ByteArray.empty d) ts.length
  let b ← ts.foldlM encRawTemplate b
  let b ← Wire.u32 b rows.length
  let b ← rows.foldlM encRow b
  .ok (pushBytes b forbids)

/-- The policy table: the number of entries, then each id and effect. -/
def encodeHeader (b : ByteArray) (ps : List (PolicyID × Effect)) : Except String ByteArray := do
  let b ← Wire.u32 b ps.length
  ps.foldlM (fun b (id, e) => do .ok (pushU8 (← Wire.str b id) (Wire.effectCode e))) b

/-- Relink the compiled policy set `art`, whose compiled schema is `cesc`: remove the links
    of ids in `R`, then add the links `A`, after the others. `H` is the hash of
    the links digest (SHA-256 in `cedarc`). Fails, as `Wire.encodePolicySet`, if the result has
    more than `policySetMax` bytes. -/
public def compileRelink (H : ByteArray → ByteArray) (art cesc : ByteArray)
    (A : TemplateLinkedPolicies) (R : List PolicyID) : Except String ByteArray := do
  let sp ← splitPolicySet art
  let some (_, lts) := sp.md.sections.find? (·.1 == Wire.sectionLinkTypes)
    | throw "no linkTypes section: the compiled policy set cannot be relinked"
  let ts := sp.links.templates
  let lt ← decodeLinkTypes lts ts
  let (sid, cs) ← Schema.decodeSchema cesc
  unless sid.data == sp.md.schemaId.data do throw "the compiled schema is for another schema"
  relinkCheck sp A R
  let added ← A.mapM (addedRow ts lt cs)
  let rows := sp.links.rows.filter (fun r => !R.contains r.id) ++ added
  let di ← Wire.linksDigestInputRows (← rows.mapM fun r => match ts[r.tpl]? with
    | some t => .ok (r.id, t.id, r.uids)
    | none => .error s!"link {r.id}: template index {r.tpl} out of range")
  let links ← encodeRawLinks (H di) ts rows sp.links.forbids
  let ns := sp.policies.length - sp.links.rows.length
  let header := sp.policies.take ns ++ rows.map fun r => (r.id, rowEffect ts r)
  let b ← Wire.encodeMetadata "CEPA".toUTF8
    { sp.md with sections := sp.md.sections ++ [(Wire.sectionLinks, links)] }
  let b ← encodeHeader b header
  Wire.checkPolicySetSize (pushBytes (pushU8 b (Wire.kindCode sp.kind)) sp.prog)

end Cedarc
