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
import CedarcProofs.CompleteEncoderAsmBasic
import CedarcProofs.CompleteEncoderLeanWire
import CedarcProofs.CompleteTypingSize
import CedarcProofs.CompleteSchemaSize

/-!
# Sizes of the input and atom measures of the generated code

We define the sizes of a compiler input by which the size lemmas of round 3 bound the generated
code and its encoding.

An *atom* is a part of a term whose size is written to the output as one piece: a string, an
entity uid, an entity type name, a pattern, or the number of elements of a set, record or call
(which `mkSet`, `mkRecord` and the extension instructions write). The *atom measure* of a term is
the largest size of an atom of the term, and 0 if the term has none.

* `strAtom s` is the number of UTF-8 bytes of `s`; `uidAtom u` is the size of the key of the
  uid literal `u` (`litKeySize`); `tyAtom ety` is the number of bytes of the encoded name of the
  entity type `ety`.
* `exprAtomMax e` is the atom measure of a Lean `Expr`, and `mAtomMax m` that of the expression
  of a merged typing (its annotations are not written to the output).
* `codeAtomMax c` is the atom measure of IR code: the atoms of its expressions, of the uids of
  its `actionEq` and `uidIn` nodes, of the entity types of its `typeIs` nodes, and the number of
  uids of the `uidIn` nodes below each `uidIn` node (`uidCount`), which bounds the table of a
  `jmpAct`.
* `instrAtomMax i` and `litAtomMax l` are the atom measures of a bytecode instruction and of a
  literal of the literal table; `instrTargets i` lists the jump targets of an instruction.
* `schemaAtomMax s`, `etsAtomMax ets`, `envsAtomMax envs` are the atom measures of a schema, of
  its entity part and of a list of request environments.
* `templateSize t`, `templateAtomMax t`, `linkAtomMax inp`, `idsAtomMax inp`,
  `polAtomMax ps` and `inputAtomMax inp s` measure the policies, templates and links of an input.

`AsmAtomBound` states that the assembler `IR.asm` produces instructions and literals whose atoms
are at most the atom measure of the code, and jump targets at most the length of the code. It is
proved by the assembler piece and taken as a hypothesis by the encoder piece.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarc Cedarc.IR

namespace CedarcProofs

/-! ### Atoms -/

/-- Returns the number of UTF-8 bytes of the string `s`. -/
def strAtom (s : String) : Nat := s.toUTF8.size

/-- Returns the size of the key of the uid `u`: the bytes of the encoded name of its type and of
    its eid, each with a 4-byte length. -/
def uidAtom (u : EntityUID) : Nat :=
  (Cedarx.Packed.encName u.ty).toUTF8.size + u.eid.toUTF8.size + 8

/-- Returns the number of bytes of the encoded name of the entity type `ety`. -/
def tyAtom (ety : EntityType) : Nat := (Cedarx.Packed.encName ety).toUTF8.size

/-- The atom measure of an IP address literal, a constant above the size of its encoding. -/
def ipAtom : Nat := 40

/-- Returns the atom measure of a primitive literal: the size of a string or of an entity uid. -/
def primAtom : Prim → Nat
  | .string s => strAtom s
  | .entityUID u => uidAtom u
  | _ => 0

/-- Returns the atom measure of a unary operator: the wire size of the pattern of `like`, the
    size of the entity type of `is`. -/
def unaryAtom : UnaryOp → Nat
  | .like p => wPat p
  | .is ety => tyAtom ety
  | _ => 0

/-- Returns the atom measure of an extension function name: `ipAtom` for `ip`, whose argument is
    folded into an IP address literal, and 0 for the others. -/
def callAtom : ExtFun → Nat
  | .ip => ipAtom
  | _ => 0

mutual
/-- Returns the atom measure of the expression `e`: the largest of the sizes of its string and
    entity uid literals, of its attribute names, of the patterns and entity types of its unary
    operators, of `callAtom` of its extension calls, and of the number of elements of each set,
    record, call and `extHasAttr` list; 0 when `e` has none. -/
def exprAtomMax : Expr → Nat
  | .lit p => primAtom p
  | .var _ => 0
  | .ite a b c => max (exprAtomMax a) (max (exprAtomMax b) (exprAtomMax c))
  | .and a b | .or a b | .binaryApp _ a b => max (exprAtomMax a) (exprAtomMax b)
  | .unaryApp op a => max (unaryAtom op) (exprAtomMax a)
  | .getAttr a k | .hasAttr a k => max (strAtom k) (exprAtomMax a)
  | .extHasAttr a k ks =>
    max (exprAtomMax a) (max (strAtom k) (max ks.length (ks.foldr (fun p n => max (strAtom p) n) 0)))
  | .set xs => max xs.length (exprsAtomMax xs)
  | .record axs => max axs.length (attrsAtomMax axs)
  | .call f xs => max (callAtom f) (max xs.length (exprsAtomMax xs))
/-- Returns the largest `exprAtomMax` of the expressions of `xs`. -/
def exprsAtomMax : List Expr → Nat
  | [] => 0
  | x :: xs => max (exprAtomMax x) (exprsAtomMax xs)
/-- Returns the largest of `strAtom` of the keys and `exprAtomMax` of the values of `axs`. -/
def attrsAtomMax : List (Attr × Expr) → Nat
  | [] => 0
  | (k, x) :: axs => max (strAtom k) (max (exprAtomMax x) (attrsAtomMax axs))
end

/-- Returns the atom measure of the expression of the merged typing `m`. -/
def mAtomMax (m : Merged.MTypedExpr) : Nat := exprAtomMax (Merged.MTypedExpr.untyped m)

/-- Returns the atom measure of the IR code `c`: the largest `mAtomMax` of its `expr` and `guard`
    expressions, `uidAtom` of the uids of its `actionEq` and `uidIn` nodes, `tyAtom` of the entity
    types of its `typeIs` nodes, and `uidCount` of each of its `uidIn` nodes; 0 when it has none. -/
def codeAtomMax : Code → Nat
  | .expr m => mAtomMax m
  | .actionEq u => uidAtom u
  | .uidIn v us t e =>
    max (uidCount (.uidIn v us t e))
      (max (us.foldr (fun u n => max (uidAtom u) n) 0) (max (codeAtomMax t) (codeAtomMax e)))
  | .typeIs _ ety t e => max (tyAtom ety) (max (codeAtomMax t) (codeAtomMax e))
  | .cond t e | .seq t e | .handle t e => max (codeAtomMax t) (codeAtomMax e)
  | .guard m t => max (mAtomMax m) (codeAtomMax t)
  | _ => 0

/-- Returns the atom measure of a literal of the literal table: the size of a string, the size
    of the key of a uid, `ipAtom` for an IP address. -/
def litAtomMax : Cedarx.Lit → Nat
  | .str s => strAtom s
  | .uid u => uidAtom u
  | .ip _ => ipAtom

/-- Returns the largest `litAtomMax` of the literals of `L`. -/
def litsAtomMax (L : Array Cedarx.Lit) : Nat := L.toList.foldr (fun l n => max (litAtomMax l) n) 0

/-- Returns the atom measure of the instruction `i`: the size of the entity type of `isType`, of
    the pattern of `like`, of the attribute names of `getAttr`, `hasAttr`, `hasAttrs` and
    `mkRecord`, and the lengths of the lists it writes (`hasAttrs`, `mkRecord`, the table of
    `jmpAct`), the count of `mkSet` and the operand count of `isInRange`; 0 for the others. Jump
    targets, literal indices, slots and stack depths are not atoms. -/
def instrAtomMax : Cedarx.Instr → Nat
  | .isType ety => tyAtom ety
  | .like p => wPat p
  | .getAttr a _ | .hasAttr a => strAtom a
  | .hasAttrs a ks => max (strAtom a) (max ks.length (ks.foldr (fun p n => max (strAtom p) n) 0))
  | .mkSet n => n
  | .mkRecord ks => max ks.length (ks.foldr (fun p n => max (strAtom p) n) 0)
  | .ext (.isInRange n) => n
  | .jmpAct _ tbl _ => tbl.length
  | _ => 0

/-- Returns the jump targets of the instruction `i`: the target of `jmp`, `jmpIfFalse`,
    `jmpIfTrue` and `tryBeg`, and the targets of the table and the default target of `jmpAct`. -/
def instrTargets : Cedarx.Instr → List Nat
  | .jmp t | .jmpIfFalse t | .jmpIfTrue t | .tryBeg t => [t]
  | .jmpAct _ tbl d => d :: tbl.map (·.2)
  | _ => []

/-- The atoms of the instructions and of the literal table that `IR.asm #[] 0 c` produces are at
    most `codeAtomMax c`, and every jump target of an instruction is at most the number of
    instructions. -/
def AsmAtomBound : Prop :=
  ∀ (c : Code) (L : Array Cedarx.Lit) (code : List Cedarx.Instr),
    IR.asm #[] 0 c = .ok (L, code) →
      (∀ i ∈ code, instrAtomMax i ≤ codeAtomMax c) ∧
      (∀ l ∈ L.toList, litAtomMax l ≤ codeAtomMax c) ∧
      (∀ i ∈ code, ∀ t ∈ instrTargets i, t ≤ code.length)

/-! ### Atoms of the schema -/

/-- Returns the atom measure of the record type `rty`: the largest `strAtom` of its attribute
    names (at the top level). -/
def recAtom (rty : RecordType) : Nat := rty.toList.foldr (fun x n => max (strAtom x.1) n) 0

/-- Returns the atom measure of the entity type `x.1` with its entry `x.2`: `tyAtom` of the type
    and of its ancestors, `uidAtom` of each enum member, and the attribute names of its type. -/
def entAtom (x : EntityType × EntitySchemaEntry) : Nat :=
  max (tyAtom x.1)
    (max (x.2.ancestors.toList.foldr (fun t n => max (tyAtom t) n) 0)
      (max
        (match x.2 with
         | .enum eids => eids.toList.foldr (fun eid n => max (uidAtom ⟨x.1, eid⟩) n) 0
         | .standard _ => 0)
        (recAtom x.2.attrs)))

/-- Returns the atom measure of the action `x.1` with its entry `x.2`: `uidAtom` of the action
    and of its ancestors, `tyAtom` of its principal and resource types, and the attribute names
    of its context type. -/
def actAtom (x : EntityUID × ActionSchemaEntry) : Nat :=
  max (uidAtom x.1)
    (max (x.2.ancestors.toList.foldr (fun u n => max (uidAtom u) n) 0)
      (max (x.2.appliesToPrincipal.toList.foldr (fun t n => max (tyAtom t) n) 0)
        (max (x.2.appliesToResource.toList.foldr (fun t n => max (tyAtom t) n) 0)
          (recAtom x.2.context))))

/-- Returns the largest `entAtom` of the entity types of `ets`. -/
def etsAtomMax (ets : EntitySchema) : Nat := ets.toList.foldr (fun x n => max (entAtom x) n) 0

/-- Returns the largest `actAtom` of the actions of `acts`. -/
def actsAtomMax (acts : ActionSchema) : Nat := acts.toList.foldr (fun x n => max (actAtom x) n) 0

/-- Returns the atom measure of the schema `s`: the largest of `etsAtomMax s.ets` and
    `actsAtomMax s.acts`. -/
def schemaAtomMax (s : Schema) : Nat := max (etsAtomMax s.ets) (actsAtomMax s.acts)

/-- Returns the atom measure of the request environment `env`: `uidAtom` of its action and
    `tyAtom` of its principal and resource types. -/
def envAtom (env : TypeEnv) : Nat :=
  max (uidAtom env.reqty.action) (max (tyAtom env.reqty.principal) (tyAtom env.reqty.resource))

/-- Returns the largest `envAtom` of the environments of `envs`. -/
def envsAtomMax (envs : List TypeEnv) : Nat := envs.foldr (fun e n => max (envAtom e) n) 0

/-! ### Sizes and atoms of policies, templates and links -/

/-- Returns the size of a scope (the value of `exprMeas` on its expression): 0 for `any`, 1 for
    `eq`, `mem` and `is`, 3 for `isMem`. -/
def scopeSize : Scope → Nat
  | .any => 0
  | .eq _ | .mem _ | .is _ => 1
  | .isMem _ _ => 3

/-- Returns the size of a scope of a template, as `scopeSize` with a slot counted as a uid. -/
def scopeTSize : ScopeTemplate → Nat
  | .any => 0
  | .eq _ | .mem _ | .is _ => 1
  | .isMem _ _ => 3

/-- Returns the size of an action scope: `scopeSize` of a scope, the number of uids plus 2 for
    `actionInAny`. -/
def actionScopeSize : ActionScope → Nat
  | .actionScope s => scopeSize s
  | .actionInAny es => es.length + 2

/-- Returns the size of the conditions `cs`: for each condition, `exprMeas` of its body plus 2
    (for the negation of an `unless` and the conjunction that joins it). -/
def condSize (cs : Conditions) : Nat := (cs.map fun c => exprMeas c.body + 2).sum

/-- Returns the size of the template `t`: the sizes of its three scopes and of its conditions,
    plus 3 for the conjunctions that join them. -/
def templateSize (t : Template) : Nat :=
  scopeTSize (match t.principalScope with | .principalScope s => s) +
    actionScopeSize t.actionScope +
    scopeTSize (match t.resourceScope with | .resourceScope s => s) + condSize t.condition + 3

/-- Returns the atom measure of a uid or a slot: `uidAtom` of a uid, 0 for a slot. -/
def slotAtom : EntityUIDOrSlot → Nat
  | .entityUID u => uidAtom u
  | .slot _ => 0

/-- Returns the atom measure of a scope: `uidAtom` of its uid and `tyAtom` of its entity type. -/
def scopeAtom : Scope → Nat
  | .any => 0
  | .eq u | .mem u => uidAtom u
  | .is ety => tyAtom ety
  | .isMem ety u => max (tyAtom ety) (uidAtom u)

/-- Returns the atom measure of a scope of a template: `slotAtom` of its uid or slot and `tyAtom`
    of its entity type. -/
def scopeTAtom : ScopeTemplate → Nat
  | .any => 0
  | .eq u | .mem u => slotAtom u
  | .is ety => tyAtom ety
  | .isMem ety u => max (tyAtom ety) (slotAtom u)

/-- Returns the atom measure of an action scope: `scopeAtom` of a scope; for `actionInAny`, the
    number of uids and their `uidAtom`. -/
def actionScopeAtom : ActionScope → Nat
  | .actionScope s => scopeAtom s
  | .actionInAny es => max es.length (es.foldr (fun u n => max (uidAtom u) n) 0)

/-- Returns the largest `exprAtomMax` of the bodies of the conditions `cs`. -/
def condAtom (cs : Conditions) : Nat := cs.foldr (fun c n => max (exprAtomMax c.body) n) 0

/-- Returns the atom measure of the template `t`: the atoms of its scopes and conditions. -/
def templateAtomMax (t : Template) : Nat :=
  max (scopeTAtom (match t.principalScope with | .principalScope s => s))
    (max (actionScopeAtom t.actionScope)
      (max (scopeTAtom (match t.resourceScope with | .resourceScope s => s))
        (condAtom t.condition)))

/-- Returns the atom measure of the link `l`: `strAtom` of its id and of its template id, and
    `uidAtom` of the uids of its slots. -/
def linkAtom (l : TemplateLinkedPolicy) : Nat :=
  max (strAtom l.id)
    (max (strAtom l.templateId) (l.slotEnv.toList.foldr (fun x n => max (uidAtom x.2) n) 0))

/-- Returns the largest `linkAtom` of the links of `inp`. -/
def linkAtomMax (inp : TInput) : Nat := inp.links.foldr (fun l n => max (linkAtom l) n) 0

/-- Returns the largest `strAtom` of the ids of the static policies and of the templates of
    `inp`. -/
def idsAtomMax (inp : TInput) : Nat :=
  max (inp.statics.foldr (fun p n => max (strAtom p.id) n) 0)
    (inp.templates.foldr (fun t n => max (strAtom t.1) n) 0)

/-- Returns the largest `exprAtomMax` of the expressions of the policies `ps`. -/
def polAtomMax (ps : List Policy) : Nat := ps.foldr (fun p n => max (exprAtomMax p.toExpr) n) 0

/-- Returns the atom measure of the input `inp` over the schema `s`: the largest of
    `polAtomMax inp.statics`, `templateAtomMax` of each template, `linkAtomMax inp`,
    `idsAtomMax inp` and `schemaAtomMax s`. -/
def inputAtomMax (inp : TInput) (s : Schema) : Nat :=
  max (polAtomMax inp.statics)
    (max (inp.templates.foldr (fun t n => max (templateAtomMax t.2) n) 0)
      (max (linkAtomMax inp) (max (idsAtomMax inp) (schemaAtomMax s))))

/-! ### Elementary lemmas -/

theorem exprsAtomMax_mem {x : Expr} {xs : List Expr} (h : x ∈ xs) :
    exprAtomMax x ≤ exprsAtomMax xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [exprsAtomMax]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem attrsAtomMax_mem {k : Attr} {x : Expr} {axs : List (Attr × Expr)} (h : (k, x) ∈ axs) :
    strAtom k ≤ attrsAtomMax axs ∧ exprAtomMax x ≤ attrsAtomMax axs := by
  induction axs with
  | nil => cases h
  | cons y ys ih =>
    obtain ⟨k', x'⟩ := y
    simp only [attrsAtomMax]
    rcases List.mem_cons.1 h with h | h
    · cases h; omega
    · have := ih h; omega

theorem exprAtomMax_and (a b : Expr) :
    exprAtomMax a ≤ exprAtomMax (.and a b) ∧ exprAtomMax b ≤ exprAtomMax (.and a b) := by
  simp only [exprAtomMax]; omega

theorem exprAtomMax_binaryApp (op : BinaryOp) (a b : Expr) :
    exprAtomMax a ≤ exprAtomMax (.binaryApp op a b) ∧
      exprAtomMax b ≤ exprAtomMax (.binaryApp op a b) := by
  simp only [exprAtomMax]; omega

theorem exprAtomMax_unaryApp (op : UnaryOp) (a : Expr) :
    unaryAtom op ≤ exprAtomMax (.unaryApp op a) ∧ exprAtomMax a ≤ exprAtomMax (.unaryApp op a) := by
  simp only [exprAtomMax]; omega

theorem exprAtomMax_getAttr (a : Expr) (k : Attr) :
    strAtom k ≤ exprAtomMax (.getAttr a k) ∧ exprAtomMax a ≤ exprAtomMax (.getAttr a k) := by
  simp only [exprAtomMax]; omega

theorem exprAtomMax_hasAttr (a : Expr) (k : Attr) :
    strAtom k ≤ exprAtomMax (.hasAttr a k) ∧ exprAtomMax a ≤ exprAtomMax (.hasAttr a k) := by
  simp only [exprAtomMax]; omega

theorem exprAtomMax_extHasAttr (a : Expr) (k : Attr) (ks : List Attr) :
    exprAtomMax a ≤ exprAtomMax (.extHasAttr a k ks) ∧
      strAtom k ≤ exprAtomMax (.extHasAttr a k ks) ∧
      ks.length ≤ exprAtomMax (.extHasAttr a k ks) ∧
      (∀ k' ∈ ks, strAtom k' ≤ exprAtomMax (.extHasAttr a k ks)) := by
  simp only [exprAtomMax]
  refine ⟨by omega, by omega, by omega, fun k' hk => ?_⟩
  have := le_foldr_max_of_mem strAtom hk
  omega

theorem exprAtomMax_set (xs : List Expr) :
    xs.length ≤ exprAtomMax (.set xs) ∧ ∀ x ∈ xs, exprAtomMax x ≤ exprAtomMax (.set xs) := by
  simp only [exprAtomMax]
  refine ⟨by omega, fun x hx => ?_⟩
  have := exprsAtomMax_mem hx
  omega

theorem exprAtomMax_record (axs : List (Attr × Expr)) :
    axs.length ≤ exprAtomMax (.record axs) ∧
      ∀ k x, (k, x) ∈ axs →
        strAtom k ≤ exprAtomMax (.record axs) ∧ exprAtomMax x ≤ exprAtomMax (.record axs) := by
  simp only [exprAtomMax]
  refine ⟨by omega, fun k x hx => ?_⟩
  have := attrsAtomMax_mem hx
  omega

theorem exprAtomMax_call (f : ExtFun) (xs : List Expr) :
    callAtom f ≤ exprAtomMax (.call f xs) ∧ xs.length ≤ exprAtomMax (.call f xs) ∧
      ∀ x ∈ xs, exprAtomMax x ≤ exprAtomMax (.call f xs) := by
  simp only [exprAtomMax]
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  have := exprsAtomMax_mem hx
  omega

theorem codeAtomMax_uidIn (v : Var) (us : List EntityUID) (t e : Code) :
    uidCount (.uidIn v us t e) ≤ codeAtomMax (.uidIn v us t e) ∧
      (∀ u ∈ us, uidAtom u ≤ codeAtomMax (.uidIn v us t e)) ∧
      codeAtomMax t ≤ codeAtomMax (.uidIn v us t e) ∧
      codeAtomMax e ≤ codeAtomMax (.uidIn v us t e) := by
  simp only [codeAtomMax]
  refine ⟨by omega, fun u hu => ?_, by omega, by omega⟩
  have := le_foldr_max_of_mem uidAtom hu
  omega

theorem codeAtomMax_typeIs (v : Var) (ety : EntityType) (t e : Code) :
    tyAtom ety ≤ codeAtomMax (.typeIs v ety t e) ∧ codeAtomMax t ≤ codeAtomMax (.typeIs v ety t e) ∧
      codeAtomMax e ≤ codeAtomMax (.typeIs v ety t e) := by
  simp only [codeAtomMax]; omega

theorem codeAtomMax_cond (t e : Code) :
    codeAtomMax t ≤ codeAtomMax (.cond t e) ∧ codeAtomMax e ≤ codeAtomMax (.cond t e) := by
  simp only [codeAtomMax]; omega

theorem codeAtomMax_seq (t e : Code) :
    codeAtomMax t ≤ codeAtomMax (.seq t e) ∧ codeAtomMax e ≤ codeAtomMax (.seq t e) := by
  simp only [codeAtomMax]; omega

theorem codeAtomMax_handle (t e : Code) :
    codeAtomMax t ≤ codeAtomMax (.handle t e) ∧ codeAtomMax e ≤ codeAtomMax (.handle t e) := by
  simp only [codeAtomMax]; omega

theorem codeAtomMax_guard (m : Merged.MTypedExpr) (t : Code) :
    mAtomMax m ≤ codeAtomMax (.guard m t) ∧ codeAtomMax t ≤ codeAtomMax (.guard m t) := by
  simp only [codeAtomMax]; omega

theorem litsAtomMax_mem {L : Array Cedarx.Lit} {l : Cedarx.Lit} (h : l ∈ L.toList) :
    litAtomMax l ≤ litsAtomMax L :=
  le_foldr_max_of_mem litAtomMax h

/-- For every schema `s`, the atom measure of the request environments of `s` is at most the
    atom measure of `s`: the action and the principal and resource types of every environment
    are an action of `s` and types of its `appliesTo` lists. -/
theorem envsAtomMax_environments (s : Schema) : envsAtomMax s.environments ≤ schemaAtomMax s := by
  unfold envsAtomMax
  refine (foldr_max_le envAtom _ _).2 (fun env h => ?_)
  rw [environments_eq] at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨p, hp, rt, hrt, rfl⟩ := h
  rw [requestTypes_eq] at hrt
  simp only [List.mem_flatMap, List.mem_map] at hrt
  obtain ⟨pr, hpr, r, hr, rfl⟩ := hrt
  have h1 : actAtom p ≤ actsAtomMax s.acts := le_foldr_max_of_mem actAtom hp
  have h2 := le_foldr_max_of_mem tyAtom (l := p.2.appliesToPrincipal.toList) hpr
  have h3 := le_foldr_max_of_mem tyAtom (l := p.2.appliesToResource.toList) hr
  simp only [envAtom, envOf, rtOf, schemaAtomMax]
  simp only [actAtom] at h1
  omega

end CedarcProofs
