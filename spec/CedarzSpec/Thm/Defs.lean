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
  CedarzSpec.Thm.Defs — what the soundness theorem of the symbolic VM talks
  about (docs/symbolic-vm-design.md §10).

  * `WF σ t`: the knowledge a hole carries agrees with `σ`: a `uidh n ty` is a
    UID of type `ty`, an `orec n fs` a record with the fields `fs`.
    Hereditary through record fields and the branches of an `ite`, which the
    VM reads.
  * `Consistent σ es preq pst req`: the concrete input `(req, es)`, with `σ`
    the value of each hole, is one of the inputs the partial input
    `(preq, pst)` describes.
  * `Rep σ es s cs`: the symbolic state `s` evaluates to the concrete state
    `cs` of the program machine (`ProgSem`).
  * `FactsHold σ es facts`: each fact `(t, b)` holds: `t` evaluates to the
    boolean `b`.
-/
module

public import CedarzSpec.Exec
public import CedarxSpec.Semantics.ProgSem
public import CedarxSpec.Exec.Load
public import CedarzSpec.Thm.Erase

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

mutual
public def WF (σ : Nat → Value) (es : Entities) : Term → Prop
  | .uidh n ty => ∃ eid, σ n = .prim (.entityUID { ty, eid })
  | .orec n fs =>
    (∃ m, σ n = .record m ∧ ∀ k t, (k, t) ∈ fs → m.find? k = some (t.eval σ es)) ∧
    WFFields σ es fs
  | .record fs => WFFields σ es fs
  | .ite _ x y => WF σ es x ∧ WF σ es y
  | _ => True

public def WFFields (σ : Nat → Value) (es : Entities) : List (String × Term) → Prop
  | [] => True
  | (_, t) :: fs => WF σ es t ∧ WFFields σ es fs
end

/-- One listed entity of the partial store against the entities. -/
public structure EntOK (σ : Nat → Value) (es : Entities) (u : EntityUID) (pe : PEntity) : Prop where
  exists_ : ∀ b, pe.exists? = some b → es.contains u = b
  attrs : ∀ d, es.find? u = some d → ∀ a t, (a, t) ∈ pe.attrs →
    ∃ v, d.attrs.find? a = some v ∧ t.eval σ es = erase v
  attrsWF : ∀ a t, (a, t) ∈ pe.attrs → WF σ es t
  attrsClosed : ∀ d, es.find? u = some d → pe.attrsOpen = false →
    ∀ a, d.attrs.contains a = true → ∃ t, (a, t) ∈ pe.attrs
  tags : ∀ d, es.find? u = some d → ∀ a t, (a, t) ∈ pe.tags →
    ∃ v, d.tags.find? a = some v ∧ t.eval σ es = erase v
  tagsWF : ∀ a t, (a, t) ∈ pe.tags → WF σ es t
  tagsClosed : ∀ d, es.find? u = some d → pe.tagsOpen = false →
    ∀ a, d.tags.contains a = true → ∃ t, (a, t) ∈ pe.tags
  anc : ∀ d, es.find? u = some d → ∀ v ∈ pe.ancestors, d.ancestors.contains v = true
  ancClosed : ∀ d, es.find? u = some d → pe.ancOpen = false →
    ∀ v, d.ancestors.contains v = true → v ∈ pe.ancestors

/-- The partial store against the entities: each listed entity agrees with
    them, an unlisted one does not exist in a closed store, and the entities
    pass the checks of the compiled schema the store carries. -/
public structure StoreOK (σ : Nat → Value) (es : Entities) (st : PStore) : Prop where
  listed : ∀ u pe, st.ents.find? u = some pe → EntOK σ es u pe
  unlisted : ∀ u, st.ents.find? u = none → st.isOpen = false → es.find? u = none
  schema : ∀ cs, st.schema = some cs → Cedarc.Schema.checkEntities cs es = true

/-- The concrete input `(req, es)` is described by the partial input
    `(preq, pst)`, with `σ` the value of each hole. -/
public structure Consistent (σ : Nat → Value) (es : Entities) (preq : PRequest) (pst : PStore)
    (req : Request) : Prop where
  req : ∀ v, (preq.var v).eval σ es = varValue req v
  reqWF : ∀ v, WF σ es (preq.var v)
  store : StoreOK σ es pst

/-- A status byte as the symbolic VM holds it. -/
public def slotV (k : UInt8) : Value := .prim (.int (Int64.ofInt k.toNat))

public def FactsHold (σ : Nat → Value) (es : Entities) (facts : List (Term × Bool)) : Prop :=
  ∀ f ∈ facts, f.1.eval σ es = .prim (.bool f.2)

/-- The guard of `s` holds. -/
public def Holds (σ : Nat → Value) (es : Entities) (s : SState) : Prop :=
  FactsHold σ es s.facts ∧ valBool (s.rest.eval σ es) = true

/-- The symbolic state `s` evaluates to the concrete state `cs`. -/
public structure Rep (σ : Nat → Value) (es : Entities) (s : SState) (cs : PState) : Prop where
  pc : cs.pc = s.pc
  stack : cs.stack = s.stack.map (·.eval σ es)
  stackWF : ∀ t ∈ s.stack, WF σ es t
  res : s.res.toList.map (·.eval σ es) = cs.res.toList.map slotV
  hnd : cs.hnd = s.hnd
  err : s.err.eval σ es = slotV cs.err
  /-- Every value on the concrete stack is a fixed point of `erase`. -/
  erased : ∀ v ∈ cs.stack, Erased v

/-- The status byte of a slot value. -/
public def toSlot : Value → UInt8
  | .prim (.int i) => i.toInt.toNat.toUInt8
  | _ => 0

/-- The outcome of a leaf on a concrete input. -/
public def _root_.Cedarz.Leaf.evalOut (σ : Nat → Value) (es : Entities) (l : Leaf) : POut :=
  match l.out with
  | .done res => .done (res.map fun t => toSlot (t.eval σ es))
  | .err e => .err e
  | .ok t => .ok (t.eval σ es)

/-- The guard of a leaf holds. -/
public def _root_.Cedarz.Leaf.Holds (σ : Nat → Value) (es : Entities) (l : Leaf) : Prop :=
  valBool (l.guard.eval σ es) = true

/-- The states the program machine reaches from `s₀`. -/
public inductive Reach (env : Env) (s₀ : PState) : PState → Prop where
  | refl : Reach env s₀ s₀
  | step {s s' : PState} : Reach env s₀ s → ProgSem.pstep env s = .next s' → Reach env s₀ s'

/-- The context of the symbolic VM on the packed form of `c`, against the
    environment of the program machine on `c`. -/
public structure CtxOK (σ : Nat → Value) (c : CompiledProg) (req : Request) (es : Entities)
    (ctx : Ctx) : Prop where
  prog : ctx.prog = c.instrs.map (toPInstr (seedLits c.lits).2)
  arena : ctx.arena = (seedLits c.lits).1
  fits : (seedLits c.lits).1.data.size < UInt32.size
  cons : Consistent σ es ctx.req ctx.store req

end Cedarz.Thm
