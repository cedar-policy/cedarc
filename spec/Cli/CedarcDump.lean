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
  cedarc-dump — print the intermediate results of the Lean cedarc, for the differential
  tests of the Rust port (`docs/CEDARC_RUST.md`).

      cedarc-dump --typing <input.pb>
      cedarc-dump --ir full|decision <input.pb>
      cedarc-dump --schema-id <input.pb>

  The input is the protobuf `ValidationRequest` `cedarc` reads. `--typing` prints
  `typePolicies` (`CedarcSpec/Exec/Policy.lean:111`) of the static policies of
  `TInput.ofProto`, with the schema of the request. `--ir` prints the structured code
  `fullProg` (in the mode `.dispatch` of `compileSetT`) or `decisionProg`
  (`CedarcSpec/Exec/Authorizer.lean:94-116`) passes to `compileProg` for those policies,
  with the number of result slots and the id and effect of each policy. `--schema-id`
  prints the schema id `cedarc` writes in the metadata (`Cli/Cedarc.lean`): the
  lowercase hex of `SHA-256(Schema.tablesOf schema)`, or 64 zeros if `tablesOf` fails.
  `cedarc/src/dump.rs` prints the Rust kernel's values in the same format. Exit code 0
  when the result is printed (also when `typePolicies` fails), 1 on a usage or parse error
  (message on stderr).

  Format. The output is `error` and a newline if `typePolicies` fails, otherwise `ok` and a
  newline, then one line per policy holding its `MTypedExpr`. A value is an atom, a list
  `[v1 v2 ...]` or a node `(tag v1 v2 ...)`, separated by one space. Tags and atoms are the
  Lean constructor names. A string is `x` followed by the lowercase hex of its UTF-8 bytes
  (`x` alone for the empty string), so that no escaping can differ. An integer (`Int64`,
  or the code point of a `Char`) is in decimal, with `-` if negative. A `Bool` is `true` or
  `false`.

      name    (name <id> [<path>...])
      uid     (uid <name> <eid>)
      prim    (bool <b>) | (int <i>) | (string <s>) | (entityUID <uid>)
      var     principal | action | resource | context
      pat     star | (justChar <code point>)
      unop    not | neg | isEmpty | (like [<pat>...]) | (is <name>)
      binop   eq | mem | hasTag | getTag | less | lessEq | add | sub | mul | contains
              | containsAll | containsAny
      extfun  decimal | lessThan | ... | toDays (the constructors of `ExtFun`)
      expr    (lit <prim>) | (var <var>) | (ite <expr> <expr> <expr>) | (and <expr> <expr>)
              | (or <expr> <expr>) | (unaryApp <unop> <expr>) | (binaryApp <binop> <expr> <expr>)
              | (getAttr <expr> <s>) | (hasAttr <expr> <s>) | (extHasAttr <expr> <s> [<s>...])
              | (set [<expr>...]) | (record [(<s> <expr>)...]) | (call <extfun> [<expr>...])
      type    (bool anyBool|tt|ff) | int | string | (entity <name>) | (set <type>)
              | (record [(<s> required|optional <type>)...])
              | (ext ipAddr|decimal|datetime|duration)
      read    (<expr> <s>)
      slim    (slim <type> <safe> none|(some [<read>...]) [<read>...])
      ann     dead | error | <slim>
      mexpr   as expr with the children `mexpr`s, and the list of the node's `ann`s as the
              last argument: (lit <prim> [<ann>...]), (and <mexpr> <mexpr> [<ann>...]), ...
      code    (expr <expr> <mexpr>) | (actionEq <uid>) | (uidIn <var> [<uid>...] <code> <code>)
              | (typeIs <var> <name> <code> <code>) | (lit <b>) | (pick <n>) | (setRes <n>)
              | (setErr <n>) | (seq <code> <code>) | (cond <code> <code>)
              | (handle <code> <code>) | (guard <expr> <mexpr> <code>) | halt | skip

  The `--ir` output is `error` and a newline if `typePolicies` fails, otherwise four lines:
  `ok`, `nres <n>`, `policies [(<s> permit|forbid)...]` and `code <code>`.
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput
import Cli.Sha256

namespace CedarcDump

open Cedar.Spec Cedar.Validation Cedarc.Merged

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def str (s : String) : String :=
  s.toUTF8.data.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) "x"

def list (xs : List String) : String := "[" ++ " ".intercalate xs ++ "]"

def bool (b : Bool) : String := if b then "true" else "false"

def name (n : Name) : String := s!"(name {str n.id} {list (n.path.map str)})"

def uid (u : EntityUID) : String := s!"(uid {name u.ty} {str u.eid})"

def prim : Prim → String
  | .bool b => s!"(bool {bool b})"
  | .int i => s!"(int {i.toInt})"
  | .string s => s!"(string {str s})"
  | .entityUID u => s!"(entityUID {uid u})"

def var : Var → String
  | .principal => "principal"
  | .action => "action"
  | .resource => "resource"
  | .context => "context"

def patElem : PatElem → String
  | .star => "star"
  | .justChar c => s!"(justChar {c.val})"

def unaryOp : UnaryOp → String
  | .not => "not"
  | .neg => "neg"
  | .isEmpty => "isEmpty"
  | .like p => s!"(like {list (p.map patElem)})"
  | .is n => s!"(is {name n})"

def binaryOp : BinaryOp → String
  | .eq => "eq"
  | .mem => "mem"
  | .hasTag => "hasTag"
  | .getTag => "getTag"
  | .less => "less"
  | .lessEq => "lessEq"
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .contains => "contains"
  | .containsAll => "containsAll"
  | .containsAny => "containsAny"

def extFun : ExtFun → String
  | .decimal => "decimal"
  | .lessThan => "lessThan"
  | .lessThanOrEqual => "lessThanOrEqual"
  | .greaterThan => "greaterThan"
  | .greaterThanOrEqual => "greaterThanOrEqual"
  | .ip => "ip"
  | .isIpv4 => "isIpv4"
  | .isIpv6 => "isIpv6"
  | .isLoopback => "isLoopback"
  | .isMulticast => "isMulticast"
  | .isInRange => "isInRange"
  | .datetime => "datetime"
  | .duration => "duration"
  | .offset => "offset"
  | .durationSince => "durationSince"
  | .toDate => "toDate"
  | .toTime => "toTime"
  | .toMilliseconds => "toMilliseconds"
  | .toSeconds => "toSeconds"
  | .toMinutes => "toMinutes"
  | .toHours => "toHours"
  | .toDays => "toDays"

mutual

def expr : Expr → String
  | .lit p => s!"(lit {prim p})"
  | .var v => s!"(var {var v})"
  | .ite a b c => s!"(ite {expr a} {expr b} {expr c})"
  | .and a b => s!"(and {expr a} {expr b})"
  | .or a b => s!"(or {expr a} {expr b})"
  | .unaryApp op a => s!"(unaryApp {unaryOp op} {expr a})"
  | .binaryApp op a b => s!"(binaryApp {binaryOp op} {expr a} {expr b})"
  | .getAttr a s => s!"(getAttr {expr a} {str s})"
  | .hasAttr a s => s!"(hasAttr {expr a} {str s})"
  | .extHasAttr a s ss => s!"(extHasAttr {expr a} {str s} {list (ss.map str)})"
  | .set xs => s!"(set {list (exprs xs)})"
  | .record axs => s!"(record {list (exprFields axs)})"
  | .call f xs => s!"(call {extFun f} {list (exprs xs)})"

def exprs : List Expr → List String
  | [] => []
  | x :: xs => expr x :: exprs xs

def exprFields : List (Attr × Expr) → List String
  | [] => []
  | (a, x) :: axs => s!"({str a} {expr x})" :: exprFields axs

end

def boolType : BoolType → String
  | .anyBool => "anyBool"
  | .tt => "tt"
  | .ff => "ff"

def extType : ExtType → String
  | .ipAddr => "ipAddr"
  | .decimal => "decimal"
  | .datetime => "datetime"
  | .duration => "duration"

mutual

/-- `CedarType` nests through `Map` and `Qualified`, so the printer is a mutual definition over
the list of attributes of a record. -/
def cty : CedarType → String
  | .bool b => s!"(bool {boolType b})"
  | .int => "int"
  | .string => "string"
  | .entity n => s!"(entity {name n})"
  | .set t => s!"(set {cty t})"
  | .record ⟨kvs⟩ => s!"(record {list (ctyFields kvs)})"
  | .ext x => s!"(ext {extType x})"

def ctyFields : List (Attr × Qualified CedarType) → List String
  | [] => []
  | (a, .required t) :: r => s!"({str a} required {cty t})" :: ctyFields r
  | (a, .optional t) :: r => s!"({str a} optional {cty t})" :: ctyFields r

end

def read (r : Expr × Attr) : String := s!"({expr r.1} {str r.2})"

def slim (s : Slim) : String :=
  let reads := match s.reads with
    | none => "none"
    | some rs => s!"(some {list (rs.map read)})"
  s!"(slim {cty s.ty} {bool s.safe} {reads} {list (s.guards.map read)})"

def ann : Ann → String
  | none => "dead"
  | some (.error ()) => "error"
  | some (.ok s) => slim s

def anns (as : List Ann) : String := list (as.map ann)

mutual

def mexpr : MTypedExpr → String
  | .lit p as => s!"(lit {prim p} {anns as})"
  | .var v as => s!"(var {var v} {anns as})"
  | .ite a b c as => s!"(ite {mexpr a} {mexpr b} {mexpr c} {anns as})"
  | .and a b as => s!"(and {mexpr a} {mexpr b} {anns as})"
  | .or a b as => s!"(or {mexpr a} {mexpr b} {anns as})"
  | .unaryApp op a as => s!"(unaryApp {unaryOp op} {mexpr a} {anns as})"
  | .binaryApp op a b as => s!"(binaryApp {binaryOp op} {mexpr a} {mexpr b} {anns as})"
  | .getAttr a s as => s!"(getAttr {mexpr a} {str s} {anns as})"
  | .hasAttr a s as => s!"(hasAttr {mexpr a} {str s} {anns as})"
  | .extHasAttr a s ss as => s!"(extHasAttr {mexpr a} {str s} {list (ss.map str)} {anns as})"
  | .set xs as => s!"(set {list (mexprs xs)} {anns as})"
  | .record axs as => s!"(record {list (mexprFields axs)} {anns as})"
  | .call f xs as => s!"(call {extFun f} {list (mexprs xs)} {anns as})"

def mexprs : List MTypedExpr → List String
  | [] => []
  | x :: xs => mexpr x :: mexprs xs

def mexprFields : List (Attr × MTypedExpr) → List String
  | [] => []
  | (a, x) :: axs => s!"({str a} {mexpr x})" :: mexprFields axs

end

/-- The `--typing` output for a result of `typePolicies`. -/
def typing : Except String (List MTypedExpr) → String
  | .error _ => "error\n"
  | .ok ms => ms.foldl (fun acc m => acc ++ mexpr m ++ "\n") "ok\n"

/-- `c` printed after `acc`; the accumulator keeps the printing linear in the size of `c`. -/
def code (acc : String) : Cedarc.IR.Code → String
  | .expr m => acc ++ s!"(expr {mexpr m})"
  | .actionEq u => acc ++ s!"(actionEq {uid u})"
  | .uidIn v us t e => code (code (acc ++ s!"(uidIn {var v} {list (us.map uid)} ") t ++ " ") e ++ ")"
  | .typeIs v n t e => code (code (acc ++ s!"(typeIs {var v} {name n} ") t ++ " ") e ++ ")"
  | .lit b => acc ++ s!"(lit {bool b})"
  | .pick d => acc ++ s!"(pick {d})"
  | .setRes k => acc ++ s!"(setRes {k})"
  | .setErr k => acc ++ s!"(setErr {k})"
  | .seq a b => code (code (acc ++ "(seq ") a ++ " ") b ++ ")"
  | .cond a b => code (code (acc ++ "(cond ") a ++ " ") b ++ ")"
  | .handle a b => code (code (acc ++ "(handle ") a ++ " ") b ++ ")"
  | .guard m t => code (acc ++ s!"(guard {mexpr m} ") t ++ ")"
  | .halt => acc ++ "halt"
  | .skip => acc ++ "skip"

def policy (p : Policy) : String :=
  s!"({str p.id} {match p.effect with | .permit => "permit" | .forbid => "forbid"})"

/-- The `--ir` output for the policies `ps`: the code of `fullProg` (`full`) or of
    `decisionProg`, without `compileProg`. -/
def ir (full : Bool) (ps : Policies) (schema : Schema) : String :=
  match Cedarc.typePolicies ps schema with
  | .error _ => "error\n"
  | .ok ms =>
    let (nres, c) := if full
      then (ps.length, Cedarc.Steps.fullCode schema.environments .dispatch ps ms)
      else (1, Cedarc.Steps.decisionCode schema.environments ps ms)
    code s!"ok\nnres {nres}\npolicies {list (ps.map policy)}\ncode " c ++ "\n"

/-- The `--schema-id` output. -/
def schemaId (schema : Schema) : String :=
  let h := match Cedarc.Schema.tablesOf schema with
    | .ok t => Cli.Sha256.hash t
    | .error _ => ByteArray.mk (Array.replicate 32 0)
  (str' h.data.toList) ++ "\n"
where str' (bs : List UInt8) : String :=
  bs.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) ""

end CedarcDump

def usage : String :=
  "usage: cedarc-dump --typing <input.pb> | --ir full|decision <input.pb> | --schema-id <input.pb>"

/-- The request in `inp` and its static policies, or a message on stderr. -/
def readInput (inp : String) : IO (Option (Cedarc.ValidationRequestT × Cedar.Spec.Policies)) := do
  let bytes ← IO.FS.readBinFile inp
  match (Proto.Message.interpret? bytes : Except String Cedarc.ValidationRequestT) with
  | .error e =>
    IO.eprintln s!"cedarc-dump: cannot parse {inp}: {e}"
    return none
  | .ok v =>
    match Cedarc.TInput.ofProto v.policies with
    | .error e =>
      IO.eprintln s!"cedarc-dump: {e}"
      return none
    | .ok ti => return some (v, ti.statics)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--typing", inp] =>
    let some (v, ps) ← readInput inp | return 1
    IO.print (CedarcDump.typing (Cedarc.typePolicies ps v.schema))
    return 0
  | ["--ir", k, inp] =>
    let some full := (match k with | "full" => some true | "decision" => some false | _ => none)
      | IO.eprintln usage; return 1
    let some (v, ps) ← readInput inp | return 1
    IO.print (CedarcDump.ir full ps v.schema)
    return 0
  | ["--schema-id", inp] =>
    let some (v, _) ← readInput inp | return 1
    IO.print (CedarcDump.schemaId v.schema)
    return 0
  | _ =>
    IO.eprintln usage
    return 1
