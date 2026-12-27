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
  CedarxSpec.Exec.Wire — the byte format of a compiled policy set,
  read by the Rust runtime, cedarx (`cedarx/kernel/src/cepa.rs`).

  A policy set is compiled once for a schema to one program
  (`Cedarc.compilePolicySet`, CedarcSpec/Exec/Authorizer.lean): the full program, whose result
  slot `i` is the status of policy `i`, or the decision program, with one
  result slot. The compiled policy set holds the metadata, the id and effect of each
  policy, in slot order, the kind of the program and the program. The program
  is correct for requests of every request environment of the schema; the
  compiled policy set does not list the environments.

  All integers are little-endian. `str` is `[u32 len][len UTF-8 bytes]`.

      cepa     := "CEPA" metadata
                  [u32 npolicies] npolicies × policy
                  u8 kind program                                   -- kind: 0 full, 1 decision
      metadata := [u32 version = 1] [32 bytes hash] [32 bytes schema id] str payload
                  [u32 nsections] nsections × section
      section  := [u32 id] [u32 len][len bytes]                     -- ids from 1, increasing
      policy   := str id, u8 effect                                 -- effect: 0 permit, 1 forbid
      program  := [u32 nres]                                        -- the number of result slots
                  [u32 arenaLen][arenaLen bytes]                    -- the seeded literal arena
                  [u32 ninstrs] ninstrs × instr

  Entity types are written as `encName` (`Exec/Arena.lean`). The literal arena
  uses the value layout of `Exec/Arena.lean`, and `pshref` refs are offsets into
  it. Each instruction is an opcode byte followed by its operands; see
  `encodeInstr` for the table. Jump targets, counts, slot indices, stack
  depths and character codes are `u32`.

  The metadata (`Metadata`) is not read by the VMs. `cedarc` writes the
  SHA-256 hash of its input file, the schema id (the SHA-256 hash of the tables
  of the compiled schema, `Cedarc.Schema.tablesOf`, which the compiled schema's
  header holds too; zeros if `tablesOf` fails on the schema) and the payload
  given with `--payload` (empty by default); the runtime returns them to its
  caller. A section is data that a later version can add without changing the
  version: a decoder skips a section it does not know, unless its id has the bit
  `sectionCritical`, and then rejects the compiled policy set.

  `cedarc` writes two sections, and only for a set with templates. The links
  section, of id `sectionLinks` (critical). The header (the policy table) then
  lists the static policies, then the links in row order with the effect of
  their template; the main program is that of the static policies (`nres` is
  the number of static policies on the full kind). The section holds

      links    := [32 bytes links digest]
                  [u32 ntemplates] ntemplates × template
                  [u32 nlinks] nlinks × row
                  [decision kind only] program                      -- the forbids program
      template := str id, u8 effect, u8 ptest, u8 rtest,            -- test: 0 none, 1 ==, 2 in
                  u32 blen, blen bytes (program)
      row      := str id, [u32 template index], k × (str type, str eid)
                                                                    -- k: tests of the template
                                                                    -- that are not 0, principal first

  with `nres = 1` in each program. The links digest is the SHA-256 of
  `linksDigestInput` of the rows (input data, not bytes of the compiled policy set).

  For a set with templates, `cedarc` also writes the link types section, of id
  `sectionLinkTypes` (not critical, before the links section):

      linkTypes := [u32 ntemplates] ntemplates × entry              -- links-section order
      entry     := k × str slot id, [u32 m] m × sig                 -- k as in a row
      sig       := k × str type                                     -- strictly increasing bytes

  The rules that keep the format stable across versions are in
  `docs/BYTECODE_DESIGN.md` §4.3.

  Nothing here is used by the theorems of this package; `cedarx/verif`
  proves the Rust decoder against it.
-/
module

public import CedarxSpec.Exec.Authorizer
public import Cedar.Spec.Template

namespace Cedarx.Packed.Wire

open Cedar.Spec

public def version : UInt32 := 1

/-- The oldest version a decoder of this version reads. A version adds
    opcodes, operands of new opcodes and sections, and never changes the
    meaning of the bytes of an older version (`docs/BYTECODE_DESIGN.md` §4.3),
    so a decoder reads every version from `minVersion` to `version`. -/
public def minVersion : UInt32 := 1

/-- The size in bytes of the hash in the metadata. -/
public def hashSize : Nat := 32

/-- The bit of a section id that marks the section as one a reader must know:
    a decoder rejects a compiled policy set with a section of an id it does not know and
    that has this bit. Version 1 defines one such section, `sectionLinks`. -/
public def sectionCritical : UInt32 := 0x80000000

/-- The links section: the templates and the links of a set with templates
    (`encodeLinks`). Critical: a decoder that does not know it would drop the
    links. Present iff the set has a template. -/
public def sectionLinks : UInt32 := 0x80000001

/-- The link types section: for each template, its slot ids and the slot types
    of its valid links (`encodeLinkTypes`, `docs/BYTECODE_DESIGN.md` §4.4). Not
    critical. `cedarc` writes it for a set with templates; the VMs do not read
    it. -/
public def sectionLinkTypes : UInt32 := 2

/-- The metadata of a compiled policy set, after its version: the hash of the compiler's
    input (`hashSize` bytes), the schema id (`hashSize` bytes: the SHA-256 hash
    of the tables of the compiled schema of the schema the program was compiled
    for, `Cedarc.Schema.tablesOf`, the id the compiled schema's header holds;
    zeros for none), a payload the compiler copies unchanged, and the sections,
    each an id and its bytes, in increasing order of the ids, which start at 1. -/
public structure Metadata where
  hash : ByteArray
  schemaId : ByteArray := ByteArray.mk (Array.replicate 32 0)
  payload : String := ""
  sections : List (UInt32 × ByteArray) := []

def u32 (b : ByteArray) (n : Nat) : Except String ByteArray :=
  if n < 4294967296 then .ok (pushU32 b n.toUInt32)
  else .error s!"value {n} does not fit in u32"

def str (b : ByteArray) (s : String) : Except String ByteArray := do
  let bs := s.toUTF8
  let b ← u32 b bs.size
  .ok (pushBytes b bs)

def varCode : Var → UInt8
  | .principal => 0
  | .action => 1
  | .resource => 2
  | .context => 3

def errCode : Error → UInt8
  | .entityDoesNotExist => 0
  | .attrDoesNotExist => 1
  | .tagDoesNotExist => 2
  | .typeError => 3
  | .arithBoundsError => 4
  | .extensionError => 5
  | .cstError _ => 5

def pattern (b : ByteArray) (p : Pattern) : Except String ByteArray := do
  let mut b ← u32 b p.length
  for e in p do
    match e with
    | .star => b := pushU8 b 0
    | .justChar c => b ← u32 (pushU8 b 1) c.val.toNat
  .ok b

def strs (b : ByteArray) (ss : List String) : Except String ByteArray := do
  let mut b ← u32 b ss.length
  for s in ss do b ← str b s
  .ok b

def optStrs (b : ByteArray) (ks : List (Option String)) : Except String ByteArray := do
  let mut b ← u32 b ks.length
  for k in ks do
    match k with
    | none => b := pushU8 b 0
    | some s => b ← str (pushU8 b 1) s
  .ok b

/-- The entries of a `jmpact` table: the ref of each UID literal, then its target (a `u32`). -/
@[expose] public def entries (b : ByteArray) : List (Ref × Nat) → Except String ByteArray
  | [] => .ok b
  | (r, t) :: es =>
    if t < 4294967296 then entries (pushU32 (pushU32 b r) t.toUInt32) es
    else .error s!"value {t} does not fit in u32"

/-- Append one instruction: opcode byte, then operands. -/
public def encodeInstr (b : ByteArray) : PInstr → Except String ByteArray
  | .pshbol v  => .ok (pushU8 (pushU8 b 0) (if v then 1 else 0))
  | .pshint i  => .ok (pushI64 (pushU8 b 1) i)
  | .pshref t r => .ok (pushU32 (pushU8 (pushU8 b 2) t) r)
  | .ldvar_ v  => .ok (pushU8 (pushU8 b 3) (varCode v))
  | .jmpalw t  => u32 (pushU8 b 4) t
  | .jmpfal t  => u32 (pushU8 b 5) t
  | .jmptru t  => u32 (pushU8 b 6) t
  | .retval    => .ok (pushU8 b 7)
  | .notbol    => .ok (pushU8 b 8)
  | .negint    => .ok (pushU8 b 9)
  | .isempt    => .ok (pushU8 b 10)
  | .istype e  => str (pushU8 b 11) e
  | .strlik p  => pattern (pushU8 b 12) p
  | .eqcell    => .ok (pushU8 b 13)
  | .lssint    => .ok (pushU8 b 14)
  | .leqint    => .ok (pushU8 b 15)
  | .addint    => .ok (pushU8 b 16)
  | .subint    => .ok (pushU8 b 17)
  | .mulint    => .ok (pushU8 b 18)
  | .inuids    => .ok (pushU8 b 19)
  | .setcon    => .ok (pushU8 b 20)
  | .setall    => .ok (pushU8 b 21)
  | .setany    => .ok (pushU8 b 22)
  | .hastag    => .ok (pushU8 b 23)
  | .gettag    => .ok (pushU8 b 24)
  | .getatr a g => do u32 (← str (pushU8 b 25) a) g
  | .hasatr a  => str (pushU8 b 26) a
  | .hasatc a as => strs (pushU8 b 27) (a :: as)
  | .mkset_ n  => u32 (pushU8 b 28) n
  | .mkrec_ ks => optStrs (pushU8 b 29) ks
  | .dtoffs    => .ok (pushU8 b 30)
  | .dtsinc    => .ok (pushU8 b 31)
  | .declss    => .ok (pushU8 b 32)
  | .decleq    => .ok (pushU8 b 33)
  | .decgtr    => .ok (pushU8 b 34)
  | .decgeq    => .ok (pushU8 b 35)
  | .dusecs    => .ok (pushU8 b 36)
  | .dumins    => .ok (pushU8 b 37)
  | .duhour    => .ok (pushU8 b 38)
  | .dudays    => .ok (pushU8 b 39)
  | .dttime    => .ok (pushU8 b 40)
  | .dtdate    => .ok (pushU8 b 41)
  | .ipisv4    => .ok (pushU8 b 42)
  | .ipisv6    => .ok (pushU8 b 43)
  | .iploop    => .ok (pushU8 b 44)
  | .ipmcst    => .ok (pushU8 b 45)
  | .iprnge n  => u32 (pushU8 b 46) n
  | .errhlt e  => if isAstError e then .ok (pushU8 (pushU8 b 47) (errCode e))
                  else .error "errhlt: a CST error has no code"
  | .setres k  => u32 (pushU8 b 48) k
  | .seterr k  => u32 (pushU8 b 49) k
  | .trybeg t  => u32 (pushU8 b 50) t
  | .tryend    => .ok (pushU8 b 51)
  | .pickst d  => u32 (pushU8 b 52) d
  | .haltpg    => .ok (pushU8 b 53)
  | .dupcel k  => u32 (pushU8 b 54) k
  | .nipcel    => .ok (pushU8 b 55)
  | .jmpact .action tbl d => do u32 (← entries (← u32 (pushU8 b 56) tbl.length) tbl) d
  | .jmpact .context _ _ => .error "jmpact on the context"
  | .jmpact v tbl d => do u32 (← entries (← u32 (pushU8 (pushU8 b 61) (varCode v)) tbl.length) tbl) d
  | .pshnum t i => .ok (pushI64 (pushU8 (pushU8 b 57) t) i)
  | .dumsec    => .ok (pushU8 b 58)

/-- Append a program: its literal arena, then its instructions. -/
public def encodeProgram (b : ByteArray) (prog : PProgram) (arena : Arena) : Except String ByteArray := do
  let mut b ← u32 b arena.data.size
  b := pushBytes b arena.data
  b ← u32 b prog.size
  for i in prog do b ← encodeInstr b i
  .ok b

def effectCode : Effect → UInt8
  | .permit => 0
  | .forbid => 1

/-- Append a packed program: its number of result slots, then `encodeProgram`. -/
public def encodeProg (b : ByteArray) (p : PProg) : Except String ByteArray := do
  let b ← u32 b p.nres
  encodeProgram b p.prog p.arena

public def kindCode : Kind → UInt8
  | .full => 0
  | .decision => 1

/-- Append the sections: each its id, then its bytes as a `u32` length and the
    bytes. -/
@[expose] public def sectionsBody (b : ByteArray) : List (UInt32 × ByteArray) → Except String ByteArray
  | [] => .ok b
  | (i, s) :: ss =>
    if s.size < 4294967296 then sectionsBody (pushBytes (pushU32 (pushU32 b i) s.size.toUInt32) s) ss
    else .error s!"a section of {s.size} bytes does not fit in u32"

/-- Append the sections: their number, then `sectionsBody`. -/
public def encodeSections (b : ByteArray) (ss : List (UInt32 × ByteArray)) :
    Except String ByteArray := do
  sectionsBody (← u32 b ss.length) ss

/-- Append the metadata: the version, the hash, the schema id, the payload,
    then the sections. Fails if the hash or the schema id is not `hashSize`
    bytes. -/
public def encodeMetadata (b : ByteArray) (md : Metadata) : Except String ByteArray :=
  if md.hash.size = hashSize ∧ md.schemaId.size = hashSize then do
    encodeSections (← str (pushBytes (pushBytes (pushU32 b version) md.hash) md.schemaId)
      md.payload) md.sections
  else .error s!"a hash of {md.hash.size} bytes and a schema id of {md.schemaId.size}, expected {hashSize}"

/-- The input of the links digest from the rows, each given as its id, the id
    of its template and its uids: for each row, in order, its id, the template
    id, the number of its uids, then each uid: its type (`encName`) and its eid. -/
public def linksDigestInputRows (rows : List (String × String × List EntityUID)) :
    Except String ByteArray :=
  rows.foldlM (fun b (id, tid, uids) => do
    let b ← str b id
    let b ← str b tid
    let b ← u32 b uids.length
    uids.foldlM (fun b u => do str (← str b (encName u.ty)) u.eid) b) ByteArray.empty

/-- The input of the links digest: `linksDigestInputRows` of the rows of `cps`.
    Input data only: no byte of the compiled policy set is hashed, and slot ids are not.
    `cedarc` writes the SHA-256 of these bytes as the links digest. Fails if a
    row's template index is out of range. -/
public def linksDigestInput (cps : PCompiledPolicySet) : Except String ByteArray := do
  let rows ← cps.links.mapM fun l => match cps.templates[l.tpl]? with
    | some t => .ok (l.id, t.id, l.uids)
    | none => .error s!"link {l.id}: template index {l.tpl} out of range"
  linksDigestInputRows rows

/-- Lexicographic order of byte strings, a prefix first. -/
public def bytesLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && bytesLe as bs)

def dedupAdj : List (List UInt8) → List (List UInt8)
  | a :: b :: r => if a == b then dedupAdj (b :: r) else a :: dedupAdj (b :: r)
  | r => r

/-- The bytes of the link types section. Each entry is a template's slot ids
    and its signatures, each a list of `encName` types: `u32` the number of
    entries, then per entry its slot ids as `str`, `u32` the number of distinct
    signatures, and the signatures, each as `str` types, in strictly increasing
    order of their bytes (`bytesLe`). -/
public def encodeLinkTypes (es : List (List String × List (List String))) :
    Except String ByteArray := do
  let mut b ← u32 ByteArray.empty es.length
  for (slots, sigs) in es do
    for s in slots do b ← str b s
    let bs ← sigs.mapM fun tys => tys.foldlM str ByteArray.empty
    let sorted := dedupAdj ((bs.map (·.data.toList)).mergeSort bytesLe)
    b ← u32 b sorted.length
    for x in sorted do b := pushBytes b ⟨x.toArray⟩
  .ok b

public def slotTestCode : SlotTest → UInt8
  | .none => 0
  | .eq => 1
  | .mem => 2

/-- The bytes of the links section: the links digest, the templates, the links,
    then on the decision kind the forbids program. Fails if the digest is not
    `hashSize` bytes, or on a decision set without a forbids program. -/
public def encodeLinks (cps : PCompiledPolicySet) : Except String ByteArray := do
  if cps.linksDigest.size ≠ hashSize then
    throw s!"a links digest of {cps.linksDigest.size} bytes, expected {hashSize}"
  let mut b := pushBytes ByteArray.empty cps.linksDigest
  b ← u32 b cps.templates.length
  for t in cps.templates do
    b ← str b t.id
    b := pushU8 (pushU8 (pushU8 b (effectCode t.effect)) (slotTestCode t.ptest)) (slotTestCode t.rtest)
    let pb ← encodeProg ByteArray.empty t.prog
    b ← u32 b pb.size
    b := pushBytes b pb
  b ← u32 b cps.links.length
  for l in cps.links do
    b ← str b l.id
    b ← u32 b l.tpl
    for u in l.uids do
      b ← str b (encName u.ty)
      b ← str b u.eid
  match cps.kind, cps.forbids with
  | .full, _ => .ok b
  | .decision, some f => encodeProg b f
  | .decision, none => .error "a decision set with templates and no forbids program"

/-- Returns the compiled policy set `b` if it has at most `policySetMax` bytes,
    and an error otherwise. -/
public def checkPolicySetSize (b : ByteArray) : Except String ByteArray :=
  if b.size ≤ policySetMax then .ok b
  else .error s!"a compiled policy set of {b.size} bytes, above the limit of {policySetMax} bytes"

/-- Encode a compiled policy set: the metadata, the id and effect of each
    policy, then the kind and the program. With templates, the links section
    (`encodeLinks`) is added to the sections of `md`, with the id
    `sectionLinks`. Fails only if a section of `md` has the bit
    `sectionCritical` (the links section is the only critical section of
    version 1, and the encoder writes it itself), if the hash or the links
    digest is not `hashSize` bytes, if a decision set with templates has no
    forbids program, if a count, an operand or a string length does not fit
    in `u32`, or if the result has more than `policySetMax` bytes
    (`checkPolicySetSize`). -/
public def encodePolicySet (md : Metadata) (cps : PCompiledPolicySet) :
    Except String ByteArray := do
  if md.sections.any (fun s => sectionCritical ≤ s.1) then
    throw "a section of the metadata has the critical bit"
  let md ← if cps.templates.isEmpty then pure md else do
    pure { md with sections := md.sections ++ [(sectionLinks, ← encodeLinks cps)] }
  let mut b ← encodeMetadata "CEPA".toUTF8 md
  b ← u32 b cps.policies.length
  for (id, eff) in cps.policies do
    b ← str b id
    b := pushU8 b (effectCode eff)
  encodeProg (pushU8 b (kindCode cps.kind)) cps.prog >>= checkPolicySetSize

end Cedarx.Packed.Wire
