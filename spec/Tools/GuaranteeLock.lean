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
import Lean

/-!
# `guarantee-lock`

Fingerprints the meaning of the top-level guarantees (`guarantees/manifest.txt`, `guarantees/README.md`).

For each theorem listed in the manifest the tool collects the constants that its statement reaches,
and hashes them. The proofs are not read: a proof term inside a definition is replaced by a
placeholder, and the body of a theorem is never visited. Definitions that are part of the
implementation (functions of the modules named by `impl-modules`) are hashed by their type only, so
a rewrite of an optimization pass or of a kernel function does not change the fingerprint of the
theorems that say what it computes. Constants of other packages (Lean, Aeneas, cedar-spec) are
listed by name; the revision of those packages is pinned by `lake-manifest.json`.

Usage, from a Lake workspace that builds the modules to inspect (`lake env` sets `LEAN_PATH`):

    guarantee-lock lock    MANIFEST PACKAGE OUTFILE [STATEMENTS]
    guarantee-lock resolve MANIFEST PACKAGE NAME...
    guarantee-lock sha256  FILE
-/

open Lean Meta

namespace GuaranteeLock

/-! ### SHA-256 -/

private def roundK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def hex (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[(b >>> 4).toNat]!, d[(b &&& 15).toNat]!]

/-- The SHA-256 digest of `msg`, in lowercase hexadecimal. -/
def sha256 (msg : ByteArray) : String := Id.run do
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do m := m.push 0
  let bits : UInt64 := msg.size.toUInt64 * 8
  for i in [0:8] do
    m := m.push ((bits >>> ((7 - i).toUInt64 * 8)) &&& 0xff).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for blk in [0:m.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for t in [0:16] do
      let b := blk * 64 + t * 4
      w := w.push ((m[b]!.toUInt32 <<< 24) ||| (m[b+1]!.toUInt32 <<< 16) |||
                   (m[b+2]!.toUInt32 <<< 8) ||| m[b+3]!.toUInt32)
    for t in [16:64] do
      let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
      let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
      w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
    let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
    let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
    for t in [0:64] do
      let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + s1 + ch + roundK[t]! + w[t]!
      let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  let mut out := ""
  for x in h do
    for i in [0:4] do
      out := out ++ hex ((x >>> ((3 - i).toUInt32 * 8)) &&& 0xff).toUInt8
  return out

def sha256s (s : String) : String := sha256 s.toUTF8

/-! ### Canonical text of a term

Each distinct subterm is numbered once, so a shared term is written once. Binder names and
metadata are left out, so renaming a bound variable does not change the text. -/

structure SerState where
  ids : Std.HashMap Expr Nat := {}
  out : Array String := #[]

private def serName (n : Name) : String := n.eraseMacroScopes.toString

private partial def serLevel : Level → String
  | .zero => "0"
  | .succ l => s!"(s {serLevel l})"
  | .max a b => s!"(max {serLevel a} {serLevel b})"
  | .imax a b => s!"(imax {serLevel a} {serLevel b})"
  | .param n => s!"p:{serName n}"
  | .mvar _ => "?"

private def serBinder : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

private partial def ser (e : Expr) : StateM SerState Nat := do
  if let .mdata _ e' := e then return (← ser e')
  if let some i := (← get).ids[e]? then return i
  let line ← match e with
    | .bvar i => pure s!"b {i}"
    | .fvar _ => pure "fvar"
    | .mvar _ => pure "mvar"
    | .sort l => pure s!"S {serLevel l}"
    | .const n ls => pure s!"C {serName n} {" ".intercalate (ls.map serLevel)}"
    | .app f a => do let i ← ser f; let j ← ser a; pure s!"A {i} {j}"
    | .lam _ t b bi => do let i ← ser t; let j ← ser b; pure s!"L {serBinder bi} {i} {j}"
    | .forallE _ t b bi => do let i ← ser t; let j ← ser b; pure s!"F {serBinder bi} {i} {j}"
    | .letE _ t v b _ => do
        let i ← ser t; let j ← ser v; let k ← ser b; pure s!"E {i} {j} {k}"
    | .lit (.natVal n) => pure s!"N {n}"
    | .lit (.strVal s) => pure s!"T {s.quote}"
    | .proj s i x => do let j ← ser x; pure s!"P {serName s} {i} {j}"
    | .mdata _ _ => unreachable!
  let st ← get
  let id := st.out.size
  set { st with ids := st.ids.insert e id, out := st.out.push line }
  return id

/-- The text of a list of terms: the numbered subterms, then the roots. -/
def serAll (es : List Expr) : String :=
  let (roots, st) := (es.mapM ser).run {}
  "\n".intercalate (st.out.toList ++ [s!"roots {roots}"])

/-! ### Closure of a statement -/

structure Cfg where
  /-- Root of the module names that belong to this repository. -/
  repoRoots : List Name
  /-- Module name prefixes of the implementation: functions there are hashed by type only. -/
  implMods : List Name

structure Node where
  kind : String
  hash : String
  deps : Array Name

/-- A term without its proofs. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    match x with
    | .app .. | .lam .. | .const .. | .proj .. | .letE .. =>
      if (← isProof x) then return .done (mkConst `_proof) else return .continue
    | _ => return .continue)

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def isRepo (cfg : Cfg) (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => cfg.repoRoots.contains m.getRoot
  | none => false

def isImplFun (cfg : Cfg) (env : Environment) (n : Name) (ty : Expr) : Bool :=
  match moduleOf env n with
  | some m => ty.isForall && cfg.implMods.any (·.isPrefixOf m)
  | none => false

/-- The record of a repository constant: the hash of its text, and the constants it mentions. -/
def nodeOf (cfg : Cfg) (n : Name) : MetaM Node := do
  let env ← getEnv
  let some info := env.find? n | throwError "unknown constant {n}"
  let ups := info.levelParams.map serName
  let used (es : List Expr) : Array Name :=
    es.foldl (fun acc e => acc ++ e.getUsedConstants) #[] |>.filter (· != n)
  let ty ← eraseProofs info.type
  match info with
  | .defnInfo d =>
    if isImplFun cfg env n d.type then
      return ⟨"impl", sha256s s!"impl {serName n} {ups}\n{serAll [ty]}", used [ty]⟩
    let v ← eraseProofs d.value
    return ⟨"def", sha256s s!"def {serName n} {ups}\n{serAll [ty, v]}", used [ty, v]⟩
  | .opaqueInfo d =>
    if isImplFun cfg env n d.type then
      return ⟨"impl", sha256s s!"impl {serName n} {ups}\n{serAll [ty]}", used [ty]⟩
    let v ← eraseProofs d.value
    return ⟨"opaque", sha256s s!"opaque {serName n} {ups}\n{serAll [ty, v]}", used [ty, v]⟩
  | .inductInfo d =>
    let ctors := d.ctors.map serName
    return ⟨"inductive",
      sha256s s!"inductive {serName n} {ups} {d.numParams} {d.numIndices} {d.isRec} {ctors}\n{serAll [ty]}",
      used [ty] ++ d.ctors.toArray⟩
  | .ctorInfo d =>
    return ⟨"ctor", sha256s s!"ctor {serName n} {ups} {d.numParams} {d.numFields}\n{serAll [ty]}",
      used [ty] ++ #[d.induct]⟩
  | .recInfo d =>
    return ⟨"rec", sha256s s!"rec {serName n}", #[d.getMajorInduct]⟩
  | .thmInfo _ =>
    return ⟨"theorem", sha256s s!"theorem {serName n} {ups}\n{serAll [ty]}", used [ty]⟩
  | .axiomInfo _ =>
    return ⟨"axiom", sha256s s!"axiom {serName n} {ups}\n{serAll [ty]}", used [ty]⟩
  | .quotInfo _ => return ⟨"quot", sha256s s!"quot {serName n}", #[]⟩

structure Closure where
  nodes : Std.HashMap Name Node := {}
  external : Std.HashSet Name := {}

/-- The constants reached from `roots`, through the statement and the definitions that are not
    part of the implementation. -/
partial def closureOf (cfg : Cfg) (roots : Array Name) (cache : Std.HashMap Name Node) :
    MetaM (Closure × Std.HashMap Name Node) := do
  let env ← getEnv
  let mut cache := cache
  let mut cl : Closure := {}
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if cl.nodes.contains n || cl.external.contains n then continue
      if !isRepo cfg env n then
        cl := { cl with external := cl.external.insert n }
        continue
      let node ← match cache[n]? with
        | some nd => pure nd
        | none =>
          let nd ← nodeOf cfg n
          cache := cache.insert n nd
          pure nd
      cl := { cl with nodes := cl.nodes.insert n node }
      todo := node.deps.toList ++ todo
  return (cl, cache)

/-! ### Manifest -/

structure Manifest where
  repoRoots : List Name := []
  implMods : List Name := []
  /-- package key ↦ modules to import -/
  imports : List (String × List Name) := []
  /-- package key ↦ roots whose every compiled submodule is imported -/
  importAll : List (String × List Name) := []
  /-- (tag, package key, theorem name) -/
  entries : List (String × String × Name) := []

def parseManifest (s : String) : Except String Manifest := do
  let mut m : Manifest := {}
  let mut tag := ""
  for raw in s.splitOn "\n" do
    let line := ((raw.splitOn "#").head!.trimAscii).toString
    if line.isEmpty then continue
    if line.startsWith "[" && line.endsWith "]" then
      tag := ((line.drop 1).dropEnd 1).toString
      continue
    match line.splitOn " " |>.filter (· ≠ "") with
    | "repo-roots" :: ns => m := { m with repoRoots := m.repoRoots ++ ns.map String.toName }
    | "impl-modules" :: ns => m := { m with implMods := m.implMods ++ ns.map String.toName }
    | "package" :: k :: "import" :: ns => m := { m with imports := m.imports ++ [(k, ns.map String.toName)] }
    | "package" :: k :: "import-all" :: ns => m := { m with importAll := m.importAll ++ [(k, ns.map String.toName)] }
    | [k, n] =>
      if tag.isEmpty then throw s!"entry outside a [TAG] section: {line}"
      m := { m with entries := m.entries ++ [(tag, k, n.toName)] }
    | _ => throw s!"cannot parse: {line}"
  return m

/-! ### Lock file -/

def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let opts : Options := Options.empty
    |>.set `maxHeartbeats (0 : Nat) |>.set `maxRecDepth (100000 : Nat)
    |>.set `pp.fullNames true |>.set `pp.universes false
    |>.set `format.width (100 : Nat)
  let ctx : Core.Context := { fileName := "<guarantee-lock>", fileMap := default, options := opts,
                              maxHeartbeats := 0, maxRecDepth := 100000 }
  let (r, _) ← (x.run' {} {}).toIO ctx { env }
  return r

/-- The compiled modules named `root` or below it, in the directories of the search path. -/
partial def modulesUnder (root : Name) : IO (Array Name) := do
  let rec walk (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
    let mut r := #[]
    for e in (← dir.readDir) do
      if ← e.path.isDir then
        r := r ++ (← walk e.path (Name.mkStr pre e.fileName))
      else if e.path.extension == some "olean" then
        r := r.push (Name.mkStr pre (e.path.fileStem.getD ""))
    return r
  let mut out := #[]
  for d in (← searchPathRef.get) do
    if ← (d / root.toString).isDir then out := out ++ (← walk (d / root.toString) root)
    if ← (d / (root.toString ++ ".olean")).pathExists then out := out.push root
  return out

unsafe def withEnvUnsafe (imports roots : List Name) (k : Environment → IO α) : IO α := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut mods := imports.toArray
  for r in roots do mods := mods ++ (← modulesUnder r)
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := 0) (loadExts := true)
  k env

@[implemented_by withEnvUnsafe]
opaque withEnv {α : Type} (imports roots : List Name) (k : Environment → IO α) : IO α

def lockText (m : Manifest) (pkg : String) (own : List Name) (env : Environment) : IO (String × String) := do
  let cfg : Cfg := { repoRoots := m.repoRoots, implMods := m.implMods }
  runMeta env do
    let mut out := s!"# Generated by guarantee-lock for package `{pkg}`. Do not edit; see guarantees/README.md.\n"
    let mut stmts := s!"Statements of the guarantees of package `{pkg}`, as Lean prints them. Generated by guarantee-lock; the lock file is the check, this file is for reading.\n"
    let mut cache : Std.HashMap Name Node := {}
    let mut used : Std.HashMap Name (Node × Array String) := {}
    let mut ext : Std.HashSet Name := {}
    let es := m.entries.filter (·.2.1 == pkg) |>.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.2.toString < b.2.2.toString))
    for (tag, _, thm) in es do
      let some info := (← getEnv).find? thm | throwError "[{tag}] {thm}: no such constant in package {pkg}"
      unless info matches .thmInfo _ do throwError "[{tag}] {thm} is not a theorem"
      unless (moduleOf (← getEnv) thm).any (own.contains ·.getRoot) do
        throwError "[{tag}] {thm} is not defined in package {pkg}"
      let (cl, c') ← closureOf cfg #[thm] cache
      cache := c'
      let axs ← collectAxioms thm
      let axs := axs.map serName |>.qsort (· < ·)
      let lines := cl.nodes.toList.map (fun (n, nd) => s!"{nd.kind} {serName n} {nd.hash}")
        ++ cl.external.toList.map (fun n => s!"external {serName n}")
      let closureHash := sha256s ("\n".intercalate (lines.toArray.qsort (· < ·)).toList)
      let stmt ← ppExpr info.type
      let nImpl := cl.nodes.toList.filter (·.2.kind == "impl") |>.length
      out := out ++ s!"\n[{tag}] {thm}\n  axioms: {" ".intercalate axs.toList}\n  closure: {closureHash} ({cl.nodes.size} repository constants, {nImpl} implementation, {cl.external.size} external)\n"
      stmts := stmts ++ s!"\n[{tag}] {thm}\n" ++ "".intercalate ((s!"{stmt}".splitOn "\n").map fun l => s!"    {l}\n")
      for (n, nd) in cl.nodes.toList do
        let tags := (used[n]?.map (·.2)).getD #[]
        used := used.insert n (nd, if tags.contains tag then tags else tags.push tag)
      for n in cl.external.toList do ext := ext.insert n
    out := out ++ "\n## repository constants reached (kind, name, hash, guarantees)\n"
    let sorted := used.toList.toArray.qsort (fun a b => serName a.1 < serName b.1)
    for (n, nd, tags) in sorted do
      out := out ++ s!"{nd.kind} {serName n} {(nd.hash.take 16)} {" ".intercalate (tags.qsort (· < ·)).toList}\n"
    let extNames := ext.toList.map serName |>.toArray.qsort (· < ·)
    out := out ++ s!"\n## external constants: {extNames.size}, sha256 {sha256s ("\n".intercalate extNames.toList)}\n"
    return (out, stmts)

def resolve (m : Manifest) (own : List Name) (env : Environment) (names : List String) : IO Unit := do
  let cfg : Cfg := { repoRoots := m.repoRoots, implMods := m.implMods }
  let wanted : Std.HashSet String := names.foldl (·.insert ·) {}
  let mut hits : Std.HashMap String (Array Name) := {}
  for (n, info) in env.constants.map₁.toList do
    if info matches .thmInfo _ then
      let u := (privateToUserName? n).getD n
      if isRepo cfg env n && !u.isInternal && (moduleOf env n).any (own.contains ·.getRoot) then
        let parts := u.eraseMacroScopes.toString.splitOn "."
        for i in [0:parts.length] do
          let key := ".".intercalate (parts.drop i)
          if wanted.contains key then hits := hits.insert key ((hits[key]?.getD #[]).push n)
  for nm in names do
    let hs := (hits[nm]?.getD #[]).map (·.toString) |>.qsort (· < ·)
    if !hs.isEmpty then IO.println s!"{nm}: {hs.toList}"

end GuaranteeLock

open GuaranteeLock in
def main (args : List String) : IO UInt32 := do
  match args with
  | "lock" :: manifest :: pkg :: out :: rest =>
    match parseManifest (← IO.FS.readFile manifest) with
    | .error e => IO.eprintln e; return 1
    | .ok m =>
      let imps := (m.imports.find? (·.1 == pkg)).map (·.2) |>.getD []
      let alls := (m.importAll.find? (·.1 == pkg)).map (·.2) |>.getD []
      if imps.isEmpty && alls.isEmpty then
        IO.eprintln s!"no `package {pkg} import ...` line in the manifest"; return 1
      let (txt, stmts) ← withEnv imps alls (lockText m pkg ((imps ++ alls).map (·.getRoot)))
      IO.FS.writeFile out txt
      if let some f := rest.head? then IO.FS.writeFile f stmts
      return 0
  | "resolve" :: manifest :: pkg :: names =>
    match parseManifest (← IO.FS.readFile manifest) with
    | .error e => IO.eprintln e; return 1
    | .ok m =>
      let imps := (m.imports.find? (·.1 == pkg)).map (·.2) |>.getD []
      let alls := (m.importAll.find? (·.1 == pkg)).map (·.2) |>.getD []
      if imps.isEmpty && alls.isEmpty then
        IO.eprintln s!"no `package {pkg} import ...` line in the manifest"; return 1
      withEnv imps alls fun env => resolve m ((imps ++ alls).map (·.getRoot)) env names
      return 0
  | ["sha256", file] =>
    IO.println (sha256 (← IO.FS.readBinFile file))
    return 0
  | _ =>
    IO.eprintln "usage: guarantee-lock lock MANIFEST PACKAGE OUTFILE [STATEMENTS] | resolve MANIFEST PACKAGE NAME..."
    return 2
