# The guarantee lock

CI has to tell, for every pull request, whether a guarantee of [`GUARANTEES.md`](../GUARANTEES.md)
changed. A proof that still checks does not show that: a theorem can be weakened (a conclusion
dropped, a hypothesis added, a definition in its statement redefined) and the build, the
`#print axioms` guards and `scripts/check_guarantees.sh` all stay green. The lock fingerprints the
meaning of each guarantee, so that a change of meaning fails CI, and a pull request that leaves every
fingerprint alone can be accepted on the proofs, the differential tests and the benchmark numbers.

## Contents

| file | content | checked by CI |
|---|---|---|
| `manifest.txt` | the guarantees: one `[TAG]` section per tag of `GUARANTEES.md` §7, listing the theorems that state it | read by the tool |
| `lock/<package>.lock` | for each theorem: its axioms, and a hash of the statement and of every definition the statement reaches | yes |
| `statements/<package>.txt` | the statements as Lean prints them, for reading | no |
| `pins.lock` | Lean, Aeneas, cedar-spec, Mathlib revisions, and the Verus, Aeneas and Charon versions of CI | yes |
| `trusted.lock` | constructs of the kernels that the proofs do not cover (`not(verus_keep_ghost)` items, `external_body`, `assume_specification`, `unsafe`), and the hash of the hand-written models of Rust library functions (`FunsExternal.lean`, `TypesExternal.lean`) | yes |
| `review-paths.txt` | the files whose change needs no human review | read by the review gate |

## Computation of the fingerprint

`spec/Tools/GuaranteeLock.lean` (`guarantee-lock`) loads the compiled modules of a package and, for
each theorem of the manifest, collects the constants that its statement reaches: the types of its
arguments and of its conclusion, then the definitions, inductive types and constructors that those
mention, and so on. Each constant is hashed (SHA-256) from its type and, for a definition, its body.
Three rules decide what is hashed:

- **Proofs are not read.** The body of a theorem is never visited, and a proof term inside a
  definition (a termination argument, a bound in a subtype) is replaced by a placeholder. Changing a
  proof does not change a fingerprint. Binder names, comments and layout do not either.
- **The implementation is hashed by its type.** A function defined in a module listed under
  `impl-modules` of the manifest (the extracted Rust kernels, `CedarcSpec.Exec`,
  `CedarcSpec.OptPasses`, `CedarxSpec.Exec`, `CedarzSpec.Exec`) is recorded with its type only. A
  theorem states what such a function computes, so rewriting an optimization pass or a kernel function
  leaves the fingerprint alone as long as the theorem still holds. The functions that a statement
  names are listed as `impl` in the lock, so a reviewer sees which ones the guarantee is about. A
  definition that is not a function (a limit, a table) and every type are hashed in full: lowering a
  limit weakens a totality theorem.
- **Other packages are listed by name.** Constants of Lean, Aeneas, Mathlib and cedar-spec are
  recorded as `external`. Their revisions are in `pins.lock`.

The guarantees are also pinned against each other: a compiler that rejects everything would satisfy
every correctness theorem, but not [COMPILES], whose statement says that the Lean compiler accepts
every policy set that cedar-spec's validator accepts for a well-formed, non-vacuous schema. This is why the passes themselves are not
guarantees, and why `impl-modules` can be that wide.

## Editing the list of guarantees

The manifest is the list. `GUARANTEES.md` §7 describes it, and `scripts/check_guarantees.sh` checks
that the two have the same tags. Every change below ends with `scripts/guarantee_lock.sh` and a commit
of `guarantees/` with the change.

We call an *entry point* a public function of a main crate (`cedarx/src`, `cedarc/src`,
`cedarz/src`), a mode of the `cedarc` CLI, or a function run by the Lean reference executables
(`spec/Cli`). The main crates are not translated, so a theorem about an entry point is stated on the
kernel functions that the entry point calls, with the main-crate work as hypotheses. The manifest
lists the theorems of three classes:

- **T (top-level).** The conclusion states the result of an entry point, directly or on the kernel
  functions that the entry point calls with only main-crate code around them, in terms of Cedar or
  Lean specification definitions. For example, `load_request_exists` states that if the kernel
  function `load_request` behind `LoadedRequest::from_protobuf` returns a request, then
  `Cedarx.Proto.request` decodes the same bytes to a request with a canonical context that is
  related to it by `MainCrateRequest`, a hypothesis of the end-to-end theorems.
- **P (pin).** The theorem states the meaning of a definition of an `impl-modules` module, whose
  body the lock does not record, or of the specification that a T statement reaches (for example
  `insertActions_eq_cedar` for `addActions`).
- **K (kernel step).** The theorem states a fact about the kernel function behind one step of an
  entry point, and no T theorem contains or composes the fact, because the composition needs the
  completeness of main-crate code or because the theorem *completes a composition*: it discharges a
  hypothesis of a listed theorem `L`, the listed theorems discharge the other hypotheses of `L` on
  the same object, and no listed theorem states the composition.

The manifest does not list a theorem `T` that another listed theorem `T'` subsumes, that is, when
one of these holds:

1. `T'` implies `T` by itself: the hypotheses of `T` imply those of `T'`, and the conclusion of
   `T'` implies that of `T`. A second name for the same statement, or a theorem listed under two
   tags, is a case of this.
2. `T` is a lemma about a function that is not an entry point, `T'` is a theorem about an entry
   point that calls the function, and `T` completes no composition. That is, for every listed
   theorem `L` other than `T'` with a hypothesis that `T` discharges, either `L` has another
   hypothesis on the same object that no listed theorem discharges, or a listed theorem states the
   composition of `T` and `L`. For example, the lemma that states `IxOK ix ∧ IndexSem ix es ds
   addrs` for the index `ix` that `build_index` returns discharges a hypothesis of
   `check_entities_iff`, but `check_entities_iff` also takes `KeysUid ix`, which no listed theorem
   gives on the index of `build_index`.

A lemma that is removed from the manifest keeps its `#print axioms` guard in the `Axioms.lean` file
of its package, so the build still checks its axioms.

**Add a theorem to a tag.** Find its full name from the directory of the package that defines it:

    cd cedarc/verif && lake env ../../spec/.lake/build/bin/guarantee-lock resolve ../../guarantees/manifest.txt cedarc some_theorem

Then add `<package key> <full name>` under the `[TAG]` line of `manifest.txt`. The package keys are
`spec` (`CedarcSpec`, `CedarxSpec`, `CedarzSpec`, `CedarxProto`), `common` (`CommonProofs`), `cedarx`
(`CedarxProofs`, in `cedarx/verif`), `cedarz` (`CedarzProofs`, in `cedarz/verif`), `cedarc`
(`CedarcProofs`, in `cedarc/verif`) and `verif` (`Verif`, in `verif/`, the theorems that compose
`CedarcProofs` and `CedarxProofs`). Name the theorem in the bullet of `GUARANTEES.md` §7 too. The tool refuses a name that is
not a theorem of that package.

**Add a tag.** Add the bullet `- [NEW-TAG] ...` to §7 of `GUARANTEES.md`, and a `[NEW-TAG]` section to
the manifest. Give it the theorems that a reader needs to see to know what is guaranteed, not the
lemmas of its proof. A guarantee that is a hypothesis (`LoadProg`, a bound such as `TypingFits`) is
reached through the theorems that use it.

**Remove a theorem or a tag.** Delete the lines and regenerate. The diff shows `REMOVED guarantee`, so
the removal is a visible change and goes through review.

**Change what counts as implementation.** Edit `impl-modules`. Every fingerprint that reaches a
function of the module changes, so expect a large diff of the lock. Put a module there only if the
guarantees pin what its functions compute from outside: a function that appears as a hypothesis of a
theorem (a decoder, a check) is covered by the completeness theorems for it, such as
[ROUNDTRIP], [DECODE-COMPLETE] and [CHECK-IFF].

**A new Lean module or package.** Add its first name component to `repo-roots`, and a
`package KEY import MODULES` line (`import-all ROOT` imports every compiled module under `ROOT`).

## Reports of changed guarantees

`scripts/guarantee_lock.sh --check` prints which guarantees changed and the constants behind them:

    meaning changed [AUTHZ] Cedarc.Thm.authorization_correct
      ~ def Cedarc.Compiler.InputsCanonical (used by AUTHZ, E2E)

`~` is a constant whose hash changed, `+` one that is new in the closure, `-` one that left it.
`guarantees/statements/` shows the statement as Lean prints it. If the change is intended, run
`scripts/guarantee_lock.sh`, commit the lock, and say in the pull request why the guarantee changed.
Changes that are not weakenings still change the lock: renaming or reorganizing a definition that a
statement reaches, a new Lean toolchain, a new cedar-spec revision.

`scripts/test_guarantee_lock.sh` checks the tool itself on a small package: a proof, an
implementation body, a binder name and a comment leave the lock alone, and an added hypothesis, a
changed specification definition and a changed limit change it.

## Automatic review bypass

A pull request merges without a human review when both of these hold:

1. Every changed file is covered by the proofs: it matches a `+` line of `review-paths.txt` and no
   later `-` line. These are the Lean files of the specification (`spec/CedarcSpec`, `CedarxSpec`,
   `CedarzSpec`, `CedarxProto`), the Rust files of the kernels (`*/kernel/src/*.rs`) and the Lean files
   of the proofs and translations of the kernels (`*/verif/*Kernel`, `*/verif/*Proofs`, and
   `verif/Verif`, which composes the proofs of the cedarc and the cedarx kernels). A data file or
   a script in those directories is not covered, and neither is `std_models.rs`, where the trusted
   models of standard-library functions go.
2. The required CI checks pass. For these files that includes the proofs workflow: Verus, the
   re-extraction, the `verif` builds, `scripts/guarantee_lock.sh --check`, and two checks on the
   covered files themselves, because a Lean file runs code while it is built:
   `scripts/check_covered_sources.py` fails if a covered Lean file runs code at build time (`run_cmd`,
   `initialize`, `#eval`, `IO.FS`, `IO.Process`, `unsafe`, `implemented_by`, `extern`), stops early
   (`#exit`) or turns off the kernel check (`skipKernelTC`), if a covered Rust file includes another
   file, or if a Lean file of a `verif` library is not imported by the library's root (the build would
   not check it); and `git diff --exit-code` after the builds fails if the build changed a tracked file,
   for example the lock. If a pull request changes
   the meaning of a guarantee, the lock check fails until `guarantees/` is regenerated and committed,
   and `guarantees/` needs a review.

Every other file needs a review. This includes:

- the glue crates: `cedarx`, `cedarc` and `cedarz` outside `kernel/`, the wasm crates,
  `cedarx-integration` and the demo. No theorem is about this code, and a change can alter behavior
  while every fingerprint stays the same. The differential tests are the only check on it;
- tests, test tools (`spec/Tests`, `spec/Cli`), benchmarks and documents;
- build and dependency files (`Cargo.toml`, `Cargo.lock`, `lakefile.lean`, `lake-manifest.json`,
  `lean-toolchain`);
- the hand-written models of Rust library functions (`FunsExternal.lean`, `TypesExternal.lean`),
  which the proofs assume;
- `guarantees/`, `GUARANTEES.md`, `scripts/` and `.github/`;
- any file that no rule names.

A pull request with one such file needs a review for the whole pull request.

The gate is the commit status `review-gate`. `.github/workflows/review-gate.yml` sets it by running
`scripts/review_gate.py gate` from the base branch. The script reads the changed files and the
reviews through the API and does not run code of the pull request. The status is `success` when
every changed file is covered, or when a reviewer has approved the current head commit. It is
`pending` otherwise, and `failure` when a reviewer has requested changes on the head commit. It fails
closed: if the API's list of changed files is not the whole change (it lists at most 3000 files), the
change needs a review, and if the script cannot decide it sets `error`.

### Repository settings

Settings, Rules, Rulesets:

1. A branch ruleset for `main`: require a pull request before merging, with **0** required approvals
   (the gate asks for a review where one is needed), and block force pushes and deletion.
2. In the same ruleset, require these status checks: `review-gate`, `Repository checks`,
   `Rust (fmt, clippy, build, tests, docs)`, `Lean specification (build, axiom guards, tests)` and
   `Differential tests (Rust / cedar-policy / Lean spec)`. The jobs of `Proofs and guarantee lock` are skipped
   when the pull request touches nothing they check, and a skipped required check passes.
3. Who may approve: create a team (for example `cedar-policy/cedarc-maintainers`), set the repository
   variable `REVIEW_TEAM` to `org/team-slug` and the secret `REVIEW_GATE_TOKEN` to a fine-grained
   token or GitHub App token that can read the members of the organization. Set both or neither.
   Without `REVIEW_TEAM`, anyone with write access to the repository counts. The author of the pull
   request never counts.
4. In the same ruleset, require branches to be up to date before merging. The lock and the gate are
   computed on the pull request's head, and a base that moved can change both.
5. Settings, Actions, General: workflow permissions "Read repository contents".

### Changes still possible in a bypassed pull request

The theorems bound what a covered change can do. These are the changes that no theorem excludes:

- **A guarantee that was always wrong or too weak.** The lock shows that a guarantee did not change,
  not that it states the right thing.
- **Behavior that no guarantee mentions.** The passes are implementation (see `impl-modules`), so a
  pass can change the bytes of the compiled policy set, the run time or the memory use. The benchmark numbers are the
  check on those.
- **Inputs that a theorem excludes by hypothesis.** A theorem that assumes `compile ps = ok bytes`
  says nothing about the inputs that the function rejects. The completeness theorems ([COMPILES],
  [ROUNDTRIP], [DECODE-COMPLETE], [CHECK-IFF]) bound that, and the lock lists the `impl`
  constants of each statement so that a reviewer can see which functions a guarantee is about.
- **The tools.** Lean, Aeneas, Charon and Verus are trusted. `pins.lock` records their versions, and
  a change to it needs a review.
- **The gate.** `pull_request_review` runs the workflow as the pull request defines it, so a pull
  request that edits `.github/` could forge the status. Such a pull request needs a review under the
  rules above, so keep `review-gate` among the required checks and limit who can merge to the
  maintainers.

## Commands

    cd spec && lake build guarantee-lock          # the tool
    scripts/guarantee_lock.sh                      # rewrite guarantees/
    scripts/guarantee_lock.sh --check              # what CI runs (after the six Lean packages are built)
    scripts/test_guarantee_lock.sh                 # the tool's own test
    scripts/review_gate.py classify FILE...        # which files need a review
    scripts/review_gate.py selftest
    scripts/check_covered_sources.py               # build-time code, included files, orphan modules
