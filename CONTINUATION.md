# Continuation: the Rust typing is complete (issue #8)

Status: paused. One of five steps is done (commit `1440109`). The rest is blocked on the
duplicated branch of a constant-guard `if` (see "Blocker"). This file is for whoever resumes the
work, and should be deleted before the branch is merged.

## Goal

Issue #8 asks for a theorem that the Rust typing pass (`type_policies`, `cedarc/kernel/src/typing.rs`)
returns `ok (.Ok _)` whenever `typePolicies` (`spec/CedarcSpec/Exec/Policy.lean`) returns `.ok`, on
related inputs. It covers the schema check, the name check and the typing walk.

Two theorems, both documented in `GUARANTEES.md`:

- `type_policies_total`: within the size bound, `type_policies ps s ⦃ _ => True ⦄`. No Lean
  hypothesis and no schema well-formedness. This is the guarantee for users of the typing as a
  library.
- `type_policies_complete`: for `RPolicy`/`RSchema`-related inputs within the bound, if
  `typePolicies ps' s' = .ok ms'` then `∃ ms, type_policies ps s = ok (.Ok ms) ∧
  List.Forall₂ RMExpr ms.val ms'`.

## Strategy

`type_policies_rel` (`cedarc/verif/KernelProofs/Typing.lean`) already proves that `ok (Err _)` implies
a Lean error. So completeness follows from totality: totality gives `ok r`, `type_policies_rel`
relates `r` to the Lean result, and `r = .Err _` contradicts `.ok`. The remaining work is to prove
that the reachable `partial_fixpoint` definitions return `ok`: no Aeneas `fail` and no divergence.

- Proof pattern: `⦃ ⦄` specs tagged `@[step]`, the `tot2`/`tot3` tactics, induction on a measure
  with the `.eq_1` unfolding equations, as in `TotalCaps.lean`, `TotalClone.lean`
  (`clone_expr_total_n`), `TotalWellFormed.lean`, `TotalLub.lean`. Loops by induction on
  `len - i`. Mutual walks by induction on `n` with `xsz x < n`.
- The Verus annotations in the kernel sources (`decreases`, loop invariants, `requires`/`ensures`)
  give the measures, preconditions and postconditions. The `requires` are length and index facts
  only. Class-table invariants (`reps[j] < n`, `own[i] < reps.len()`, canon code bounds) are
  carried as postconditions.
- Already proved, reuse: `schema_wf_total`, `environments_total` (`envCount ≤ Usize.max`),
  `lub_tot`, the `clone_*_total` lemmas, `expr_eq_tot`, `cty_eq_total`, `TotalCaps.lean`,
  `canonicalize_spec`.
- Do not change the Rust kernel to ease the proof; artifacts stay byte-identical and the Lean and
  Rust compilers stay in sync. No `sorry`, new axioms, `native_decide` or weakened statements.
  New theorems get guards in `cedarc/verif/KernelProofs/Axioms.lean`.

### Size bound

`Vec.push` fails at `Usize.max` in the Aeneas model, and Verus does not check this. Map-like loops
need no hypothesis (`vec_len_le`). Appending pushes do: `caps_union`, `caps_inter`, `append_reads`,
`cat_reads`, `and_reads`, `get_attr_slim`, `has_attr_slim`, `cons_attr`, and `environments`.

The decision is one combined measure, which reads better in the top-level theorems; several named
bounds as in [TOTAL-PARTS] are the fallback if the combined measure makes the proof too hard.
Commit `1440109` defines it (`cedarc/verif/KernelProofs/TotalTypingBound.lean`):

- `xsz : types.Expr → Nat`, the shape of `esz` plus `rest.len()` of `ExtHasAttr`, with
  `esz_le_xsz`;
- `polMeas p`, with `policy_to_expr_size : policy_to_expr p ⦃ x => xsz x = polMeas p ⦄`;
- `typingMeas ps s := max (envCount s.acts.val) (max over ps of polMeas p)`; the hypothesis is
  `typingMeas ps.val s ≤ Usize.max`;
- the Lean side: `exprMeas`, `typingMeasL`, `abbrev TypingFits ps' s'`, and `typingMeas_eq`
  relating the two through `xsz_rel` and `envCount_eq`. `foldr_max_le` unpacks the hypothesis.

The intended invariant: with input capabilities of length at most `I` and `I + xsz x ≤ Usize.max`,
every capability, read and guard list produced for `x` has length at most `xsz x`. This holds for
capabilities and guards, and fails for reads (next section).

## Blocker

The reads of a constant-guard `if` are not bounded by the size of the node.

- cedar-spec `typeOfIf` (`cedar-lean/Cedar/Validation/Typechecker.lean`, the `.bool .tt` and
  `.bool .ff` cases) returns `.ite tx₁ ty₂ ty₂ _` and `.ite tx₁ ty₃ ty₃ _`: the taken branch is put
  in the typed tree twice. cedar-policy 4.15 does the same (`typ_then.clone()`,
  `typ_else.clone()` in `cedar-policy-core/src/validator/typecheck.rs`). In both, the two copies
  share memory (Lean sharing, `Arc` children), so the typing itself is linear in time and memory.
  The typed tree, read as a tree, is exponential in the nesting depth of such `if`s.
- `readsT` (`spec/CedarcSpec/Exec/Safe.lean`) recurses over that tree:
  `.ite c t e _ => catReads (andReads (readsT c) (readsT t) (guardsT c)) (readsT e)`. `catReads`
  and `andReads` append without removing duplicates. The Rust mirror is `ite_slim` and
  `type_of_if` in `cedarc/kernel/src/comb.rs`, which call `ite_slim(s1, &s2, &s2, ..)` for `TT`
  and `ite_slim(s1, &s3, &s3, ..)` for `FF`.
- Example: `principal.a` has reads `[principal.a]`. `if true then principal.a else 0` has 2 reads,
  and a nest of k such `if`s has 2^k reads, while `xsz` grows linearly in k. The Rust compile then
  allocates 2^k reads. I have not run this; it follows from the code.

So `I + xsz x ≤ Usize.max` cannot give `cat_reads`/`append_reads` their `len a + len b ≤ Usize.max`
hypothesis.

Ways to unblock, none chosen:

1. cedar changes `typeOfIf` (cedar-spec) and the validator (cedar-policy) so that the dead branch
   is not a copy of the taken one. cedarc then follows, and the linear bound holds.
2. cedarc changes `readsT` and the Rust mirror so that reads do not grow with the copy, for
   example by removing duplicates in `catReads`/`andReads` (the reads are used as a set by
   `safeTC_reads`) or by not reading the dead branch. This changes the Lean spec and its proofs,
   and needs a check that the artifacts stay byte-identical.
3. A weighted measure that counts both branches of every `if` twice (`w (ite a b c) = w a +
   2 * (w b + w c) + 1`), in the combined measure or as a separate named bound. No code change,
   but the bound is exponential in `if` nesting depth.

## Remaining work

Done in `1440109` (FEAT-001): the measure above; length posts for `caps_union`, `caps_inter`,
`append_reads`, `cat_reads`, `and_reads` (`TotalCaps.lean`); totality of `lookup`, `subst`, `policy`
and `check_entities*` (`TotalSubst.lean`, `TotalValidate.lean`); `@[step]` bridges for the clone
lemmas. The whole `cedarc/verif` build, `scripts/check_no_sorry.sh` and `scripts/check_guarantees.sh`
pass.

To do, in order (each step should leave the build green):

1. FEAT-002, combinators: `comb`, `comb_attr`, `comb_call`, with the length posts of the bound,
   including the `ext_has_attr_rest`/`type_of_ext_has_attr` recursion on `attrs.len() - i`.
   Blocked at `type_of_if`. `comb_attr.rs` and `comb_call.rs` have not been checked against the
   bound yet.
2. FEAT-003, `walk.rs`: the `*_outs`, `*_ins`, `column`, `rss` loops and the `atype_all`,
   `atype_all_list`, `atype_all_rec` group by induction on `n` with `xsz x < n`. Statement:
   inputs with capability lists of length at most `I`, `I + xsz x ≤ Usize.max`,
   `envs.len = sts.len` ⊢ `ok` with `r.1.len = sts.len` and every `Out.Typed` list bounded by
   `xsz x`.
3. FEAT-004, `classes.rs` and `walk_c.rs`: the class-table invariants as postconditions
   (`group_first_fit`: `r.1.len() = sts.len()` and `∀ j, reps[j] < sts.len()`; `find_hit` and
   `scan_classes`: `some k → k < reps.len()`; `canon_row` length `n`; `canon_tab` length 16), then
   the `atype_all_c`, `atype_node_c`, list and record group, with the `decreases` tie-break of the
   Verus annotations.
4. FEAT-005, `typing.rs`: its loops, `type_all_in(_c)`, `merged_in(_all)_c`, then
   `type_policies_total` and `type_policies_complete`, guards in `Axioms.lean`, and the docs:
   - `GUARANTEES.md`: a new tag naming both theorems and `TypingFits`; the A7 list and the sentence
     "We do not prove the converse for the policy compile path"; the `cedarc --full`/`--decision`
     row; G7, which lists the functions proved to return `ok`;
   - `docs/CEDARC_RUST.md` §5: the sentence that says the typing pass has no totality lemma, and
     the count of `partial_fixpoint` definitions.
5. List the remaining gaps toward completeness of the whole Rust compile (G7: the rest of
   `compileArtifactH` for `--full`, `--decision`, `--trusted-cesc`) in the local backlog. Do not
   prove them as part of this issue.

## Commands

```
cd cedarc/verif
unset LD_LIBRARY_PATH DYLD_LIBRARY_PATH LEAN_LIB_DIR; export LAKE_NUM_JOBS=8
lake build KernelProofs.<Module>   # one file
lake build                         # the package, including the Axioms.lean guards
cd ../.. && scripts/check_no_sorry.sh && scripts/check_guarantees.sh
scripts/verify_all.sh              # before merging
```

Done when the guards of `type_policies_total` and `type_policies_complete` print only `propext`,
`Classical.choice` and `Quot.sound`, `scripts/verify_all.sh` passes, `cargo fmt --all -- --check`
passes for every package of `.github/workflows/ci.yml`, and `GUARANTEES.md` names both theorems
and their bound.
