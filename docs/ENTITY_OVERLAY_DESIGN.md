# Entity overlay: adding entities to a shared store per request

The overlay is experimental. It is behind the cargo feature `overlay`, which `experimental` also
enables. It is implemented in the kernel (`cedarx/kernel/src/overlay.rs`) and the main crate
([Definition 4](DESIGN.md#def-main-crate): `cedarx/src/overlay.rs`, `authz.rs`), with tests, Verus
contracts and Lean proofs (`cedarx/verif/CedarxProofs/Overlay*.lean`, §10). The checks of `DESIGN.md`
§3.6 cover it. The measurements are in §11.1.

**Statements of the theorems.** For every input that the rules of §4.5 accept, running the kernel on the
base plus the overlay returns what `isAuthorized req es ps` specifies for `es` = the base entities plus
the added entities with their closed ancestors. The theorems of §7.4 and §7.5 assume:

- A1 and A2 ([Definition 9](DESIGN.md#def-conform), [Definition 10](DESIGN.md#def-canonical)) for the
  combined entities `es`, or on the checked path ([Definition 12](DESIGN.md#def-checked)) the kernel's
  `check_request` and `check_overlay` returning `true` and `check_store` returning `Ok` on the base,
  together with `d.ancestors.WellFormed` for every entity of `es`. On the checked path the response is
  Cedar's on `addActions cs es`, the combined entities with the ancestors of their action entities
  closed over the schema's action hierarchy and with the schema's actions they lack.
- A3 ([Definition 11](DESIGN.md#def-closed)) for the base only: `htr_b : es_b.Transitive`. That `es` is
  closed is proved (`overlay_transitive`, §7.3), as is the closure of the ancestors of the added entities
  (`prepare_overlay_spec`, §7.3).
- `MainCrateRequest` and `MainCrateStore` as in `end_to_end`, and one new hypothesis, `MainCrateOverlay`,
  about the main crate's packing of the added records and writing of their keys (§8).

Rule 9 makes the closure a single step: an added entity may not have an added entity as a parent, so its
ancestors are its direct parents and the base ancestors of those that are base entities. The cost is
that an added entity cannot sit below another added entity; the remedy is a new base store (§4.5, §12).
"A store with all the entities" means the store that `Store::new` builds from the direct parent lists of
the base and the added entities. The Lean theorems state the result against the spec map `es`, which is
closed. `overlay_agrees_with_rebuild` (§7.6) relates the overlay run to the `build_index` run of the
combined list, and covers only combined lists whose parent lists are already closed, because
`MainCrateStore` requires that. No theorem covers a base that is not closed (`htr_b` is a hypothesis), and none covers
non-closed parent lists of the combined list. For a base or an added entity given with direct parents
that are not closed, the differential test of §11 is the only evidence. Sets with templates, `MultiSession`, `evaluate` and `Memoized` are not covered, and the overlay
methods refuse templates (§5.4).

**The completeness gap.** Two statements are not proved. The first is that `prepare_overlay` returns
`Err` only for an input that violates the rule it names, and `Malformed` only for a `KEntities` that
fails `FeShape` (§7.3). The second is that `check_overlay` accepts every added entity that the Lean
checker `checkEntity` accepts (§6). Both concern spurious rejection. None of the theorems of §7.4 to
§7.6 uses them, and an input they would cover is an input the overlay refuses, so it never reaches the
VM. The differential tests of §11 assert each rejection class and that no input without a violated rule
is rejected. On the checked path the overlay check is proved sound (`check_overlay_sound`): an added
entity it accepts conforms to the schema.

**The base side.** The theorems cover a base built by `Store::new` or `from_json` (the `MainCrateStore`
path), and a base loaded by `from_protobuf` through the `_proto` variants of §7.4 and §7.5
(`end_to_end_overlay_proto` and three more, which reduce to the main theorems with `load_entities_correct`
as `end_to_end_proto` does). In both, the lists handed to `build_index` for the base are the closed
ancestor sets of the base's entities, because `MainCrateStore` requires `IndexBuild.KRel` (`par_anc` and `anc_par`), and
the base theorems assume `htr_b`. So the combined map `es` is closed only if the base was closed on entry.

## 1. Problem and scope

A service loads one entity store (about 100 entities) and shares it between threads. For some
requests, one or two more entities are known only at request time (for example the principal's
record). The new entities must be visible to the policies for that request only, the shared
store must not be modified or copied, and the result must be the one a store holding all the
entities would give. This document defines the overlay that does this, with the statements to
prove, the trust base change and the cost model.

Terms used below.

- *Base store*: the shared `UncheckedStore` (or the `Store` that wraps one). *Added entities*:
  the per-request entities. *Combined store*: the base store with the added entities, as
  `Store::new(base ++ added)` would build it.
- *Segment*: the VM has four byte arrays (store, request, literals, work). An address is a
  `u32` whose top two bits select the segment (`kernel/src/mem.rs`, `SEG_SHIFT = 30`), so there
  are exactly four, and the store segment is `SEG_STORE = 0`, the request segment `SEG_REQUEST = 1`.
- *Entity id*: the position of a UID in the base `SortedIndex` (`kernel/src/index.rs`). The
  index has one entry per entity and per UID that is only named as a parent (`has_data` false).
  The VM reads the store through the kernel trait `Entities` (`kernel/src/exec.rs`):
  `entity`, `attrs`, `tags`, `is_ancestor`, `large`.
- *Closed ancestors*: the index stores, for each entity, the transitive closure of its parents.
  Entities whose ancestor sets are all of this form are *closed*
  ([Definition 11](DESIGN.md#def-closed)), which the Cedar Lean spec states as `Entities.Transitive`. The
  end-to-end theorems of cedarx assume it of their entities (`CorrectOnBytes.lean`, `htr`).

Out of scope: removing or replacing a base entity per request; changing the
attributes of a base entity; adding entities to a `MultiSession` and to `evaluate` (§5.4);
`cedarz`; any change to the `.cepa` or `.cesc` format: the overlay uses both as they are.

Facts about the code that the design relies on:

- `UncheckedStore` keeps the index and the packed bytes, not the `KEntities` that `build_index`
  reads, so a store of the base and the added entities is built again from the start. Rebuilding
  the store per request is what the overlay avoids: on the store
  of §11.1, `Store::new(base ++ added)` takes 57 to 104 µs per request and allocates 1256 to 1537
  times; `cedarx/examples/overlay_rebuild.rs` times `UncheckedStore::new` alone on k = 1, 2 and 100
  entities. `build_index` allocates hash tables and sort buffers on every call, which §3.3 argues from
  the code.
- `Entities` is implemented for `SortedIndex`, `Resolved<E>`, `UncheckedStore`, `Hinted`,
  `Memoized` (the `impl Entities` blocks in `exec.rs` for `Resolved`, `index.rs`, and `store.rs`).
- `attrs(id)` and `tags(id)` are addresses in the store segment for a base entity and in the request
  segment for an added entity (the doc comments of `Entities::attrs` and `tags` say so), and the VM does
  not depend on which. `op_get_attr`/`op_tag` pass the returned address to `rec_find`/`cell_from`,
  which resolve it with `seg(st, rq, li, wk, addr)` (`mem.rs`). The Lean relation
  `StoreR m EI ents es` (`verif/CedarxProofs/Store.lean`) is stated over an arbitrary memory
  `m` and requires `OCorr m v a`, which is segment-agnostic. This is what makes decision 1 cheap.
- The schema check is pointwise. `checkEntities cs es = es.all checkEntity ∧ cs.acts.all
  (es.contains ·.uid)` (`spec/CedarxSpec/Exec/SchemaTables.lean`). Kernel `check_entities`
  is `entries_ok` over every entry with data (`kernel/src/schema.rs`); it does not require the
  schema actions in the store, and `check_entities_sound` concludes `checkEntities` of the store
  with the schema's actions added (`insertActions cs es`).
  `check_entity` takes all four segments and an index and reads attribute records with `seg(...)`,
  so it already works on records outside the store segment.
- `cedarx` has no C API or CLI (`cedarz` is a separate crate). The only inputs are Rust calls.

## 2. Decisions

| # | Point | Decision |
|---|-------|----------|
| 1 | Where added values live | In the request segment, appended after the request's context by the existing kernel packers (`pack_record_in`, segment 1). Truncated after the call. |
| 2 | Ids and lookup layers | Overlay id = `nbase + j`, where `nbase` is the number of entries of the base index and `j < k` the position among the added entities. A generic wrapper `Overlaid<E: Entities>` answers `entity` from the overlay first, then from `inner`; `attrs`, `tags`, `is_ancestor` dispatch on `id < nbase`. It wraps `Hinted` or the plain store. |
| 3 | Which added entities | At most 16; keys distinct; no key is an entity of the base; a key the base names only as a parent is allowed only with no direct parents; at most 16 direct parents and 64 closed ancestors per entity; ancestors are stored closed over the base; no restriction on the type except what the schema check says on the checked path. No parent of an added entity is an added entity (rule 9). Nine rules, ten error values (the nine rules plus `Malformed`, §4.5); the closure is one step, computed in the kernel and proved. |
| 4 | Schema check | `check_overlay`: `check_entity` on each added entity, unchanged, with Lean lemmas stated for any segment (`IxOK0`, `check_entity_sound_at`). Soundness is proved (`check_overlay_sound`); completeness is not (the completeness gap, header). The base result carries over by `checkEntities_union`. |
| 5 | API | Added entities are an argument of the session call: `Session::is_authorized_with_entities(&req, &[Entity])` and siblings (§5.5). No reusable overlay object. Sets with templates are refused. |
| 6 | Headline theorem | `end_to_end_overlay` (and `_decision`, `_checked`, `_checked_decision`) against `isAuthorized req es ps` for `es` = base plus added, plus a corollary that the overlay run and a rebuilt-store run agree. One new hypothesis structure, `MainCrateOverlay`, on the main crate (§8); the closure is proved. |

## 3. The decisions, with alternatives

Costs are given in three columns where they matter. "Proof" is the new or changed Lean and Verus
work. "Per request" is time and allocation per request, and "main crate" is trusted untranslated
main-crate code. §11.1 has the measurements.

### 3.1 Where the added attribute and tag values live

The kernel reads one store segment `st` and addresses carry a 2-bit segment tag. A record at
address `a` is read with `seg(st, rq, li, wk, a)`, so the record of an added entity can be in
any segment, provided the address that `attrs(id)` returns carries that segment's tag.

| Candidate | Proof | Per request | Main crate | Verdict |
|---|---|---|---|---|
| A. Request segment, after the context | Reuses `Pack.PackStore seg buf st items bf stf addrs` and `pack_store_spec`, which are already parametrized by `seg` and by a start buffer. Needs `ReqR` to survive buffer extension (`BExt`), which is `reqR_extend` (§7.3), and the segment-1 instance of `pack_store_spec`. | Packing the added values, which is the same work as packing a context of that size. No copy of the base. Buffer reused, no allocation after warm-up. | The calls to `pack_pfields` with segment 1: same shape as the context call in `LoadedRequest::repack`. | **Chosen** |
| B. Copy the base store segment per request and append | None for the values, but `Entities` is not shared state: the store segment passed to the kernel is a per-request vector. | One `memcpy` of the whole base segment per request. Cost is proportional to the base size, not to k. | A copy per request. | Rejected |
| C. Append in place to the shared base segment | Needs an exclusive borrow of the base. | None, but the base is mutated per request and cannot be shared between threads. | — | Rejected |
| D. A fifth segment | `seg()` and `SEG_SHIFT` have two bits, so a fifth segment needs a wider tag or a different address layout. `seg` is on the hot path of every read and every memory lemma in `Mem.lean`, `Pack.lean`, `Rec.lean` mentions the four segments. Thousands of lines of Lean change. | A wider `seg` slows every read. | — | Rejected |
| E. The work segment | `exec_prog` clears `wk` at the start of each run, and the proofs assume an empty initial `wk` (`wk0.val = []` in `ProgRun.lean`). | — | — | Rejected |
| F. The literal segment | It belongs to the program and is shared by all requests. | — | — | Rejected |

Consequences of A.

- Added values are request-lifetime data, which is what they are. A thread owns its request
  buffer, so the base stays immutable and shared.
- The doc comments of `Entities::attrs` and `Entities::tags` and of `check_entity` say that the address
  is in the store segment or, for an entity of an overlay, in the request segment.
- Tag of the addresses: `ArenaBuf::new(SEG_REQUEST)` already makes every address it returns carry
  segment 1, and `pack_pfields` is the function `LoadedRequest::repack` uses for the context.
- The request segment gets a tail. Everything that reads the request reads through the four
  variable addresses (`Vars`), so a tail is invisible to it. `check_loaded` is run before the
  tail is appended (§5.3), so the request check sees the buffer without the tail.

### 3.2 Ids, and how `Entities` answers

Id space. Base ids are positions `0 .. nbase-1` in the base index, where `nbase =
index.has_data.len()`. Added entity `j` has id `nbase + j`. This needs `nbase + k < u32::MAX`,
which `prepare_overlay` checks (`OverlayError::TooLarge`).

Alternative: tag overlay ids with bit 31 so that dispatch is a bit test and ids do not depend on
`nbase`. This needs a proof that every base index has fewer than `2^31` entries. That is true
(offsets in `starts` are `u32` and each key has at least 8 bytes, so `n ≤ 2^29`), but it must be
derived from `IxOK` and gives nothing: `id < nbase` follows directly from `find_spec`, which
already says the id is below `has_data.len()`. Rejected for the extra lemma.

The instance. `Overlaid<'a, E: Entities> { inner: &'a E, ov: &'a Overlay }` (in
`kernel/src/overlay.rs`, a new file), implementing `Entities`:

- `entity(a, s, o, n)`: `ov.find(s, o, n)`; if `Some(j)` return `Some(nbase + j)`; else
  `inner.entity(a, s, o, n)`. The address `a` is ignored by the overlay and passed to `inner`.
- `attrs(id)`, `tags(id)`: `id < nbase` → `inner.attrs(id)`; else `ov` entry `id - nbase`, reading
  0 out of range (as `rd_at` does).
- `is_ancestor(id, s, o, n)`: `id < nbase` → `inner`; else a linear scan of the ancestor key list
  of entry `id - nbase`, comparing key bytes; false out of range.
- `large()`: `inner.large()`.

Who answers what, for a UID `u`:

| `u` is | `entity(u)` | `is_ancestor(id, u)` for base `id` | for overlay `id` |
|---|---|---|---|
| an entity of the base | base id (overlay misses; rejected as an added key) | base index | — |
| only a parent in the base (no data) | overlay id if added (allowed only with no direct parents), else `None` | base index, unchanged | overlay list |
| an added entity | `nbase + j` | base index (a base entity lists it only if the base names it as a parent, and then it has no parents, §4.5 rule 6) | overlay list |
| unknown | `None` | `false` | `false` |

Order of the two lookups. Overlay first costs every base lookup one overlay miss: for k = 1 a
`u64` fingerprint compare. Base first costs every lookup of an added UID a full base binary
search (7 steps for 100 entries) and a miss in `Hinted` (its table is only filled on hits). The
motivating case has the principal added, and a policy reads it many times, so the overlay is searched
first. `overlaid_storeR` (§7.3) uses only that the two key sets are disjoint on entities, which
`prepare_overlay` enforces, and not the order of the lookups. The Lean instance `OvI` has the order that
the Rust code has, so switching to base-first changes `Overlaid::entity` and the case split in the proof
of `overlaid_storeR`, and nothing else.

Interaction with the other layers.

- `Resolved<E>` (struct `Resolved` in `exec.rs`): `exec_prog` wraps `ents` in `Resolved` when `ents.large()`, and
  `Resolved::entity` caches `inner.entity` for the principal and resource addresses. With
  `Overlaid` as `inner`, the cached value is the overlay id, so nothing changes. `large()`
  forwards to the base, so a base of about 100 entities (below `LARGE = 256`) does not use
  `Resolved`. If the base is larger, `Resolved` sits above `Overlaid` and works as it does.
- `Hinted` (`store.rs`): the overlay path wraps it, `Overlaid { inner: &Hinted, ov }`. The hint
  table is only filled when the base lookup hits, so it never holds an overlay id. `Hinted`
  is used when `store.entries() >= HINTED_MIN` (48), as on the no-overlay path. Below that the overlay wraps the
  plain `UncheckedStore`.
- `Memoized` / `turbo-memo`: the overlay path does not use it. The memo gate
  (`memoized`, `memo_probe`) records hits per run on the no-overlay path, and overlay runs would
  change its statistics. Overlay runs call the kernel with `Hinted` or the plain store, whatever
  `memoized` says. This differs from the no-overlay path, which takes `Memoized` when `set.memoized(store)`
  holds (`authz.rs`: `reads_entities && (entries >= HINTED_MIN || memoized)`). The memo is an
  optimization with an equal-answers contract, so leaving it out cannot change a result, and §11 has a
  test that a memoized set gives equal answers on both paths.
- `turbo` index lookups (the `lookup` module of `store.rs`): unchanged. `Overlaid` calls the layer
  below it, and the overlay's own `find` is the kernel's, not a `turbo` one.
- The existing generic functions `is_authorized`, `decide`, `exec_prog` are not edited. They are
  instantiated one more time, at `Overlaid<Hinted>` and `Overlaid<UncheckedStore>`. The code of the
  existing instantiations is not touched by this change.

### 3.3 The overlay data structure

`Overlay` is a `SortedIndex`-shaped record that is not sorted, plus `nbase`. It uses the existing
`SortedIndex` field layout (`keys, starts, fps, has_data, attrs, tags, anc_start, ancs`) for two
reasons: the schema check functions `check_entity`, `ancestors_ok` and `ancestors_are` already take
a `&SortedIndex` and only read `key(i)`, `attrs`, `tags`, `anc_start`, `ancs`, so they run on
the overlay unchanged (§6); and the lookups need no new reader functions.

Layout, for k added entities:

- Entries `0 .. k-1` are the added entities, `has_data = true`, `attrs[j]` and `tags[j]` the
  request-segment addresses of the packed records, `fps[j]` the fingerprint of its key.
  `fps` is set for every entry, ancestor occurrences included, so the layout satisfies the invariant
  `IxOK0` of §6 (`IxOK` without `sorted`).
- Following them, one entry per ancestor occurrence, `has_data = false`, `attrs = tags = 0`.
  `ancs[anc_start[j] .. anc_start[j+1]]` are the entry numbers of the ancestors of entity `j`.
  Duplicates across entities are not merged. Per entity the ancestor list has no duplicates
  and at most 64 entries (`prepare_overlay`, §4.3). An ancestor occurrence entry is just the place where its key bytes are
  stored, so there is no hash table and no sort.

Alternative: reuse `build_index` on the added entities. Its proofs (`IndexBuild.lean`) and its `IndexSem` relation exist, so the proof cost is zero. Its time is
not: `UncheckedStore::new` allocates on every call (a hash table, two sorts, the closure marks, five
checks), and the store rebuild of §11.1 takes 57 µs per request for k = 1, against about 1 µs for the
whole overlay call. Rejected on per-request cost.

Alternative: keep the overlay sorted and binary-search it. For k ≤ 16 a binary search saves at most
three compares against a linear scan and needs the sorted-order invariant and a sort. Rejected.

`find` is a linear scan over `j < k`: compare `fps[j]` with the fingerprint of the query, then the
length, then the bytes. `OVERLAY_MAX = 16` bounds it, so the added cost of one lookup is at most 16
`u64` compares and is paid only on the overlay path. `is_ancestor` on an added entity is a linear scan
of its ancestor run, at most 64 keys (rule 7), so it is linear in the ancestor count of that entity.


## 4. Kernel design (`cedarx/kernel/src/overlay.rs`)

### 4.1 Constants, types

```rust
pub const OVERLAY_MAX: usize = 16;          // added entities per request
pub const OVERLAY_MAX_PARENTS: usize = 16;  // direct parents of one added entity
pub const OVERLAY_MAX_ANCS: usize = 64;     // distinct closed ancestors of one added entity

pub struct Overlay {
    pub nbase: u32,             // entries of the base index
    pub k: u32,                 // added entities; `ix.has_data[i]` iff `i < k`
    pub ix: SortedIndex,        // entries as in §3.3; not sorted, not `check()`ed
}

pub enum OverlayError {         // the u32 is the position in the argument slice
    Malformed,                  // phase 0, or a key to copy shorter than 8 bytes (not a rule)
    TooMany,                    // rule 1
    ShortKey(u32),              // rule 2
    DuplicateAdded(u32),        // rule 3
    TooManyParents(u32),        // rule 4
    InBase(u32),                // rule 5
    NamedByBase(u32),           // rule 6
    TooManyAncestors(u32),      // rule 7
    TooLarge,                   // rule 8
    ParentIsAdded(u32),         // rule 9
}

pub struct Overlaid<'a, E: Entities> { pub inner: &'a E, pub ov: &'a Overlay }
```

16 added entities is far above the 1 or 2 the use case needs and keeps every loop short. 64 closed
ancestors per added entity is above the ancestor count of the entities in the benchmark fixtures. An
added entity above the limit is refused (§4.5); the limit sets the size of the scratch array
(`k * OVERLAY_MAX_ANCS` slots), so changing it changes the allocation and the bounds of V4, which Verus checks.

### 4.2 Functions

All buffers are caller-owned. `&mut` out-parameters are cleared and refilled, so their capacity is
kept between requests. Aeneas translates a `&mut` parameter into an extra component of the result
tuple, and §7 writes the statements in that shape.

- `Overlay::find(&self, s: &Vec<u8>, o: usize, n: usize) -> Option<u32>`: the least `j < k` whose key
  is `s[o..o+n]`. Total, like `SortedIndex::find` (`SortedIndex::find` in `index.rs`, no `requires`): it returns `None`
  when `n < 8` or `o + n > s.len()`, because `Entities::entity` has no precondition and the VM passes
  whatever `uid_key` returns. The same holds for the fingerprint it computes, which is 0 for such a
  range, as `fingerprint` in `index.rs` does.
- `Overlay::is_ancestor(&self, j: usize, s: &Vec<u8>, o: usize, n: usize) -> bool`: some key in the
  ancestor run of entry `j` is `s[o..o+n]`. Total: `false` when `j >= k`, `n < 8` or `o + n > s.len()`.
  `anc_find` of the index is total the same way.
- `overlaid_entity<E: Entities>(e: &E, ov: &Overlay, s: &Vec<u8>, o: usize, n: usize) -> Option<u32>`:
  calls `Entities::entity` on `&Overlaid { inner: e, ov }`. It exists for extraction only (an Aeneas
  root, `verif/scripts/extract.sh`): it is what `index_entity` is for the index. The main crate does not call it.
- `prepare_overlay(base: &SortedIndex, fe: &KEntities, sc: &mut KEntities, ov: &mut Overlay) ->
  Result<(), OverlayError>`: the one entry point the main crate calls (§4.3). `fe` is the direct
  parent lists and is not trusted: phase 0 validates it. `sc` is scratch that ends up holding the closed lists, `ov` the result. On `Err`,
  `ov` and `sc` hold unspecified contents, and the next call clears them.
- `check_overlay(ks: &KSchema, st: &Vec<u8>, rq: &Vec<u8>, ov: &Overlay) -> bool` (§6).

`fe` is the existing `KEntities` shape (`buf, off, pst, attrs, tags`): the key bytes of the added
entities and of their direct parents in one buffer, the parent ranges, the two record addresses of
each added entity. The main crate writes it exactly as `Store::new` writes its `KEntities`, except
that the parents are the direct parents and the addresses carry segment 1.

### 4.3 `prepare_overlay`: three phases in one function

It is one function because the order of the checks and the closure is part of what is proved: the
closure must not run on input that phase A has not accepted. Aeneas does not accept `continue`, `break`
or a `return` out of an inner loop, so each inner loop is its own function with a `while .. && ok` loop that
keeps the error in a result, and the offsets and counts of entity `i` are read by a separate function
(`added_at`).

Phase 0, shape of `fe`. `fe` is written by the untrusted main crate, and a Verus `requires` is not
enforced at an unverified call site, so the kernel checks it, as `build_index` does for its input
(`flat_keys` and the `pst` length check in `build_index.rs`). Let `ne =
fe.attrs.len()` and `ni = fe.off.len() - 1`. The function returns `Malformed` unless: `fe.off` is
non-empty and `ni < u32::MAX - 1`; `fe.buf.len() ≤ u32::MAX`; `items_ok(fe.buf, fe.off, ni) == 0` (the
`pub(crate)` function of `build_index.rs`: every item lies inside `buf` and has at least 8
bytes, offsets non-decreasing); `fe.tags.len() == ne`; `ne ≤ ni`; `fe.pst.len() == ne + 1`; `fe.pst`
non-decreasing, `fe.pst[0] ≥ ne` and `fe.pst[ne] ≤ ni`. The Lean predicate is `FeShape` (§7.1). This
makes `ShortKey` of rule 2 unreachable through `prepare_overlay` (the kernel test reaches it by calling
`validate` directly), but the rule stays as a second guard that costs one compare. After phase 0 every later read of `fe` is in range, so no later step needs a
`requires` about `fe`.

Phase A, validation. In this order, returning the first violation found. The order is by entity
position first, then by rule within an entity (rules 2, 3, 4, 5, 6, 9 for entity 0, then the same for entity
1, and so on); rule 1 comes before all of them.

1. `k > OVERLAY_MAX` → `TooMany`.
2. For each added entity `i` in slice order: key shorter than 8 bytes → `ShortKey(i)`; key equal to the
   key of an added entity `i' < i` → `DuplicateAdded(i)` (a linear scan over at most 15 earlier
   keys); more than `OVERLAY_MAX_PARENTS` entries in its parent range `pst[i]..pst[i+1]` (duplicates
   counted) → `TooManyParents(i)`; `base.entity(key)` is
   `Some` → `InBase(i)`; the base has an entry for the key with `has_data` false, and `i` has at least
   one direct parent → `NamedByBase(i)`; some direct parent has the key of one of the `k` added entities,
   itself and later ones included → `ParentIsAdded(i)` (rule 9; at most 16 parents against at most 16 keys).

Phase B, closure. Precondition: phase A succeeded, so `k ≤ 16`, keys are distinct and at least 8
bytes, every added entity has at most 16 direct parents, and no direct parent of an added entity is the
key of an added entity (rule 9). The scratch `sc` holds, for each added entity `j`, a list `A_j` of
references in a flat array of `k * OVERLAY_MAX_ANCS` `u32` slots with a length per entity. A reference
`r < ni` is item `r` of `fe` (a parent key), and `r ≥ ni` is entry `r - ni` of the base (a base ancestor
key). No key bytes are copied in this phase. `add_unique(j, r)` appends `r` to `A_j` unless a key with
equal bytes is there. When it would append, it tests the count of `A_j` first and fails with
`TooManyAncestors(j)` if `A_j` would pass `OVERLAY_MAX_ANCS`; only then does it add the key length to
`tot` and fail with `TooLarge` if `tot` reaches `u32::MAX`. The counter `tot`, a `usize`, starts at
`fe.buf.len()`; each append that passes the count test adds the key's byte length to it. So `tot`
over-approximates the key bytes of `ov` (see phase C), and the offsets, which are `u32`, cannot overflow.

For each added entity `j` and each direct parent `p` of it, in order: `add_unique(j, p)`. If `base.entity(p)`
is `Some(b)`, then for each ancestor id `a` of `b` in the base: `add_unique(j, ni + a)`. A base ancestor
key is added only when it is not yet in `A_j`.

Why this is the closure. By rule 9 no parent of `j` is an added entity, so every direct parent is a base
entity with data, a UID the base names only as an ancestor or parent, or an unknown UID. A base entity's
ancestors are closed (`es_b.Transitive`), so one hop from a base parent reaches everything reachable from
it. The only added entity a base ancestor list can name is one that the base mentions only as a parent
(rule 6), and rule 6 gives it no parents, so no edge leaves it. A parent that is not an entity
contributes its own key and nothing else, as in `build_index`. So the closed ancestors of `j` are
exactly the direct parents plus the base ancestors of the parents that are base entities. There are no
cycles among added entities (rule 9 rejects them), no intermediate added vertex, and no fixpoint.

Phase C, build. Fill `ov`: `nbase = base.has_data.len()`; entries `0..k` are the added entities
(`has_data` true, `attrs`/`tags` from `fe`, key bytes copied, `fps[j]` the fingerprint of the key);
then one entry per element of each `A_j`, in order, `has_data` false, `attrs = tags = 0`, key bytes
copied from `fe.buf` or from the base with a total read (`rd_u8`), `fps` computed; `starts` and
`anc_start` as prefix sums; `ancs[anc_start[j]..anc_start[j+1]]` the entry numbers of `A_j`. The
ancestor occurrence entries have empty ancestor runs: `anc_start` has `m + 1` entries for `m` entries,
and `anc_start[k..=m]` all equal the total. A base key shorter than 8 bytes, which a base built by
`build_index` does not have, gives `Malformed`. Because the reads are total, `prepare_overlay` has no
`requires` on `base` (§7.2). Rule 8's first check, `nbase ≥ u32::MAX`, `nbase + k ≥ u32::MAX` or
`nbase + ni ≥ u32::MAX` (the last bounds the references of phase B) → `TooLarge`, is made
after phase A has accepted every entity and before phase B starts, so it comes after rules 1 to 7 for all
entities and before any closure work. The key bytes of `ov` are the `k` added keys, which
are in `fe.buf`, plus the ancestor keys, so they number at most `tot`, which phase B has kept below
`u32::MAX`. The entry count is at most `k + k * OVERLAY_MAX_ANCS ≤ 1040`, so it cannot overflow and has
no check.

Cost. Phase A is `O(k²)` fingerprint-free key compares plus `k` base lookups, and rule 9 adds at most 16
parents times `k` keys per entity. Phase B is `O(Σ_j p_j · a)` for `p_j` parents and `a` ancestors per
base parent, each insertion a scan of at most 64 keys. The worst case the constants allow is 16 entities
with 16 parents of 4 ancestors each, a few thousand key compares. §11.1 measures the limits.

### 4.4 Why the closure is in the kernel

`Store::new` passes direct parents and `build_index` closes them, so Cedar JSON, which has only direct
parents, works. A caller adding `User::"alice"` with parent `Group::"eng"` expects `alice in
Group::"all"` to hold when the base has `eng in all`. The closure of an added entity needs the base
index, which only the kernel holds. Alternatives:

| Alternative | Proof | Per request | Main crate | Verdict |
|---|---|---|---|---|
| Closure in the main crate | none, but the theorem assumes it | same | more untranslated code, unchecked by Verus | Rejected: the unverified code around the kernel is kept minimal |
| Caller passes full ancestor sets, kernel checks closure | a proved checker, about the size of the closure step | a second pass | none, but every caller must close against an index it cannot see; `Entity::parents` is documented as direct parents | Rejected for usability |
| Kernel closes, proof assumed (`KRel` on the output) | zero | same | same as chosen | Rejected: the guarantee would not cover the closure |
| Kernel closes in one step (rule 9), proof of the least closure | the cost of §7.3 `prepare_overlay_spec`, with no path argument | same | same as chosen | **Chosen** |
| Kernel closes over added-to-added edges (fixpoint) | `prepare_overlay_spec` plus a fixpoint invariant | same | same as chosen | Not implemented |

Rule 9 (§4.5) rejects an added entity whose parent is an added entity, so the closure is one step
over the base and needs no fixpoint over the added entities. The price is the restriction of rule 9 (§12).

### 4.5 Rejection rules and errors

All nine rules, and the phase 0 shape check, run before anything reaches the VM, in the order of §4.3.
`Malformed`, `ShortKey` and `TooLarge` are guards for the proofs and the buffer sizes, not user mistakes.
`Malformed` is not a rule: it means the main crate wrote a `KEntities` that violates `FeShape` (§7.1),
which cannot happen for the main-crate code that §8 describes.

| # | Rule | Error | Reason |
|---|---|---|---|
| 1 | more than 16 added entities | `TooMany` | lookups are linear scans |
| 2 | key of fewer than 8 bytes | `ShortKey(i)` | a UID key has two `u32` lengths, so a key the main crate wrote is at least 8 bytes; `fingerprint` reads the last 8 bytes and the proofs require it |
| 3 | key equal to an earlier added key | `DuplicateAdded(i)` | one map key with two values; `Store::new` rejects it too (`SchemaError::DuplicateEntity`) |
| 4 | more than 16 entries in the parent range of `i`, duplicates counted | `TooManyParents(i)` | bounds the cost of phase B. The main crate writes one range entry per element of `Entity::parents`, so the count is the length of that list; `KDirect.par_len` (§7.1) says so |
| 5 | `base.entity(key)` is `Some` | `InBase(i)` | the overlay must not change a base entity's data; the combined store has one entry per UID. On the checked path the base need not hold the schema's actions; adding a schema action is `InBase` all the same, as over the base with every action (`CompiledSchema::overlay_actions`, `docs/DESIGN.md` §4.1) |
| 6 | the base names the key only as a parent (`has_data` false) and `i` has a direct parent | `NamedByBase(i)` | base entities list that UID among their closed ancestors. If it gained ancestors, every base entity below it would need them too (`Transitive`). With no parents nothing changes for base entities, so it is accepted: the UID goes from named to an entity with data |
| 7 | closed ancestors of `i` exceed 64 distinct keys | `TooManyAncestors(i)` | bounds `is_ancestor`, the check and phase B |
| 8 | `nbase + k ≥ u32::MAX`, or the byte counter `tot` of §4.3 reaches `u32::MAX` | `TooLarge` | ids and offsets are `u32`. The entry total is at most 1040 and needs no check |
| 9 | a direct parent of `i` is the key of an added entity (itself and later ones included) | `ParentIsAdded(i)` | the closure is then one step over the base (§4.3). `EntitiesError::ParentIsAdded` in the main crate |

Rule 9 is checked for entity `i` after rules 2 to 6 of `i` and before the rules of entity `i + 1`.

Not rejected, and why.

- Parents that are base entities, base-named UIDs, or unknown UIDs. A parent that is not an entity
  contributes its own key and nothing else, as in `build_index`.
- An added entity of action type. On the unchecked path it is an entity like any other. On the
  checked path a schema action is rule 5, whether or not the base holds it, and any other `Action`
  UID fails `check_entity` (no action entry in the schema, `find_action_sorted` returns `None`).

Which inputs the equivalence covers. The theorems of §7 are about accepted inputs. For the inputs
a rule rejects, the overlay is defined to differ from `Store::new(base ++ added)`:

- Rules 1 to 4, 7, 8 reject inputs `Store::new` would build (more than 16 entities, an entity with
  more than 16 parent entries, more than 64 closed ancestors, and so on). Rule 4 counts the entries of
  the list as given, so an entity whose 17 entries contain duplicates is rejected although it has fewer
  distinct parents. The user's remedy is to build a new base store with these entities, or to remove the
  duplicates.
- Rule 3 and rule 5 reject what `Store::new` rejects (`DuplicateEntity`), except one class. A schema
  action added to a checked base: `Store::new(base_list ++ added)` accepts it (the store holds the
  action entity, which the schema check holds to the schema's ancestors), and the overlay returns
  `InBase`, because on the store with every schema action an added action entity would replace a base
  entity.
- Rule 6 with a parent: `Store::new` accepts it. The overlay rejects it. The remedy is a new base
  store.
- Rule 9: `Store::new` accepts an added entity whose parent is another added entity, a cycle among
  added entities, and a self-parent (`build_index` closes them, `store.rs` test `index_lookups`). The
  overlay rejects all three: added entities cannot have parents among added entities. The remedy is a
  new base store, or giving the added entity only base parents.

The differential test of §11 asserts the exact error on each of these classes and equality on every
other input.

Every error is recoverable and the caller gets it as a value. After an error, the session is usable.
The request buffer is cut back to its length at the call by a drop guard (§5.3), including on a
panic. Nothing is logged: the crate has no logging.

## 5. Main crate and API

### 5.1 What the caller writes

Without added entities:

```text
let schema = CompiledSchema::from_bytes(cesc)?.into_shared();
let set = PolicySet::from_bytes(&schema, cepa)?;
let store = Store::from_json(&schema, json)?;
let mut s = Session::new(&set, &store);
let r = s.is_authorized(&req)?;
```

With added entities (§5.5):

```text
let extra = [Entity::new(uid).attr(..).parent(..)];
let r = s.is_authorized_with_entities(&req, &extra)?;
let r = s.is_authorized_with_entities_into(&req, &extra, &mut out)?;   // reused Response
let d = s.decide_with_entities(&req, &extra)?;                         // Session<Decision>
```

and the same three on `UncheckedSession` (with `internals`), and on `PolicySet` /
`UncheckedPolicySet` taking `(vm, store, &mut LoadedRequest, &[Entity])`. The policy-set methods take
`&mut LoadedRequest`, where the existing ones take `&LoadedRequest`, because they append and cut back
the request buffer (§5.3). `Session` and `UncheckedSession` own their request, so their callers see no
difference. Sets with templates return `EntitiesError::Templates` (§5.4). The `Entity` type is the
public `cedarx::Entity` that `Store::new` takes, with `parents` as direct parents. Nothing new is
needed with compiled policy sets: the same `.cepa`, `.cesc`, `PolicySet::from_bytes` and `Store::from_json`, with
no compile step and no new file. The checked methods validate
the added entities against the compiled schema the `PolicySet` already holds.

An empty slice runs the existing code path (no `Overlaid`, no packing), so a caller that
sometimes has nothing to add pays nothing.

### 5.2 Alternatives for the API shape

| Shape | Verdict |
|---|---|
| Per call: `&[Entity]` argument on the session methods | **Chosen.** The values go into the per-thread request buffer, which is where decision 1 puts them, and the added entities typically differ per request. |
| A reusable `Overlay` object built once and passed to many calls | Rejected. The values must be in a segment the kernel can address, and the only per-request one is the request segment, which `repack` clears. A persistent object would need its own segment (decision 1, option D) or would have to be re-packed on each call anyway. It would also bind the object to one base store (ids depend on `nbase`), which needs a guard. |
| Both | Rejected: the second shape buys nothing without the first one's segment. |
| `Session::add_entities(&mut self, ..)` stateful, then `is_authorized` | Rejected: state that persists across calls invites stale entities in the next request. |

The names are in §5.5. A schema failure uses the existing `AuthzError::Invalid(SchemaError::Entity(uid))`;
a packing failure the existing `AuthzError::Layout`.

`AuthzError` (`cedarx/src/authz.rs`) and the new `EntitiesError` are `#[non_exhaustive]`, so adding a
variant does not break a downstream `match`. The alternative to a new `Entities` variant is to reuse an
existing one (`Layout` or `Invalid` with a new `LayoutError` or `SchemaError` case), which would report overlay
errors under names that do not describe them.

Mapping of every kernel error. The `String` is the display form of the offending added entity's UID, built
only on the error path.

| `OverlayError` | `EntitiesError` |
|---|---|
| `Malformed` | `Malformed(String)` with an empty UID; cannot occur for the main-crate code of §8 |
| `TooMany` | `TooMany` |
| `ShortKey(i)` | `Malformed(String)` with the UID; cannot occur for a key the main crate wrote, reported instead of panicking |
| `DuplicateAdded(i)` | `DuplicateAdded(String)` |
| `TooManyParents(i)` | `TooManyParents(String)` |
| `InBase(i)` | `InStore(String)` |
| `NamedByBase(i)` | `NamedByStore(String)` |
| `TooManyAncestors(i)` | `TooManyAncestors(String)` |
| `TooLarge` | `TooLarge`; also when the key buffer of `fe` passes `u32::MAX` or the parent count overflows `u32` in the main crate |
| `ParentIsAdded(i)` | `ParentIsAdded(String)` |
| (set with templates) | `Templates` |

### 5.3 One call, step by step (`UncheckedPolicySet::is_authorized_with_entities_into`)

Signature: `(&self, vm: &mut Vm, store: &UncheckedStore, req: &mut LoadedRequest, added: &[Entity],
out: &mut Response) -> Result<(), AuthzError>`. It takes `&mut LoadedRequest`, unlike
`is_authorized_into`, which takes `&LoadedRequest`, because it appends to the request buffer and cuts it
back. `Session` and `UncheckedSession` own their request, so their methods hide this.

External inputs and their validation.

| Input | Required | Type and limits | On violation |
|---|---|---|---|
| `added` | optional (empty means the existing path) | at most 16 entities, checked before anything is packed | `EntitiesError::TooMany` |
| each `Entity` UID, attributes, tags | required | what `Store::new` accepts: the same `fill_record` and `pack_pfields` | `AuthzError::Layout(LayoutError)`, as `Store::new` |
| `Entity::parents` | optional | at most 16 per entity; a parent may be any UID | `EntitiesError::TooManyParents` |
| the request in `req` | required | a request that `repack` has filled and `check` has accepted, as for the existing methods | as the existing methods |
| the set | required | a set without templates | `EntitiesError::Templates`, see §5.4 |

Steps.

1. `added.is_empty()` → call `is_authorized_into`. Done. `added.len() > OVERLAY_MAX` →
   `EntitiesError::TooMany`, before anything is packed (the kernel checks rule 1 again).
2. If the set has templates (`self.tpl.is_some()`) → `EntitiesError::Templates`.
3. Create a drop guard `TailGuard` that owns the `&mut ArenaBuf` (a reborrow of `req.arena`) and
   `len0 = req.arena.data.len()`, and implements `Deref` and `DerefMut` to the `ArenaBuf`. Steps 4 and 6
   do not touch `req.arena` any other way: the packing in step 4 writes through `&mut *guard`, and the
   kernel call in step 6 reads `&guard.data` as the request segment. The kernel call also needs `req.vars`
   and the store, which are other fields, so the borrow checker accepts the disjoint field borrows (the
   code takes them by field, not through a `LoadedRequest` method). The guard's `drop` truncates the
   buffer to `len0`, with no `unsafe`. Every exit below, including an unwind, restores the buffer, so a tail
   never survives a call. A caller that reuses a `LoadedRequest` without `repack` therefore sees the
   buffer `repack` made, and `len0` is the `rq0` of the theorems.
4. For each added entity, write its key and its direct parents' keys into `vm.ov.fe` (a `KEntities` with
   reused buffers), `fill_record` its attributes and tags into reused `PValue` scratch (one pair of
   records per position in `added`, so that two added entities of different attribute shapes do not
   reallocate the key buffers on every call), and
   `pack_pfields(&mut req.arena, .., 0, &mut stack)` for attributes then tags, pushing both addresses.
   On `LayoutError` return `AuthzError::Layout`.
5. `prepare_overlay(store.index(), &vm.ov.fe, &mut vm.ov.sc, &mut vm.ov.ov)`. On `OverlayError` map it (§5.2) and
   return.
6. Choose the base layer. `hinted = self.reads_entities && store.entries() >= HINTED_MIN`: `Hinted` over the
   store when true, the plain store when false. This is not `self.hinted(store)`, which also holds when
   `self.memoized(store)`; the overlay path never uses `Memoized` (§3.2). Call
   `cedarx_kernel::is_authorized` with `&Overlaid { inner: that, ov: &vm.ov.ov }`, with the store segment
   `store.arena.data` and the request segment `req.arena.data`, which has the tail.
7. Drop the guard (the buffer is cut back). Return.

`Session::is_authorized_with_entities_into` (checked) runs the existing `self.check(store, req)`
(compiled-schema id and `check_loaded`, on the request without a tail) first, then the steps above, with,
between steps 5 and 6, `compiled_schema.check_overlay(&store.store.arena.data, &req.arena.data, &vm.ov.ov)`
(`pub(crate)`); a rejection → `AuthzError::Invalid(SchemaError::Entity(uid))`, with the first added
entity that the kernel's `check_entity` rejects. So the order of the errors is:
the request check (checked path), `TooMany`, `Templates`, packing, the rules, the overlay check.

The `decide` variants are the same with `cedarx_kernel::decide`.

Failure table.

| Failure | Recoverable | Caller receives | Logged |
|---|---|---|---|
| templates in the set | yes | `AuthzError::Entities(Templates)` | no |
| `LayoutError` while packing an added entity | yes | `AuthzError::Layout(e)` | no |
| rules 1 to 9 | yes | `AuthzError::Entities(..)` per §5.2 | no |
| `check_overlay` false | yes | `AuthzError::Invalid(SchemaError::Entity(uid))`, the error the base check gives for an invalid entity | no |
| request segment past `SEG_MAX` while packing | yes | `LayoutError::TooLarge` through `AuthzError::Layout` | no |
| VM failure in the run | as on the no-overlay path | `OutOfMemory`, as there | no |
| panic inside the call (kernel or main crate; `Entity` has public fields and no accessors, so no user code runs) | the process unwinds | the guard restores the buffer (a unit test in `cedarx/src/overlay.rs` panics through a `cfg(test)` hook) | no |

The `Vm` has one more field, `ov: OvState` (`cedarx/src/overlay.rs`: `fe`, `sc`, the `Overlay` and the
packing scratch), empty until the overlay path runs. §11.1 compares the no-overlay request path
with and without the field. `UncheckedStore::index()` is crate-private; `ArenaBuf` has `truncate(len)`. Two
`#[doc(hidden)]` methods under `internals`, `UncheckedPolicySet::probe_open_overlay` and `probe_reprepare`,
exist only for `examples/overlay_cost.rs`, which times the phases.

### 5.4 Not covered

- Sets with templates. The end-to-end theorems for them (`end_to_end_t`, `end_to_end_decision_t`,
  `end_to_end_checked_t`, `end_to_end_checked_decision_t`) go through `LinksEnd.link_holds_at` and
  `link_statuses`, which fix `Index.EI` (`LinksEnd.lean` has 13 occurrences of `Index.EI`, and the
  links program reads entities). The overlay theorems do not cover them, so the overlay methods return
  `EntitiesError::Templates` on such a set and the test of §11 checks it. The API docs state this.
- `MultiPolicySet`/`MultiSession` (`multi.rs`), `evaluate`, and `CorrectOnBytesMany.lean`, which
  fixes `Index.EI` (14 occurrences) and has no overlay theorem.
- `Memoized` on the overlay path (§3.2).

### 5.5 API names

Methods, on `Session`, `UncheckedSession`, and (with `(vm, store, &mut LoadedRequest, &[Entity])`) on
`PolicySet` and `UncheckedPolicySet`:

- `is_authorized_with_entities(&req, &[Entity]) -> Response`: authorize with entities added for this request.
- `is_authorized_with_entities_into(&req, &[Entity], &mut Response)`: the same, reusing the caller's `Response`.
- `decide_with_entities(&req, &[Entity])`: the decision-only variant (`Session<Decision>`).

Types:

- `cedarx::Entity`: existing type, reused for the added entities. No new entity type.
- `EntitiesError`, `#[non_exhaustive]`: variants `Malformed`, `TooMany`, `DuplicateAdded`, `TooManyParents`,
  `InStore`, `NamedByStore`, `ParentIsAdded`, `TooManyAncestors`, `TooLarge`, `Templates` (payloads as in the
  table of §5.2).
- `AuthzError::Entities(EntitiesError)`: new variant. `AuthzError` is also marked `#[non_exhaustive]`.

C and CLI inputs: none. The API is Rust only and uses the existing `.cepa`, `.cesc`, `PolicySet::from_bytes`
and `Store::from_json`.

Kernel names, not public: `Overlay`, `Overlaid`, `OverlayError`, `prepare_overlay`, `check_overlay`.

Unchecked-input policy. The unchecked overlay methods
(`UncheckedSession::*_with_entities`, `UncheckedPolicySet::*_with_entities`) inherit the conformance
precondition of `UncheckedPolicySet` (`DESIGN.md` §4.2): the added entities conform to the schema the
policies were compiled against. Rules 1 to 8 are structural checks and still run on the unchecked path. The
theorems of §7.4 assume `hwf`. Nothing is guaranteed outside schema-validated inputs: for non-conforming
added entities on the unchecked path the result is unspecified, and the call does not panic. The doc
comments of every overlay method and the API docs state this. §8 and §11 follow it: the differential test
asserts equality on conforming entities on both paths, and on the unchecked path with non-conforming
entities only that nothing panics (agreement with the rebuilt store is recorded, not required).

## 6. Schema check on the overlay

Spec side. `checkEntities cs es = es.all checkEntity ∧ cs.acts.all (es.contains ·.uid)`, and
`checkEntity cs u d` reads only `u` and its own data `d`. For `es` = `es_b` plus `es_a` (`Overlays`,
§7.1), `checkEntities_union` (`OverlayChecked.lean`) says that a valid base and valid added entities
make a valid combined map:

```lean
theorem checkEntities_union {cs : CompiledSchema} {es_b es_a es : Entities}
    (hcomb : Overlays es_b es_a es)
    (hb : Cedarc.Schema.checkEntities cs es_b = true)
    (ha : ∀ u d, es_a.find? u = some d → Cedarc.Schema.checkEntity cs u d = true) :
    Cedarc.Schema.checkEntities cs es = true
```

The theorem needs no disjointness hypothesis. `hcomb` carries `Map.WellFormed` of `es_b`, `es_a` and `es`
(`Overlays`, §7.1). The proof: `es.toList.all` splits into the two lists by the `toList` characterization
(`hcomb.2.2.2.2`); the base half is the fold of `checkEntities cs es_b`, the added half is `ha` through
`Map.in_list_iff_find?_some`; `acts.all` holds for `es` because every key of `es_b` is a key of `es`
(`find_comb`).

Kernel side. `check_overlay(ks, st, rq, ov)` = for `j < k`: `check_entity(ks, st, rq, &Vec::new(),
&Vec::new(), &ov.ix, j)`. `check_entity` is `pub(crate)`. It reads the attribute
record at `ix.attrs[j]` through `seg`, so the overlay's request-segment addresses work when `rq` is the
real request buffer (the base `check_entities` passes empty `rq`, `li`, `wk`). Its ancestor checks
(`ancestors_ok`, `ancestors_are`) read `ix.anc_start`, `ix.ancs`, `ix.key`, which the overlay layout
provides (§3.3), and they test membership, so repeated keys in an ancestor run do not change the answer.

What carries over from the base's check. The base `Store` was checked by `check_store` with the
same compiled schema (`Store.compiled_schema` equals the `PolicySet`'s, tested at each call by
`PolicySet::check`) and is immutable, so `checkEntities cs (addActions cs es_b) = true` stays true,
and the index of the base holds `dropActions cs es_b`, the entities of `es_b` that are not actions of
the schema. The overlay check
adds `checkEntity` for each added entity and nothing else, so no base entry is visited and the cost is
`O(k)` in the number of entries visited. Each `check_entity` is linear in the size of the entity's
record and ancestor list.

Alternatives for the incremental check, with costs. "Per request" counts entries visited.

| Alternative | Proof | Per request | Main crate | Verdict |
|---|---|---|---|---|
| (a) Rebuild the combined index and run `check_entities` on it | none new: `check_entities_sound` and `build_index_sem` apply as they are | the whole-store rebuild (57 µs per request on the store of §11.1) plus `entries_ok` over every entry of about 100; the base `KEntities` is not kept by `UncheckedStore`, so it is also rebuilt from the index | none | Rejected: it is the cost the overlay exists to avoid |
| (b) `check_entity` on each added entity of the overlay (`check_overlay`) | per-entity lemmas stated for `IxOK0` and any segment (`check_entity_sound_at`), plus `check_overlay_sound` and `checkEntities_union` | `k` entries visited, no allocation, each linear in the entity's record and ancestor list | none beyond the call | **Chosen** |
| (c) Run the whole-store function over a one-off `SortedIndex` built from the added entities alone (`build_index`) | none new for the check itself, but the closed ancestor lists of the added entities would have to be the parent lists, and the index would lack the base ancestors it names | `build_index` per request with its allocations, plus the `check_entities` calls | extra code to build the index | Rejected: more time than (b), the same segment generalization is needed (the records are in the request segment, and `check_entities` passes an empty `rq`), and the result is not the check of the combined store |

What is not re-run, and why that is sound. `check_overlay` does not check that every schema action is an
entity of the store. The checked base holds no action entity (`check_store` drops them), and a checked run
reads every action of the schema from the compiled schema (`WithActions`). The Lean `checkEntities` that the
proofs use requires every action (`acts.all (es.contains ·.uid)`) of the store with every action added,
`insertActions cs es'`, where `es'` is the added entities and `dropActions cs es_b`; `withActions_storeR`
relates this store to the run on `WithActions` over the overlay. On that store every schema action is an
entity, so the condition holds. Nothing the added
entities do can make it false: rule 5 forbids an added entity with a base key, and the added entities only
add keys. `checkEntities_union` proves it.

Soundness and completeness. The incremental check is equivalent to the whole-store check if it is sound
and complete per entity.

- Sound (`check_overlay` true implies every added entity passes `checkEntity`): proved as
  `check_overlay_sound` (`OverlayChecked.lean`). Its hypotheses are `OvSem ov es_a ds addrs us` (§7.3),
  `hrecs : List.Forall₂ (Pack.EntAt 1 (toBytes rq)) addrs ds` (the records are in the request segment),
  `hcan : ∀ d ∈ ds, Canonical (.record d.attrs) ∧ Canonical (.record d.tags)` and
  `hanc : ∀ d ∈ ds, d.ancestors.WellFormed`; its conclusion is `checkEntity cs us[j] ds[j] = true` for
  every `j < us.length`.
- Complete (every added entity that passes `checkEntity` makes `check_overlay` true): not proved. It is
  part of the completeness gap (header).

The soundness proof rests on `check_entity_sound_at`, which restates `check_entity_sound` for any
segment. The dependencies of `check_entity_sound` (`SchemaCheck.lean`) are `hix.small`,
`hix.starts_mono`, `hix.starts_end` (through `Index.key_in_of`), `hix.key8`, `hix.fp_ok`, `hix.ancs_ok`
(the ancestor ids are below `N` and strictly increasing), `Index.key_spec`, `IndexBuild.kb_length_lt`,
and `IndexSem.sound` for the entry's key, data and addresses; and `Pack.EntAt 0 (toBytes st)` through
`held`/`Pack.segIs_st`. It does not use `sorted`. So `check_entity_sound_at` takes:

- `IxOK0 ix` (`Index.lean`), which is `IxOK ix` without the `sorted` field (`IxOK.ixOK0` converts). The
  overlay satisfies `IxOK0` by the layout of §3.3 (`starts` and `anc_start` non-decreasing, the run of an
  added entity consecutive and so strictly increasing, every key at least 8 bytes by rule 2, `fps[i]` set
  by phase C for every entry).
- The entry's key `kb ix i = ukb u`, its attribute and tag addresses, the two records as
  `OCorr (Mem.ofVecs st rq li wk) …` for the memory the check reads, and the ancestors of `d` as the keys
  of the entry's ancestor run. The records need not be in the store segment.

`check_entity_sound` is the corollary for the store's entries (`IxOK`, segment 0), so `check_entities_sound`
and the checked end-to-end theorems of the base use it as before.

The completeness direction would have to treat action entities. The kernel's `check_entity` compares
`ancestors_are` as a set, while `checkEntity` compares `d.ancestors.toList == a.ancestors` as ordered
lists, so the two differ on an action entity whose ancestor list has another order or a repeat. The
overlay never meets this case on an accepted input. A schema action is a base entity on the checked path
(on the store with every action added, which `checkEntities cs es_b` is stated for), and an added UID is not a base entity (rule 5), so
an added schema action is rejected with `InBase` before `check_overlay` runs. An added entity with an
`Action` type that is not a schema action has no entry in `cs.ets` and none in `cs.acts`, so `checkEntity`
returns `false` through its last branch, and the kernel's `find_action_sorted` returns `None`, so `check_entity`
returns `false`. A proof of the completeness direction would walk the `check_value_complete` chain of
`SchemaComplete.lean` over the packed record at segment 1.

The theorems of §7 need only soundness. The consequence of the missing completeness proof is that a valid
added entity could be rejected with `SchemaError::Entity`, the same error an invalid one gets, and never
that an invalid one is accepted. The differential test (§11) checks completeness on samples.

## 7. Theorems

Status of the proofs. `cedarx/verif/CedarxProofs/Overlay*.lean` has 3973 lines and no `sorry`; each
headline theorem has an `Axioms.lean` guard. The statements below are copied from the Lean files, which
are the reference; index proofs of the form `ds[j]'(by omega)` are written `ds[j]`. Proved:
`LinksEnd.progRunG`; `OvSem`, `ov_find_spec`, `ov_is_ancestor_spec`, `indexEI_entity_lt` (`Overlay.lean`);
`fe_shape_ok_spec`, `validate_spec` (`OverlayPrep.lean`); the closure, `close_direct_loop_spec`
(`OverlayClose.lean`); the layout `build` writes, `build_spec`, `Built.facts` (`OverlayBuild.lean`);
`prepare_overlay_facts` and `prepare_overlay_spec` (`OverlaySpec.lean`); `transitive_left`,
`canonical_split`, `overlay_transitive`, `reqR_extend`, `overlaid_storeR` (`OverlayEnd.lean`);
`end_to_end_overlay`, `_decision` (`CorrectOnBytesOverlay.lean`); `check_overlay_sound`,
`checkEntities_union`, `end_to_end_overlay_checked`, `_checked_decision` (`OverlayChecked.lean`);
`overlay_agrees_with_rebuild`, `_decision` and the four `_proto` variants (`OverlayAgree.lean`).
`SchemaCheck.check_entity_sound_at` is `check_entity_sound` restated for `IxOK0` and any memory;
`check_entity_sound` is its corollary. `IxOK0` is in `Index.lean`.

Not proved, the completeness gap. Two statements are not in the Lean files:

- Every `Err e` that `prepare_overlay` returns is justified. `Malformed` only for a `fe0` that fails
  `FeShape`, and every other `e` only when the rule it names is violated by the added entities
  (§7.3 gives the statement). The part for `TooManyAncestors` needs that every key of the base index is
  the key of a UID, which `IndexSem` does not say and which would need a lemma about `build_index`.
- `check_overlay` returns `true` for every added entity that passes `checkEntity` (§6).

Both concern spurious rejection only. No theorem of §7.4 to §7.6 uses them, and an input they would cover
is refused before the VM runs. The differential tests of §11 assert each rejection class and that no
input without a violated rule is rejected.

`es_b` is the base's entities, `es_a` the added ones, `es` the combined map. The statements use the names
and style of `CorrectOnBytes.lean` and `CorrectOnBytesChecked.lean`. The helper names (`kb`, `ast`,
`anc`, `qb`, `ukb`) are those of `Index.lean` and `IndexBuild.lean`.

### 7.1 The combined map, the closure, and the Rust side

```lean
/-- `es` is `es_b` with `es_a` added: a lookup finds the added entity first. The three maps are
    sorted maps without a shadowed key (`WellFormed`), because `checkEntities` folds over `toList`
    and not over `find?`: a shadowed duplicate has the same `find?` as no duplicate and a
    different `toList.all`. The last conjunct fixes `toList`. -/
def Overlays (es_b es_a es : Entities) : Prop :=
  Map.WellFormed es_b ∧ Map.WellFormed es_a ∧ Map.WellFormed es ∧
  (∀ u, es.find? u = (match es_a.find? u with | some d => some d | none => es_b.find? u)) ∧
  (∀ p, p ∈ es.toList ↔ p ∈ es_a.toList ∨ (p ∈ es_b.toList ∧ es_a.find? p.1 = none))

/-- An added key is not an entity of the base (the kernel's rule 5). -/
def Disjoint (es_b es_a : Entities) : Prop :=
  ∀ u d, es_a.find? u = some d → es_b.find? u = none

/-- `w` is an ancestor of the added entity `j`: one of its direct parents `ps[j]`, or an ancestor in the
    base of a direct parent that is a base entity. Rule 9 makes this the whole closure: no direct parent
    is an added entity, so no path goes through one. -/
def OvAnc (es_b : Entities) (us : List EntityUID) (ps : List (List EntityUID)) (j : Nat)
    (w : EntityUID) : Prop :=
  ∃ (hj : j < us.length), w ∈ ps[j]! ∨ ∃ p ∈ ps[j]!, ∃ d, es_b.find? p = some d ∧ w ∈ d.ancestors

/-- Rule 9 as the later proofs use it: no direct parent of an added entity is an added UID. -/
def NoAddedParents (us : List EntityUID) (ps : List (List EntityUID)) : Prop :=
  ∀ j (hj : j < us.length), ∀ p ∈ ps[j]!, p ∉ us
```

`OvAnc` is what `Store::new(base ++ added)` computes for an added entity from its direct parents
(`build_index`'s closure) when no parent is an added entity, stated without reference to any algorithm.

`Map.WellFormed es_b` and `Map.WellFormed es_a` are hypotheses about the spec inputs, not about code, of
the same kind as `InputsCanonical` (§8). `es_b.WellFormed` would not do: in the Lean environment of the
proofs it resolves to SymCC's `Entities.WellFormed`, which also requires every ancestor to be an entity,
and an added entity with an unknown parent does not satisfy that. `Map.WellFormed es_b` is already a fact about the base: it is the
`Store::new` input after duplicates are rejected, and `es_a.WellFormed` follows from the rejection of
duplicate added UIDs (rule 3) for the map that `KRelDirect` describes. `Map.WellFormed es` is the same
hypothesis `end_to_end` takes through `InputsCanonical req es`. Where the combined map is wanted
constructively, `es := Map.make (es_b.toList ++ es_a.toList)` satisfies the last two conjuncts by
`Disjoint` and the first three by the two well-formedness facts; the statements keep `es` abstract so
that `end_to_end` applies to whatever `es` the caller names.

`transitive_left` and `canonical_split` (§7.3) derive `es_b.Transitive`, `InputsCanonical req es_b` and
`EsCanonical es_a` from the same facts for `es`.

`FeShape fe` is the Lean form of phase 0 (§4.3), with `ne = fe.attrs.length` and `ni = fe.off.length - 1`
(`Overlay.lean`; `gv l i` reads element `i` of a list of `u32`):

```lean
def FeShape (fe : build_index.KEntities) : Prop :=
  0 < fe.off.length ∧ fe.off.length - 1 < 2^32 - 2 ∧ fe.buf.length ≤ 2^32 - 1 ∧
  (∀ t < fe.off.length - 1, gv fe.off t ≤ gv fe.off (t + 1) ∧ gv fe.off (t + 1) ≤ fe.buf.length ∧
      8 ≤ gv fe.off (t + 1) - gv fe.off t) ∧
  fe.tags.length = fe.attrs.length ∧ fe.attrs.length ≤ fe.off.length - 1 ∧
  fe.pst.length = fe.attrs.length + 1 ∧
  (∀ k < fe.attrs.length, gv fe.pst k ≤ gv fe.pst (k + 1)) ∧
  fe.attrs.length ≤ gv fe.pst 0 ∧ gv fe.pst fe.attrs.length ≤ fe.off.length - 1
```

The direct-parent relation is split in two, because a statement about the errors of `prepare_overlay` must
also apply to inputs for which no spec map `es_a` exists, such as two records for one UID with different
data.

`KDirect fe addrs us ps` (`Overlay.lean`) has the list-level fields only: `len_addrs : addrs.length =
fe.attrs.length`, `len_us : us.length = fe.attrs.length`, `len_ps : ps.length = fe.attrs.length`, `key`,
`attrs` and `tags` as in `KRel` (`IndexBuild.lean`), and, for the parents,
`par_len : ∀ k (hk : k < fe.attrs.length), (ps[k]!).length = gv fe.pst (k + 1) - gv fe.pst k` (the main
crate writes one range entry per element of `Entity::parents`, in order, so the range length is the list
length and rule 4 counts duplicates),
`par : ∀ k t, gv fe.pst k ≤ t → t < gv fe.pst (k + 1) → ∃ u ∈ ps[k]!, ib fe.buf fe.off t = ukb u` and
`par' : ∀ k u, u ∈ ps[k]! → ∃ t, gv fe.pst k ≤ t ∧ t < gv fe.pst (k + 1) ∧ ib fe.buf fe.off t = ukb u`.
`KRel`'s `par_anc` and `anc_par` are the same two with `ds[k].ancestors` for `ps[k]`. Nothing in `KDirect`
mentions a spec map, so it holds for a duplicate UID with two different records.

`KRelDirect fe es_a ds addrs us ps` is `KDirect fe addrs us ps` plus `len_ds : ds.length = fe.attrs.length`,
`find : ∀ k (hk : k < fe.attrs.length), es_a.find? us[k] = some ds[k]` and
`all : ∀ u d, es_a.find? u = some d → u ∈ us`. `find` and `all` say `es_a` is exactly the map `us ↦ ds`,
and `OvSem` needs them, so `prepare_overlay_spec` and `MainCrateOverlay.direct` use `KRelDirect`. A
duplicate UID with different data has no `es_a`, so no `KRelDirect` and no `OverlayRun`: such an input is
outside the headline theorems, as the rejected inputs are.

### 7.2 Verus lemmas (kernel, `overlay.rs`)

The crate is verified with `--no-external-by-default`, so every new function is checked for panics,
overflow and termination. The functional meaning of a kernel function is proved in Lean over its Aeneas
extraction, as for `build_index` (`IndexBuild.lean`), whose Verus contracts are no-panic only.
The Verus contracts below therefore give no-panic and well-formedness, and the exact lookup specs that
pair with Lean's `find_spec`, as `spec_find` in `index.rs` does. The rule facts, the closure and the error
meaning are Lean theorems (§7.3) and are not repeated as Verus postconditions. The generic `Overlaid<E>` has
no functional Verus spec, as `Resolved<E>` has none.

```
spec fn ov_wf(ov: &Overlay) -> bool
   // with m = ov.ix.has_data.len(): attrs, tags, fps have m elements; starts and anc_start have m+1,
   // non-decreasing, ending within keys and ancs; fps[i] is the fingerprint of key i (at least 8
   // bytes); every ancs element < m and strictly increasing within a run; has_data[i] iff i < k;
   // k <= OVERLAY_MAX; nbase + k < u32::MAX
spec fn spec_ov_find(ov, s, o, n) -> Option<u32>   // None if n < 8 or o+n > s.len(); else least j < k with key j == s[o..o+n]
spec fn spec_ov_anc(ov, j, s, o, n) -> bool        // false if j >= k, n < 8 or o+n > s.len(); else exists t in
                                                   // anc_start[j]..anc_start[j+1] with key(ancs[t]) == s[o..o+n]

V1  Overlay::find:         requires ov_wf(self);  ensures r == spec_ov_find(self, s@, o, n)
V2  Overlay::is_ancestor:  requires ov_wf(self);  ensures r == spec_ov_anc(self, j, s@, o, n)
V3  Overlaid::{entity, attrs, tags, is_ancestor, large}:
        requires ov_wf(self.ov); no panic, no overflow; the id `entity` returns is nbase + j < u32::MAX
V4  prepare_overlay:       no requires: phase 0 validates `fe`; base keys are read with `rd_u8`, a total read.
        ensures: no panic, no overflow, termination, for every `fe`, `sc`, `ov` and `base`;
                 Ok ==> ov_wf(ov)
V5  check_overlay:         requires ov_wf(ov); no panic
```

V1 and V2 have no range `requires`, so V3 discharges them for any argument the VM passes.
The Lean lemmas `ov_find_spec` and `ov_is_ancestor_spec` below keep the range hypotheses, as `Index.find_spec`
does, and `overlaid_storeR` supplies them from `KeyAt`. The total Verus spec and the conditional Lean
statement agree on the range where both speak.

V4 has no requirement on `base`. Phase C copies key bytes of base ancestors, and `SortedIndex::key(i)` does
not check that its range lies inside `ix.keys`; the copy reads the bytes with `rd_u8`, which returns 0 out
of range, so no base can make it panic, and a base key shorter than 8 bytes gives `Malformed`. The Lean
side gets `IxOK` of the base from `build_index_sem`. A `requires` on the well-formedness of the base would put it among the trusted main-crate
hypotheses (§8).

`cedarx/kernel/verus/verify.sh` checks the Verus contracts of the module.

V4's closure is not stated in Verus; it is `prepare_overlay_spec` in Lean (§7.3).

### 7.3 Lean lemmas (`verif/CedarxProofs/Overlay*.lean`)

The overlay as the kernel holds it:

```lean
structure OvSem (ov : overlay.Overlay) (es_a : Entities) (ds : List EntityData)
    (addrs : List (Std.U32 × Std.U32)) (us : List EntityUID) : Prop where
  ixok    : IxOK0 ov.ix
  lens    : ds.length = us.length ∧ addrs.length = us.length
  kk      : ov.k.val = us.length
  k_le    : us.length ≤ 16 ∧ us.length ≤ N ov.ix
  small   : ov.nbase.val + us.length < 2^32 - 1
  nodup   : us.Nodup
  find    : ∀ j (hj : j < us.length), es_a.find? us[j] = some ds[j]
  all     : ∀ u d, es_a.find? u = some d → u ∈ us
  key     : ∀ j (hj : j < us.length), kb ov.ix j = ukb us[j]
  data    : ∀ j (hj : j < us.length), hasData ov.ix j = true
  attrs   : ∀ j (hj : j < us.length), ov.ix.attrs.val.getD j 0#u32 = addrs[j].1
  tags    : ∀ j (hj : j < us.length), ov.ix.tags.val.getD j 0#u32 = addrs[j].2
  anc     : ∀ j (hj : j < us.length) u', u' ∈ ds[j].ancestors ↔
              ∃ t, ast ov.ix j ≤ t ∧ t < ast ov.ix (j + 1) ∧ kb ov.ix (anc ov.ix t) = ukb u'
```

(`IxOK0` is `IxOK` without `sorted`, §6. `anc` is a membership statement, as `IndexSem.sound`'s.)

The lookups:

```lean
theorem ov_find_spec {ov : overlay.Overlay} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} (hs : OvSem ov es_a ds addrs us)
    (s : alloc.vec.Vec Std.U8) (o n : Std.Usize) (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    overlay.Overlay.find ov s o n ⦃ r =>
      match r with
      | some j => ∃ (hj : j.val < us.length), ukb us[j.val] = qb s o n
      | none => ∀ j (hj : j < us.length), ukb us[j] ≠ qb s o n ⦄

theorem ov_is_ancestor_spec {ov : overlay.Overlay} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} (hs : OvSem ov es_a ds addrs us)
    (j : Std.Usize) (hj : j.val < us.length) (s : alloc.vec.Vec Std.U8) (o n : Std.Usize)
    (hq : o.val + n.val ≤ s.length) (hq8 : 8 ≤ n.val) :
    overlay.Overlay.is_ancestor ov j s o n ⦃ b =>
      b = true ↔ ∃ t, ast ov.ix j.val ≤ t ∧ t < ast ov.ix (j.val + 1) ∧
        kb ov.ix (anc ov.ix t) = qb s o n ⦄
```

`prepare_overlay`, the main proof. `IndexSem ix es_b dsb addrsb` is as in `build_index_sem`. The call has
the Aeneas shape of a function with two `&mut` parameters and a `Result<(), _>` result: the result and
the two new values come back as a triple. The hypothesis `hclos` says which spec map `es_a` is: its
ancestor sets are the least closure of the direct parents, which is what `Store::new` produces.

```lean
/-- Rule 6 as the later proofs use it: an added UID that a base entity lists as an ancestor has no
    direct parents. -/
def NamedNoParents (es_b : Entities) (us : List EntityUID) (ps : List (List EntityUID)) : Prop :=
  ∀ j (hj : j < us.length), (∃ b d', es_b.find? b = some d' ∧ us[j] ∈ d'.ancestors) → ps[j]! = []

/-- Rule 7 as the later proofs use it: the closed ancestors of each added entity are a duplicate-free
    list of at most 64 UIDs. -/
def AncBounded (es_b : Entities) (us : List EntityUID) (ps : List (List EntityUID)) : Prop :=
  ∀ j (hj : j < us.length), ∃ l : List EntityUID, l.Nodup ∧ l.length ≤ 64 ∧ ∀ w, OvAnc es_b us ps j w ↔ w ∈ l

theorem prepare_overlay_spec (hplat : System.Platform.numBits = 64)
    {ix : index.SortedIndex} {es_b : Entities} {dsb : List EntityData}
    {addrsb : List (Std.U32 × Std.U32)}
    (hixok : IxOK ix) (hsem : IndexSem ix es_b dsb addrsb)
    {fe0 : build_index.KEntities} {es_a : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID} {ps : List (List EntityUID)}
    (hd : KRelDirect fe0 es_a ds addrs us ps)
    (hclos : ∀ j (hj : j < us.length) w, w ∈ ds[j].ancestors ↔ OvAnc es_b us ps j w)
    {sc0 : build_index.KEntities} {ov0 : overlay.Overlay} {sc : build_index.KEntities}
    {ov : overlay.Overlay}
    (hprep : overlay.prepare_overlay ix fe0 sc0 ov0 = ok (.Ok (), sc, ov)) :
    OvSem ov es_a ds addrs us ∧ ov.nbase.val = N ix ∧ Disjoint es_b es_a ∧
    NamedNoParents es_b us ps ∧ NoAddedParents us ps ∧ AncBounded es_b us ps
```

`prepare_overlay_spec` needs no path argument: with rule 9 the closure is the one step of `OvAnc`, and
the proof is a list-membership argument over the direct parents and the base ancestor runs. `hclos` is a
hypothesis about the spec's entity map `es_a`, not about any code: it says which map the theorem is about.

The last three conjuncts are `NamedNoParents` (rule 6), `NoAddedParents` (rule 9) and `AncBounded`
(rule 7). They are proved in Lean from the checks the function made, since a Verus fact is not available
to a Lean proof about the extraction. `NamedNoParents` and `NoAddedParents` are what `overlay_transitive`
needs to turn `es_b.Transitive` into `es.Transitive` (§7.4).
`NamedNoParents` is derived as follows. If `us[j]` is in the ancestors of a base entity, the index has an
entry with key `ukb us[j]` (`IndexSem` for the ancestor ids). By `Disjoint`, `us[j]` is not an entity of
the base, so that entry has `has_data` false, and rule 6 returned no error, which gives `ps[j]! = []`.

The statements that would close the completeness gap for `prepare_overlay` are below. They are not in
the Lean files and are not proved. `prepare_overlay_malformed_spec` says that `Malformed` is returned only
for a `fe0` that fails `FeShape`. `ViolatesRule` is the table of §4.5 on the spec side, for an `fe0` that
is well-shaped (`KDirect`), so `Malformed` is never returned and `ShortKey` is never violated (`ukb u` has
at least 8 bytes). `prepare_overlay_err_spec` says that any other error names a violated rule.

```lean
-- NOT PROVED (completeness gap): not in the Lean files
theorem prepare_overlay_malformed_spec
    {ix : index.SortedIndex} {fe0 : build_index.KEntities} {sc0 : build_index.KEntities}
    {ov0 : overlay.Overlay} {sc ov}
    (hprep : overlay.prepare_overlay ix fe0 sc0 ov0 = ok (.Err .Malformed, sc, ov)) :
    ¬ FeShape fe0

-- NOT PROVED (completeness gap): not in the Lean files
def ViolatesRule (ix : index.SortedIndex) (fe0 : build_index.KEntities) (es_b : Entities)
    (us : List EntityUID) (ps : List (List EntityUID)) : overlay.OverlayError → Prop
  | .Malformed => False
  | .TooMany => us.length > 16
  | .ShortKey _ => False
  | .DuplicateAdded i => ∃ i' < i, ∃ (h : i < us.length), us[i']! = us[i]
  | .TooManyParents i => (ps[i]!).length > 16
  | .InBase i => ∃ (h : i < us.length), ∃ d, es_b.find? us[i] = some d
  | .NamedByBase i => ∃ (h : i < us.length), ps[i]! ≠ [] ∧
      ∃ x < N ix, kb ix x = ukb us[i] ∧ hasData ix x = false
  | .ParentIsAdded i => ∃ (h : i < us.length), ∃ p ∈ ps[i]!, p ∈ us
  | .TooManyAncestors i => ¬ ∃ l : List EntityUID, l.Nodup ∧ l.length ≤ 64 ∧ ∀ w, OvAnc es_b us ps i w ↔ w ∈ l
  | .TooLarge => 2^32 - 1 ≤ N ix + us.length ∨ 2^32 - 1 ≤ N ix + (fe0.off.length - 1) ∨
      ∃ l : Nat → List EntityUID,
        (∀ j (hj : j < us.length), (l j).Nodup ∧ ∀ w ∈ l j, OvAnc es_b us ps j w) ∧
        2^32 - 1 ≤ fe0.buf.length + ((List.range us.length).map fun j => ((l j).map fun w => (ukb w).length).sum).sum

-- NOT PROVED (completeness gap): not in the Lean files
theorem prepare_overlay_err_spec
    {ix : index.SortedIndex} {es_b : Entities} {dsb : List EntityData}
    {addrsb : List (Std.U32 × Std.U32)}
    (hixok : IxOK ix) (hsem : IndexSem ix es_b dsb addrsb)
    (hukeys : ∀ x < N ix, ∃ u, kb ix x = ukb u)
    {fe0 : build_index.KEntities} {addrs : List (Std.U32 × Std.U32)} {us : List EntityUID}
    {ps : List (List EntityUID)} (hd : KDirect fe0 addrs us ps)
    {sc0 : build_index.KEntities} {ov0 : overlay.Overlay} {e sc ov}
    (hprep : overlay.prepare_overlay ix fe0 sc0 ov0 = ok (.Err e, sc, ov)) :
    ViolatesRule ix fe0 es_b us ps e
```

The clause for `TooManyParents i` follows from `KDirect.par_len`, which equates the kernel's
`pst[i+1] - pst[i]` with `(ps[i]!).length`. The clause for `TooLarge` covers the `nbase + k` check, the
`nbase + ni` check (`ni` the item count of `fe0`, which bounds the reference range of phase B), and the
counter `tot` of phase B reaching `u32::MAX`. At that moment the sets `A_j` are duplicate-free subsets of
the `OvAnc` sets, which is why `l j` is required to be a subset of the ancestors and not equal to them.
The clause for `TooManyAncestors i` needs every key in `A_i` to be the key of a UID. For a parent item that
is `KDirect.par`; for a base ancestor key it is `hukeys`, which `IndexSem` does not give and which holds
for an index that `build_index` made from a `KRel`. The other clauses are the direct comparisons of
phase A, with `IndexSem` giving the meaning of `base.entity` and `has_data`. `prepare_overlay_err_spec`
takes `KDirect` and no `es_a`, so it would hold for every duplicate UID, whatever the data (rule 3's main
case). Neither statement says that the function returns the first violation in the order of §4.3; that
order is documented and the error tests of §11 check it.

Accepted inputs are not vacuous. For an input the rules accept, `prepare_overlay_spec` yields
`NamedNoParents`, `NoAddedParents` and `AncBounded`, the only facts about `ps` that the rest needs. The spec map `es` of the
headline is then fixed by `es_b`, `us`, `ds` and `hclos`, and `es.Transitive` follows from `htr_b` by
`overlay_transitive`. Nothing remains free except `hclos` and `hcomb`, which define `es`, and
`htr_b`, `hin`, `hwf`, which `end_to_end` also takes.

`Index.find_spec` has the preconditions `o + n ≤ s.length` and `8 ≤ n`, so the lemma that the index
returns an in-range id is conditional on a `KeyAt` query:

```lean
theorem indexEI_entity_lt {ix} (h : IxOK ix) {a : Std.U32} {u : EntityUID} {s o n}
    (hk : KeyAt s o n u) {id : Std.U32} (he : Index.EI.entity ix a s o n = ok (some id)) :
    id.val < N ix
```

(From `entity_spec` and `keyAt_bounds`.) Then the lemma on the instance:

```lean
theorem overlaid_storeR {E : Type} (EI : exec.Entities E) (ents : E)
    {bf rq : alloc.vec.Vec Std.U8} {es_b es_a es : Entities} {ds addrs us} {ov : overlay.Overlay}
    (hb : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ents es_b)
    (hbid : ∀ a u s o n id, KeyAt s o n u → EI.entity ents a s o n = ok (some id) →
              id.val < ov.nbase.val)
    (hov : OvSem ov es_a ds addrs us)
    (hrecs : List.Forall₂ (Pack.EntAt 1 (toBytes rq)) addrs ds)
    (hcan : ∀ d ∈ ds, Canonical (erase (.record d.attrs)) ∧ Canonical (erase (.record d.tags)))
    (hdisj : Disjoint es_b es_a) (hcomb : Overlays es_b es_a es) :
    ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) (OvI EI) ⟨ents, ov⟩ es
```

`OvI EI` is the `exec.Entities` instance Aeneas generates for `Overlaid<E>` over `EI` (extracted because
`overlay.overlaid_entity` is a `--start-from` root, §4.2), as `RI EI` is for
`Resolved` (`ProgRun.lean`), and `⟨ents, ov⟩` is the `Overlaid` value (a reference is the value
itself in Aeneas). The proof follows `resolved_storeR`: case split on `ov_find_spec`. If found, the id is
`nbase + j`, `EntR` for it comes from `hrecs` (`Holds 1 (toBytes rq)` is `OCorr` in
`Mem.ofVecs bf rq li wk`, since `Holds s b v a := ∀ m, SegIs m s b → OCorr m v a`),
`ov_is_ancestor_spec` and `OvSem.anc`. If not found, `hb` answers; the id it returns is below `nbase`
by `hbid`, so `attrs`, `tags` and `is_ancestor` dispatch to `EI`, and `hcomb`, `hdisj` give that
`es` has the same data for that UID as `es_b`. The proof uses neither `htr` nor the order of
the two lookups (§3.2); the Lean instance `OvI` fixes the order that the Rust code has.

The remaining lemmas that `end_to_end_overlay` needs, each stated. `canonical_split` returns
`InputsCanonical req es_b` by taking the context part from `hin` and `Map.WellFormed es_b` from `hcomb.1`;
`EsCanonical es_b` and `EsCanonical es_a` are read off `EsCanonical es` through the `toList`
characterization `hcomb.2.2.2.2`:

```lean
theorem transitive_left  (hcomb : Overlays es_b es_a es) (hdisj : Disjoint es_b es_a)
    (htr : es.Transitive) : es_b.Transitive
theorem canonical_split  (hcomb : Overlays es_b es_a es) (hdisj : Disjoint es_b es_a)
    (hin : InputsCanonical req es) : InputsCanonical req es_b ∧ EsCanonical es_a
theorem reqR_extend {rq0 rq : alloc.vec.Vec Std.U8} {req vars}
    (h : Pack.ReqR rq0 req vars) (he : BExt (toBytes rq0) (toBytes rq)) : Pack.ReqR rq req vars
theorem overlay_transitive (hb : es_b.Transitive) (hlen : ds.length = us.length)
    (hclos : ∀ j (hj : j < us.length) w, w ∈ ds[j].ancestors ↔ OvAnc es_b us ps j w)
    (hfind : ∀ j (hj : j < us.length), es_a.find? us[j] = some ds[j])
    (hall : ∀ u d, es_a.find? u = some d → u ∈ us)
    (hcomb : Overlays es_b es_a es) (hdisj : Disjoint es_b es_a)
    (hnamed : NamedNoParents es_b us ps) (hnoadd : NoAddedParents us ps) : es.Transitive
```

`reqR_extend` follows from `Holds.extend` (`Pack.lean`) on each of the four fields, after turning
`OCorr (Mem.ofVecs st rq0 li wk)` into the `Holds 1` form. `overlay_transitive` is used by the headline: the headline takes `htr_b : es_b.Transitive` and
derives `es.Transitive` with it and the facts `prepare_overlay_spec` returns. The proof of
`overlay_transitive`: for an added entity `j`, an ancestor `w` of it and an ancestor `x` of `w` in `es`.
By `OvAnc`, `w` is a direct parent or a base ancestor of a direct parent `p`. If `w` is a direct parent,
`NoAddedParents` says `w` is not an added UID, so `w` has the data of `es_b` (or none, and then it has no
`x`), `x` is a base ancestor of `w`, and `x ∈ OvAnc j` by the second disjunct. If `w` is a base ancestor of
`p` (`p` a base entity), `htr_b` puts `x` among the base ancestors of `p`, which is the second disjunct
again; if `w` is an added UID `us[m]` it is named by the base, `NamedNoParents` gives `ps[m] = []`, and
`OvAnc m` is empty, so the ancestor list of `w` is empty and there is no `x`. For a base entity `b` with
ancestor `w`: if `w` is a base entity, `htr_b` applies, since `es.find? b = es_b.find? b` by `Disjoint`; if
`w` is an added `us[m]`, the same `NamedNoParents` argument shows its ancestor list is empty.

The chain from the program to the VM relation is stated for any `EI`. `LinksEnd.progRunG` takes
`hlarge : EI.large ents ⦃ _ => True ⦄` and `hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ents es` for
the one request buffer `rq`; `LinksEnd.progRun` is its corollary with `EI := Index.EI`.
`ProgRun.exec_prog_correct` and `Authz.is_authorized_correct` are generic in `EI`. `LinksEnd.lean` has 13
occurrences of `Index.EI`. Sets with templates are not covered (§5.4), so `CorrectOnBytesMany.lean`
and the `_t` theorems state `Index.EI`.

### 7.4 Headline theorem, unchecked path, full program

The hypothesis that describes the main crate's work on the added entities:

```lean
/-- `is_authorized_with_entities_into` (§5.3) up to the call of `prepare_overlay`: from the request buffer
    `rq0` that `repack` made, `fill_record` and `pack_pfields` packed the attributes and then the tags
    of each added entity with `pack_record_in` at depth 0 into segment 1, each call returning `Ok`
    (`Pack.PackStore`, whose field stack is an arbitrary one), on fields related to the entity data
    `ds` (`Pack.EntArgs`); `rq` is the final buffer; and `fe0` holds the added entities with their
    direct parents (`KRelDirect`). -/
structure MainCrateOverlay (es_a : Entities) (rq0 rq : alloc.vec.Vec Std.U8)
    (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
    (us : List EntityUID) (ps : List (List EntityUID)) : Prop where
  pack : ∃ (stk stk2 : alloc.vec.Vec Std.U32)
      (items : List (alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
        alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))),
    Pack.PackStore 1#u32 rq0 stk items rq stk2 addrs ∧ List.Forall₂ Pack.EntArgs items ds
  direct : KRelDirect fe0 es_a ds addrs us ps
```

The theorems share the run of the main crate and the kernel, so it is one structure. Its fields are the
hypotheses of `end_to_end` about the request and the store, `MainCrateOverlay`, the closure hypothesis
`hclos`, the successful call of `prepare_overlay`, and `Overlays`. The variables that only the proof needs
(`fe`, `fe0`, `ds`, `addrs`, `us`, `pps`, the scratch values) are existential, as in `MainCrateStore`.

```lean
structure OverlayRun (req : Request) (es_b es_a es : Entities)
    (bf rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base    : ∃ fe, MainCrateStore es_b bf fe ∧ build_index.build_index fe = Result.ok (.Ok ix)
  added   : ∃ (fe0 : build_index.KEntities) (ds : List EntityData) (addrs : List (Std.U32 × Std.U32))
              (us : List EntityUID) (pps : List (List EntityUID)) (sc0 sc : build_index.KEntities)
              (ov0 : overlay.Overlay),
      MainCrateOverlay es_a rq0 rq fe0 ds addrs us pps ∧
      (∀ j (hj : j < us.length) w, w ∈ (ds[j]!).ancestors ↔ OvAnc es_b us pps j w) ∧
      overlay.prepare_overlay ix fe0 sc0 ov0 = Result.ok (.Ok (), sc, ov)
  comb    : Overlays es_b es_a es
```

The headline for the full program, unchecked path:

```lean
theorem end_to_end_overlay (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov) :
    kps.kind = cepa.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (OvI Index.EI) fp kps.links lx kps.effects bf rq vars ⟨ix, ov⟩ wk stack
        refs fields res tres permits forbids erroring ⦃ r => Authz.AuthzPost ps_ req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) =
              ps_.filterMap (errored · req es) ⦄)
```

(`ps_` is the policy list, to keep `ps` for the parent lists.) `hwf` and `hin` are about the combined
entities `es`. Compared with `end_to_end`, `htr : es.Transitive` is replaced by `htr_b : es_b.Transitive`,
and `es.Transitive` is derived inside the proof. The theorem is about `isAuthorized req es ps_` for the
`es` that `hrun.comb`, `hclos` and the closure define.

Proof outline. The compiled policy set and kind part is as in `end_to_end`. `request_facts` on `hrun.request` and then
`reqR_extend` for `rq`. The base: from `hrun.base` and `hrun.added` get the base `IndexSem` by
`IndexBuild.build_index_sem` (with `htr_b`) and `IxOK ix`. `prepare_overlay_spec` gives `OvSem ov es_a ds
addrs us`, `ov.nbase = N ix`, `Disjoint`, `NamedNoParents`, `NoAddedParents` and `AncBounded`.
`overlay_transitive` then gives `es.Transitive`. `canonical_split` splits `hin`. `IndexBuild.storeR_of_build` gives `hb : ∀ rq li wk, StoreR (Mem.ofVecs bf
rq li wk) Index.EI ix es_b`. `Pack.pack_store_spec` with `seg = 1` gives `Forall₂ (EntAt 1 (toBytes rq))
addrs ds`; `indexEI_entity_lt` gives `hbid`. `overlaid_storeR` gives `StoreR … (OvI Index.EI) ⟨ix, ov⟩ es` for
the buffer `rq`. Then `LinksEnd.progRun` (generalized, §7.3) and `Authz.is_authorized_correct`, as in
`end_to_end`.

The decision-only program:

```lean
theorem end_to_end_overlay_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov) :
    kps.kind = cepa.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (OvI Index.EI) fp kps.links lx bf rq vars ⟨ix, ov⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps_).decision = .allow)) ⦄)
```

The kernel is called with `rq` (the request with the tail) and the effects. In the call, the instance is
`OvI Index.EI`, where `Index.EI` is what `Hinted` and the plain store give (`Index.entity_hint_eq`); the
store segment is `bf`; the request segment is `rq`; the tail is cut after the run, which the result does
not depend on.

Protobuf bases. `Store::from_protobuf` and `UncheckedStore::from_protobuf` are public, so a base built by
`load_entities` can be given to the overlay methods. The existing theorems for it are `end_to_end_proto`
and its siblings (`ProtoLoad.lean`), which replace `MainCrateStore` by `proto.load_entities b = ok (.Ok (bf, fe))`.
The parsers of the extension strings are those of `cedar-common-kernel`, proved equal to Cedar's (`ext_agree`), so
the theorems below take no hypothesis for them. The overlay has the same four variants
(`OverlayAgree.lean`):

```lean
structure OverlayRunProto (req : Request) (es_b es_a es : Entities) (b : Slice Std.U8)
    (bf rq0 rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
    (ix : index.SortedIndex) (ov : overlay.Overlay) : Prop where
  request : MainCrateRequest req rq0 vars
  base    : ∃ fe, proto.load_entities b = Result.ok (.Ok (bf, fe)) ∧
              build_index.build_index fe = Result.ok (.Ok ix) ∧ Cedarx.Proto.entities (sBytes b) = .ok es_b
  added   : ...  -- the `added` field of `OverlayRun`
  comb    : Overlays es_b es_a es
```

`end_to_end_overlay_proto` has the hypotheses of `end_to_end_overlay` with `hrun : OverlayRunProto req es_b
es_a es b bf rq0 rq vars ix ov` for `OverlayRun`, and the same conclusion.

`end_to_end_overlay_proto_decision`, `_checked_proto` and `_checked_decision_proto` (named as the existing
`end_to_end_proto_checked`) are the same with the matching main theorem. Each is proved by
`load_entities_correct b hload hix`, which gives `es'` with `Proto.entities = ok es'` and `MainCrateStore es' bf fe`;
`hes` rewrites `es'` to `es_b`, so `OverlayRunProto → OverlayRun` and the main theorem applies, exactly as
`end_to_end_proto` calls `end_to_end`. The hypotheses are those of the main theorem, with `OverlayRunProto`
for `OverlayRun`. The rebuild corollaries of §7.6 are
stated for `MainCrateStore` bases only, and the protobuf case is the same corollary through `OverlayRunProto`.

### 7.5 Headline theorems, checked path

`check_request` runs on `rq0`, the request without the tail. `check_store` runs on the base once, when the
base `Store` is loaded; it returns the buffer `bf'` and the index `ix`, which holds the entities of the base
that are not actions of the schema. `check_overlay` runs on `bf'` and `rq`, with empty `li`, `wk`, because
the added records are in `rq`. We define `OverlayRunChecked req es_b es_a es ks bf bf' rq0 rq vars ix empty
ov` as `OverlayRun` on the checked base: the base `es_b` is packed into `bf` and indexed into `ix0`,
`check_store ks bf ix0` returns `empty`, `bf'` and `ix`, and `prepare_overlay` runs on `ix`. In place of
`hmem` and `hwf`, the theorems take the two checks of the request and the overlay (`hcr`, `hco`), the
check of the base inside `hrun`, the compiled schema `cs` of `sch` (`hcs`), and the tables `ks` decoded
from the bytes of `compileSchemaEncoded sid sch` (`hsc`, `hsdec`). `hnb` and `hlen` bound the first id
that `WithActions` gives to an action of the table. They still take `hin`, `htr_b`, and `hanc_wf`: every
ancestor set of the combined entities `es` is well formed (`d.ancestors.WellFormed`), which is not the
closure A3. The run is on `WithActions` over the overlaid store, and the conclusion is on
`addActions cs es`.

```lean
theorem end_to_end_overlay_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunChecked req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI (OvI Index.EI)) fp kps.links lx kps.effects bf' rq vars
        ⟨⟨ix, ov⟩, ks, nbase, empty⟩ wk stack
        refs fields res tres permits forbids erroring ⦃ r => Authz.AuthzPost ps_ req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) =
              ps_.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) =
              ps_.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)

theorem end_to_end_overlay_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : CompiledSchema} (hcs : compileSchema sch = .ok cs)
    {req : Request} {es_b es_a es : Entities}
    (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc_wf : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr_b : es_b.Transitive)
    {bf bf' rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {empty : Std.U32} {ov : overlay.Overlay}
    (hrun : OverlayRunChecked req es_b es_a es ks bf bf' rq0 rq vars ix empty ov)
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq0 e2 e3 vars = Result.ok true)
    (hco : overlay.check_overlay ks bf' rq ov = Result.ok true)
    {nbase : Std.U32} (hnb : ov.nbase.val + ov.k.val ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI (OvI Index.EI)) fp kps.links lx bf' rq vars
        ⟨⟨ix, ov⟩, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps_).decision = .allow)) ⦄)
```

Proof of the checked pair: `check_request_sound` on `rq0` gives `checkRequest`. `overlay_checked_facts`
then gives entities `es'`, the added entities and `dropActions cs es_b`, such that `Overlaid` over `ix` is
a store of `es'`, `checkEntities cs (insertActions cs es') = true`, and `insertActions cs es'` is
`addActions cs es`. Its proof takes the closed check of each base entity that no added entity shadows
from `check_store` (`check_store_run`, `check_entity_closed_sound_of_canonical`), the entities of `ix`
from `drop_actions_sem`, and `checkEntity` of each added entity from `check_overlay_sound` (§6) on `hco`.
On a run that `check_overlay` accepts, the closure of the ancestors of an added entity over `ix` equals
its closure over `es_b`, so `overlaid_storeR` applies to `es'`, and `checkEntities_insertActions` gives
the check of `insertActions cs es'`. `withActions_storeR` relates `WithActions` over the overlaid store
to `insertActions cs es'`, and `Cedarc.Schema.Thm.checked_instance` gives `env` and `hwf`. Then
`WithActions.end_to_end_on` gives the conclusion on `insertActions cs es'`, which is `addActions cs es`.

### 7.6 Agreement with a rebuilt store

The overlay run and a run on a store built from all the entities give the same answer, for the inputs where
the lists handed to `build_index` are closed (see the header: `MainCrateStore` requires it). The rebuilt run is `end_to_end` for the same `es`, `req`, `ps_`,
compiled policy set and program, with its own request buffer, store buffer and index. The two runs share `ps_`,
`req`, `es`, `kps`, `fp` and `links`. The rebuilt run's own variables are bundled as

```lean
structure RebuildRun (req : Request) (es : Entities) (bf' rq' : alloc.vec.Vec Std.U8)
    (vars' : exec.Vars) (ix' : index.SortedIndex) : Prop where
  request : MainCrateRequest req rq' vars'
  store   : ∃ fe', MainCrateStore es bf' fe' ∧ build_index.build_index fe' = Result.ok (.Ok ix')
```

```lean
theorem overlay_agrees_with_rebuild (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    {bf' rq' : alloc.vec.Vec Std.U8} {vars' : exec.Vars} {ix' : index.SortedIndex}
    (hreb : RebuildRun req es bf' rq' vars' ix') :
    ∀ lx wk stack refs fields res tres permits forbids erroring
      lx' wk' stack' refs' fields' res' tres' permits' forbids' erroring' r1 r2,
      authz.is_authorized (OvI Index.EI) fp kps.links lx kps.effects bf rq vars ⟨ix, ov⟩ wk stack
        refs fields res tres permits forbids erroring = Result.ok r1 →
      authz.is_authorized Index.EI fp kps.links lx' kps.effects bf' rq' vars' ix' wk' stack'
        refs' fields' res' tres' permits' forbids' erroring' = Result.ok r2 →
      ∀ a1 a2, r1.1 = .Ok a1 → r2.1 = .Ok a2 →
        a1 = a2 ∧
        r1.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) = r2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) ∧
        r1.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) = r2.2.2.2.2.2.2.2.2.1.val.map (fun k => ps_[k.val]!.id) ∧
        r1.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id) = r2.2.2.2.2.2.2.2.2.2.val.map (fun x => ps_[x.1.val]!.id)

theorem overlay_agrees_with_rebuild_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps_ : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps_ schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es_b es_a es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) (htr_b : es_b.Transitive)
    {bf rq0 rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    {ix : index.SortedIndex} {ov : overlay.Overlay}
    (hrun : OverlayRun req es_b es_a es bf rq0 rq vars ix ov)
    {bf' rq' : alloc.vec.Vec Std.U8} {vars' : exec.Vars} {ix' : index.SortedIndex}
    (hreb : RebuildRun req es bf' rq' vars' ix') :
    ∀ lx wk stack refs fields res tres lx' wk' stack' refs' fields' res' tres' r1 r2,
      authz.decide (OvI Index.EI) fp kps.links lx bf rq vars ⟨ix, ov⟩ wk stack refs fields res tres
        = Result.ok r1 →
      authz.decide Index.EI fp kps.links lx' bf' rq' vars' ix' wk' stack' refs' fields' res' tres'
        = Result.ok r2 →
      ∀ a1 a2, r1.1 = .Ok a1 → r2.1 = .Ok a2 → a1 = a2
```

Both theorems are corollaries of the headline theorem and the existing one (`end_to_end` or
`end_to_end_decision`): both result lists equal the right-hand sides of those theorems, which depend on
`req es ps_` only. Out of memory is the one failure either run may have (`AuthzPost`), so equality is for
runs that return an answer. The checked forms need no separate statement: `end_to_end_overlay_checked*`
and `end_to_end_checked*` have conclusions about the same `isAuthorized req es ps_`, so the checked
agreement is the same corollary with their extra hypotheses (§7.5).

`hreb` needs the lists handed to `build_index` to be the ancestor sets of `es` (closed). The overlay
theorem needs only direct parents. So for added entities with non-closed direct parents the rebuilt-store
theorem does not apply to `Store::new(base ++ added)` as a user would call it; the overlay theorem still
gives `isAuthorized req es ps_` for the closure `es`.

The differential test of §11 checks the statement of this section on sampled inputs, including inputs
outside the hypotheses of the rebuild theorem (non-closed parent lists). Inputs that the rules reject are
outside every theorem; §4.5 defines how they differ.

## 8. Trust base change

Inherited from `end_to_end`: the decoder of the compiled policy set, the protobuf entity decoder, the program machine,
`Hinted` equals `Index.EI` (the overlay path uses `Hinted` or the plain store as the base layer;
`Memoized` is not used), `build_index` and its proofs, `MainCrateRequest` and `MainCrateStore` for the
request and the base, `htr_b` (A3 for the base only; that of the combined map is proved by
`overlay_transitive`), `InputsCanonical`, `System.Platform.numBits = 64`, and, on the checked path, the
run on `WithActions` that `end_to_end_checked` also has (the checked base is `UncheckedStore::new` plus the
schema actions it names as parents, the run is on `WithActions` over the overlay, and the response is Cedar's
on `insertActions cs es`, proved by `withActions_storeR`).

Restriction that the overlay inherits and does not add: for the base, `MainCrateStore.par_anc` says the lists
handed to `build_index` are the closed ancestor sets of `es_b` (not the direct parents), and `htr_b` says
`es_b` is transitive. So the guarantee about a combined store is about a base whose lists were closed on entry.
The closure of the added entities is not narrowed by it.

New, exactly one hypothesis structure, `MainCrateOverlay es_a rq0 rq fe0 ds addrs us ps`
(§7.4), with two parts:

1. `pack`. The main crate packed the attributes and then the tags of each added entity, in the order of
   the argument slice, into the request buffer after the request's context, each with `pack_record_in`
   at depth 0 and segment 1, on fields related to the entity data (`Pack.EntArgs`), each call returning
   `Ok`. It has the form of `MainCrateStore.pack` with `seg = 1` and a non-empty start buffer. The
   field stack is an arbitrary one (`pack_store_spec` leaves it unchanged and does not constrain it).
2. `direct`. The `KEntities` `fe0` that the main crate wrote holds the added entities: the key bytes of
   each added entity and of its direct parents in one buffer, the parent ranges (one range entry per
   element of `Entity::parents`, so the range length is the list length, `par_len`), and the two record
   addresses of each added entity are those of `pack` (`KRelDirect`, which contains `KDirect`). The shape of `fe0` (offsets in
   range, lengths agree) is not trusted: phase 0 of `prepare_overlay` checks it and returns `Malformed`. This is `MainCrateStore`'s
   `KRel` with direct parents in the ranges. It is not the closed ancestor sets: the closure is not
   trusted, because `prepare_overlay_spec` proves it.

The main-crate code these hypotheses cover: writing keys and parents into `fe0` (the same loop as in `Store::new`),
and one `pack_pfields` call per record (`pack_added` in `cedarx/src/overlay.rs`), whose loop over the
entities and parents is the one of `Store::new`. The checks of rules 1 to 9, the closure and the index
layout are in the kernel and proved; the closure is kernel code, not main-crate code (`prepare_overlay_spec`).

Not a hypothesis, and what proves it: disjointness of base and added keys (rule 5, `Disjoint` from
`prepare_overlay_spec`); that ids do not collide (`nbase`, rule 8); the closure of the ancestor sets
(`prepare_overlay_spec`); the schema validity of the added entities on the checked path
(`check_overlay_sound`, `checkEntities_union`). Not proved, and not needed for the guarantee: the completeness gap (header, §7). `hclos` and `hcomb` describe which spec store `es` the
theorem is about (`es` is the base plus the added entities with their closed ancestors, as
`Store::new` builds it). They are not facts about code.

The well-formedness of the base is not a hypothesis either: the kernel copies base key bytes with a total
read (`rd_u8`), so V4 holds with no requirement on `base` (§7.2). The Lean side gets `IxOK` of the base from `build_index_sem`. Conformance of the added entities on the
unchecked path is a precondition of the caller (§5.5); the theorems of §7.4 assume `hwf`.

Spec-input hypotheses, not facts about code, and not new trust in the main crate: `Map.WellFormed` of
`es_b`, `es_a` and `es` (inside `Overlays`, §7.1), with `InputsCanonical req es`, which
`end_to_end` already takes for the store. They say the three spec maps have no shadowed key. The
theorems quantify over `es_b`, `es_a`, `es`, so they restrict which spec stores the theorem is about
and add nothing to what the Rust code must do.

Choices of arguments in the statements, listed in the docstrings as `end_to_end` does: the instance is
`OvI Index.EI`; the layer below `Overlaid` is `Hinted` or the plain store, equal to `Index.EI` as before; the
store segment is `bf` and the request segment `rq` (with the tail); `check_overlay` is called on `rq` and
empty `li`, `wk`; `check_request` runs on `rq0`, before the tail; the guard cuts the tail after the run
and the result does not depend on it.

The new hypothesis in one sentence: *the main crate packed the added entities' records after the request
into segment 1 and wrote their keys and direct parents' keys and the record addresses into the
`KEntities` it passed to `prepare_overlay`.*

## 9. Edge cases

- `added = []`: existing path. `k = 1` with no parents: overlay has one entry, no ancestor entries.
- Added UID equal to the request's principal or resource: expected. `Resolved` caches the overlay id.
- Added UID equal to the request's action: the action is in the base on the checked path, so `InBase`.
  On the unchecked path, with a base lacking the action, it is allowed.
- Added entity with the same UID as a *request context value* UID: irrelevant, the context holds
  values, not entities.
- Attribute value of an added entity that is a UID of a base entity, or of another added entity:
  allowed. It is a value; `getAttr` on it goes through `entity`, which finds either.
- Tags: same record layout, so `hasTag`/`getTag` read `tags(id)` from the overlay address. Rule 6
  (no direct parents) does not look at tags or attributes.
- Duplicate parents in one entity's list: kept in the parent range, so rule 4 counts them, and they
  appear once in the closed set (`add_unique`). The same parent in two added entities: each entity has its
  own set.
- Parents that are added entities not yet seen (forward reference): `prepare_overlay` runs after all
  keys are written, so order is not significant.
- Request segment limit: a tail that pushes the buffer past `SEG_MAX` is `LayoutError::TooLarge`.
- Base larger than `LARGE`: covered in §3.2.
- Two threads: each has its own `Vm` and `LoadedRequest`, so the overlay buffers are not shared.
- Panic safety: no overlay function indexes without a bound (reads are `rd_at`-style total reads, as
  in `SortedIndex`), and Verus checks V4 for no panic on every `fe`. An unwind between steps 3 and 7 of §5.3
  goes through the drop guard, which cuts the tail, so the request buffer is the one `repack` made. No
  user code runs in that interval (`Entity` has public fields and no accessors).


## 10. Where the code and the proofs are

Kernel, `cedarx/kernel/src/overlay.rs`: the types and functions of §4, `prepare_overlay` and
`check_overlay`, with the Verus contracts V1 to V5 of §7.2 and 11 unit tests. `check_entity`
(`schema.rs`) and `items_ok` (`build_index.rs`) are `pub(crate)`, for use by `overlay.rs`. `cedarx/verif/scripts/extract.sh` has
the roots `overlay::overlaid_entity` (which makes Charon translate the `Entities` impl of `Overlaid<E>`,
as `index_entity` does for `SortedIndex`), `overlay::prepare_overlay` and `overlay::check_overlay`.

Main crate: `cedarx/src/overlay.rs` (`EntitiesError`, `OvState`, `pack_added`, the drop guard and its
unit test) and the `*_with_entities` methods in `cedarx/src/authz.rs` (§5).

Lean, `cedarx/verif/CedarxProofs/`:

| File | Theorems |
|---|---|
| `Overlay.lean` | `OvSem`, `ov_find_spec`, `ov_is_ancestor_spec`, `indexEI_entity_lt`, and the definitions of §7.1 |
| `OverlayPrep.lean` | `fe_shape_ok_spec`, `validate_spec` (phase 0 and phase A) |
| `OverlayClose.lean` | `close_direct_loop_spec` (phase B) |
| `OverlayBuild.lean` | `build_spec`, `Built.facts` (phase C) |
| `OverlaySpec.lean` | `prepare_overlay_facts`, `prepare_overlay_spec` |
| `OverlayEnd.lean` | `transitive_left`, `canonical_split`, `overlay_transitive`, `reqR_extend`, `overlaid_storeR` |
| `CorrectOnBytesOverlay.lean` | `end_to_end_overlay`, `end_to_end_overlay_decision` |
| `OverlayChecked.lean` | `check_overlay_sound`, `checkEntities_union`, `OverlayRunChecked`, `overlay_checked_facts`, `end_to_end_overlay_checked`, `end_to_end_overlay_checked_decision` |
| `OverlayAgree.lean` | `overlay_agrees_with_rebuild`, `_decision`, and `end_to_end_overlay_proto`, `_proto_decision`, `_checked_proto`, `_checked_decision_proto` |

In existing files: `LinksEnd.progRunG` (`progRun` over any `Entities` instance; `progRun` is its
corollary), `Index.IxOK0`, `SchemaCheck.check_entity_sound_at` (`check_entity_sound` is its
corollary). The nine `Overlay*.lean` files have 3973 lines; phases 0 to C (`OverlayPrep`, `OverlayClose`,
`OverlayBuild`, `OverlaySpec`) are 2580 of them. `Axioms.lean` guards each headline theorem.

Not covered: sets with templates (the `_t` theorems and the generalization of the links program in
`LinksEnd`), `MultiSession` and `evaluate` (`CorrectOnBytesMany.lean`), and `Memoized` on the
overlay path (§5.4).

## 11. Tests and measurements

Kernel unit tests (`cedarx/kernel/src/overlay.rs`, 11 tests):

- `find_and_is_ancestor_against_a_model`, `overlaid_answers`: the lookups against a model, on keys that
  share a fingerprint and a length, and out-of-range ids.
- `rejection_rules_and_their_errors`, `rule_order`: each rule with its exact error, and the order of
  §4.3 (entity position first, then rule).
- `short_key_guard`, `malformed_fe`, `too_large`: rule 2 through `validate`, each clause of `FeShape` on
  a hand-built `KEntities`, and the counters of rule 8.
- `added_parents_are_rejected`: cycles, self-parents, and forward and backward references among added
  entities (rule 9).
- `closure_against_build_index`: on random bases and added sets, the ancestor sets `prepare_overlay`
  produces are those of `build_index` on `base ++ added`.
- `arbitrary_inputs`, `reuse`: no panic on arbitrary `KEntities`, and reused buffers give the results
  of fresh ones.

Main crate (`cedarx-integration/tests/overlay.rs`, 13 tests, 14 with `turbo-memo`; and the drop-guard test in
`cedarx/src/overlay.rs`):

- Differential (`matches_rebuilt_store`, `_optimized`, `_small_base`, `_large_base`): random added sets
  on bases of about 100 entities (through `Hinted`), below 48 entries (the plain store) and above `LARGE`
  (`Resolved`), and with the fused programs of `from_bytes_with`. The same requests run on the
  base plus the overlay and on the store built from all the entities, on the full and the decision
  program, checked and unchecked; the responses and decisions are equal. On the unchecked path with
  non-conforming added entities, the test asserts only that nothing panics (§5.5).
- `added_entities_are_read_by_the_policies`: the principal, the resource and an attribute value are added
  entities, and the policies use `in`, `has` and `getTag` on them.
- `rejections_follow_the_rules`, `each_rule_through_the_methods`: the error for every input that a rule
  rejects (including an entity with 17 parent entries that contain duplicates, which `Store::new`
  accepts), no error for the others, and each rule through every public method.
- `pack_error`, `added_action`, `templates_are_refused`, `sessions`: a value too deep to pack, an added
  schema action (`InStore` on the checked path), a set with templates, and the sessions against the
  policy-set methods; after each error the session works and the request buffer is the one `repack`
  made.
- `schema_check_agrees_with_check_store`: `check_overlay` and the whole-store check of the combined
  store agree on valid and invalid added entities. This tests completeness on samples.
- `no_allocation_per_request`: zero allocations per request after warm-up for k = 1 and 2, counted from
  the call; the caller's `Entity` values are built outside the count.
- `memoized_set` (feature `turbo-memo`): the overlay path (no `Memoized`) and the no-overlay path
  (`Memoized`) give equal responses.

The worst case of the limits is timed (§11.1, section D of `examples/overlay_cost.rs`), not asserted.

### 11.1 Results

`cedarx-integration/examples/overlay_cost.rs` (`cargo run --release --features overlay --example overlay_cost` in `cedarx-integration/`),
pinned to core 31, 9 rounds of 100 ms, minimum over the rounds of the mean time per call. Repeated runs of
the same build agree within 1% on the existing-method and overlay rows and within 6% on the rebuild rows.
The base has 100 entities (14 groups, 60 users with attributes, parents and some tags, 26 documents),
the set has 9 policies, the schema has an entity type with a tag type. The added entities are one user
(attribute `level`, entity attribute `boss`, tag `badge`, parents `g3` and `admins`) for k = 1, and that
user and a document it owns (parent `g2`) for k = 2. Allocations are counted on the calling thread over 64
calls after warm-up. The caller's `Entity` values for `added` are built once outside the timed loop. The
rebuild rows clone the 100 base entities and the added ones in the loop, as a caller who holds a
`Vec<Entity>` has to; the cloning is part of their time.

Time per request in ns, 0 allocations for every overlay row, the existing methods and `with_entities(&[])`.

| call | unchecked, full | unchecked, decision | checked, full | checked, decision |
|---|---|---|---|---|
| existing method, no added entity | 343 | 253 | 385 | 288 |
| `*_with_entities(&[])` | 347 | 255 | 388 | 291 |
| k = 1, request on base entities | 1032 | 882 | 1246 | 1079 |
| k = 1, principal is the added user | 1105 | 867 | 1351 | 1076 |
| k = 2, request on base entities | 1469 | 1317 | 1795 | 1643 |
| k = 2, principal and resource are added | 1519 | 1157 | 1867 | 1486 |
| `Store::new(base ++ added)` per request, k = 1 | 57 963 | 57 020 | 102 369 | 101 062 |
| `Store::new(base ++ added)` per request, k = 2 | 58 933 | 57 795 | 103 500 | 102 608 |

The rebuild rows are for requests on base entities; with the added entities in the request they are
within 4% of these. A rebuild makes 1256 allocations (k = 1) and 1268 (k = 2) unchecked, 1523 and 1537
checked.

Split of one overlay call, full program, request on the added entities, unchecked (ns). Packing is
`pack_added` without `prepare_overlay`, measured as the difference of two timed loops. `check_overlay` is the
difference between the loops that run the checked and the unchecked open. The VM run is the whole call
minus the open. `prepare_overlay` is timed on its own by running it again on the `KEntities` the
packing left; its three phases (§4.3) are not timed separately, since they are not separate functions.

| k | packing | `prepare_overlay` | `check_overlay` (checked path only) | VM run | whole call |
|---|---|---|---|---|---|
| 1 | 130 | 410 | 114 | 574 | 1114 |
| 2 | 221 | 746 | 219 | 547 | 1513 |

Largest accepted sets, on the base plus 64 groups (164 entities), full program, unchecked (ns):

| 16 added users | packing | `prepare_overlay` | VM run | whole call | `UncheckedStore::new(base ++ added)` per request |
|---|---|---|---|---|---|
| one parent each | 956 | 3391 | 594 | 4940 | 83 428 |
| 16 parents each, 64 ancestors each | 1512 | 114 615 | 1501 | 117 628 | 120 278 |

Lookup order. A set of eight policies that each read the principal, full program, unchecked, k = 1.
VM run only (whole call minus open, ns): existing method on the base 314; overlay with a base principal
(the overlay lookup misses, the base lookup hits) 431; overlay with the added principal (the overlay
lookup hits) 426; the existing method on the rebuilt store with the added principal 359.

What the numbers say.

- For k = 1 and k = 2 the overlay call takes 0.87 to 1.87 µs
  against 57 to 104 µs for a rebuild, 39 to 94 times less depending on the row, and allocates nothing
  (the rebuild allocates 1256 to 1537 times). Packing is
  not the largest part of the extra time: `prepare_overlay` is (410 of 1114 ns at k = 1, 746 of 1513
  at k = 2), and the VM run on the overlay is longer than the whole existing call (574 against 343 ns at k = 1).
  Packing is 12% and 15%.
- The overlay's extra time over the existing path is 689 ns at k = 1 and 1126 ns at k = 2 (unchecked, full
  program, request on base entities). It grows with k by about 440 ns per added entity, of which `prepare_overlay`
  takes 336 and packing 91.
- `check_overlay` adds 114 ns at k = 1 and 219 ns at k = 2 (table above).
- `with_entities(&[])` costs 2 to 5 ns more than the existing method (one branch and a call).
- At the limits the overlay is not cheaper than a rebuild. With 16 added entities that each have 16 parents
  and 64 ancestors, `prepare_overlay` takes 114.6 µs (7.2 µs per entity), and the whole call 117.6 µs
  against 120.3 µs for `UncheckedStore::new` on the 180 entities. With one parent each, 4.9 µs against
  83.4 µs. The cost of the closure is proportional to the ancestors copied (16 × 64 = 1024 here), which is
  what the use case (one or two added entities with a few parents) does not reach.
- The VM run is 231 ns (k = 1) longer on the overlay than the whole existing call for the same program and
  request. The causes are the `Overlaid` layer over `Hinted`, the lookups that miss the overlay first, and the
  larger request segment. The eight-read set shows 117 ns of the difference against the existing path and 72 ns against
  the rebuilt store (which has one entity more than the base, hence 45 ns from the store size alone). An added principal, found in the
  overlay first, takes 5 ns less than a base principal, found in the base after a miss in the overlay. So the order of the
  lookups costs at most a few ns over eight reads.

The new `Vm` field does not change the existing path: `cedarx/scripts/ab.py` against the build without the overlay
gives ratios within noise, and `examples/memory.rs` gives the same per-request allocation fields. The tables of
`DESIGN.md` §6 and §6.3 therefore do not include the overlay.

## 12. Limits and what is not covered

- The limits are `OVERLAY_MAX = 16`, `OVERLAY_MAX_PARENTS = 16`, `OVERLAY_MAX_ANCS = 64` (§4.1). The worst case
  the limits allow (16 entities, 64 ancestors each) costs as much as a rebuild (§11.1).
- Rule 6 accepts an added UID that the base names only as a parent when the added entity has no parents.
  Rejecting it always would remove a case from `prepare_overlay_spec`, and would exclude adding a group
  that the base already refers to.
- Rule 9 means that an added entity cannot have added parents (an added user below an added group, in one
  request). The remedy is a new base store.
- The completeness gap (header, §7): that every error of `prepare_overlay` names a violated rule, and that
  `check_overlay` accepts every added entity that `checkEntity` accepts, are not proved. They concern
  spurious rejection only.
- Sets with templates, `MultiSession`, `evaluate` and `Memoized` on the overlay path (§5.4).

