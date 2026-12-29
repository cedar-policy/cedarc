/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! Policy sets and authorization.

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use std::fmt;
use std::marker::PhantomData;
use std::sync::Arc;

#[cfg(feature = "overlay")]
use cedarx_kernel::overlay::{OVERLAY_MAX, Overlaid};

#[cfg(feature = "overlay")]
use crate::arena::ArenaBuf;
use crate::arena::LayoutError;
use crate::arena::le_u32;
#[cfg(feature = "overlay")]
use crate::overlay::{EntitiesError, OvState, TailGuard, pack_added};
use crate::program::{CedarError, Program};
use crate::request::LoadedRequest;
use crate::schema::{CompiledSchema, SchemaError};
#[cfg(feature = "turbo-memo")]
use crate::store::Memoized;
use crate::store::{Acts, Hinted, UncheckedStore, index_uid, with_actions};
use crate::value::{Entity, EntityTypeName, EntityUid, Request};
use crate::vm::{PolicyResult, Vm, VmFailure, vars};
use crate::wire::{LoadError, cepa_error};

/// The effect of a policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// A `permit` policy.
    Permit,
    /// A `forbid` policy.
    Forbid,
}

impl fmt::Display for Effect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Effect::Permit => "permit",
            Effect::Forbid => "forbid",
        })
    }
}

/// A `PolicyInfo` holds the policy information of a policy in a program.
#[derive(Clone, Debug)]
pub struct PolicyInfo {
    /// The policy id that was passed as input to the `cedarc` compiler.
    pub id: String,
    /// Whether the policy is a `permit` or a `forbid`.
    pub effect: Effect,
}

/// A `TemplateInfo` holds the information about a template in a program.
#[derive(Clone, Debug)]
pub struct TemplateInfo {
    /// The id of the template.
    pub id: String,
    /// The effect of the template.
    pub effect: Effect,
}

/// A `LinkInfo` holds information about a link in a policyset.
#[derive(Clone, Debug)]
pub struct LinkInfo {
    /// The index of the link in the policies of the set ([`PolicySet::policies`]).
    pub policy: u32,
    /// The index of the template this links against (in [`PolicySet::templates`]).
    pub template: u32,
    /// The principal entity uid bound by this link.
    pub principal: Option<EntityUid>,
    /// The resource entity uid bound by this link.
    pub resource: Option<EntityUid>,
}

/// The kinds of program in a compiled policy set. A full program computes the status of each
/// policy, from which the full response is built. A decision program computes only the decision.
///
/// In the Lean spec, the kinds are `Kind` in `spec/CedarxSpec/Exec/Authorizer.lean`.
pub mod kind {
    /// A full program. It computes the status of each policy: not satisfied, satisfied, or the
    /// Cedar error its evaluation raised.
    #[derive(Clone, Copy, Debug)]
    pub enum FullProgram {}

    /// A decision program. It computes only the decision.
    #[derive(Clone, Copy, Debug)]
    pub enum DecisionProgram {}

    /// The kind of program of a compiled policy set: [`FullProgram`] or [`DecisionProgram`]. The
    /// trait is sealed.
    pub trait Kind: sealed::Sealed + Clone + Copy + std::fmt::Debug {
        /// The byte that identifies the kind in a compiled policy set
        /// ([`cedarx_kernel::KIND_FULL`], [`cedarx_kernel::KIND_DECISION`]).
        const CODE: u8;
        /// The kind's name, for errors.
        const NAME: &'static str;
    }

    impl Kind for FullProgram {
        const CODE: u8 = cedarx_kernel::KIND_FULL;
        const NAME: &'static str = "full";
    }

    impl Kind for DecisionProgram {
        const CODE: u8 = cedarx_kernel::KIND_DECISION;
        const NAME: &'static str = "decision";
    }

    mod sealed {
        pub trait Sealed {}
        impl Sealed for super::FullProgram {}
        impl Sealed for super::DecisionProgram {}
    }
}

use kind::Kind;

/// The metadata of a compiled policy set: the version of the format, the hash of the input, the
/// payload, the schema id and the sections that this version of `cedarx` does not read.
///
/// In the Lean spec, it is `Wire.Metadata` in `spec/CedarxSpec/Exec/Wire.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Metadata {
    /// The version of the format of the compiled policy set, from
    /// [`cedarx_kernel::cepa::CEPA_MIN_VERSION`] to
    /// [`cedarx_kernel::cepa::CEPA_VERSION`].
    pub version: u32,
    /// The SHA-256 hash of the input file `cedarc` compiled.
    pub input_hash: [u8; cedarx_kernel::cepa::HASH_LEN],
    /// The string given to `cedarc --payload`; empty without it.
    pub payload: String,
    /// The id of the schema the policies were compiled for: the id in the
    /// header of the compiled schema `cedarc --schema` writes for the same schema
    /// ([`crate::CompiledSchema::schema_id`]). `None` if the id of the compiled policy set is
    /// zeros, which `cedarc` writes only for a schema that `cedarc --schema` does
    /// not compile.
    pub schema_id: Option<[u8; cedarx_kernel::schema::SCHEMA_ID_LEN]>,
    /// The sections of the metadata that this version of `cedarx` does not read, each with its id,
    /// in increasing order of the ids. They hold data written by a later version of `cedarc`. The
    /// links section ([`cedarx_kernel::cepa::SECTION_LINKS`]), the one section `cedarc` writes
    /// (for a set with templates), is decoded into [`PolicySet::templates`] and
    /// [`PolicySet::links`] and is not listed here.
    pub sections: Vec<(u32, Vec<u8>)>,
}

/// A compiled policy set: the compiled policy set written by `cedarc`, decoded and
/// verified. It has one program (`compilePolicySet` in
/// `spec/CedarcSpec/Exec/Authorizer.lean`), of the kind `K`: the full program
/// ([`kind::FullProgram`], the default) leaves the status of policy `i` in result
/// slot `i`, the decision program ([`kind::DecisionProgram`]) the decision in its one
/// slot. Immutable; share it between threads.
///
/// A set compiled with templates (`compileSetT`) also has one block per
/// template and one row per link ([`cedarx_kernel::KLinks`]). Its policies are
/// the static policies, then the links; the program is that of the static
/// policies, and the status of a link is that of its template's block if the
/// link's slot tests hold on the request (`principal == u`, `principal in u`,
/// the same for the resource), and 0 otherwise (`cedarx_kernel::links`).
#[derive(Clone, Debug)]
pub struct UncheckedPolicySet<K: Kind = kind::FullProgram> {
    metadata: Metadata,
    policies: Box<[PolicyInfo]>,
    /// The templates and the links, `None` without templates.
    tpl: Option<Box<Templates>>,
    /// The effect of each policy, as the kernel reads it
    /// ([`cedarx_kernel::PERMIT`], [`cedarx_kernel::FORBID`]).
    effects: Vec<u8>,
    /// The program.
    prog: Program,
    /// Whether the program reads the entity of the principal or of the resource,
    /// the case in which the lookups go through [`Hinted`] on a store of
    /// [`HINTED_MIN`] entities or more.
    reads_entities: bool,
    /// The hits the memos of a run are expected to have (`memo_gate::expected_hits`), 0 with
    /// templates. Computed on first use: only a run on a small store asks.
    #[cfg(feature = "turbo-memo")]
    memo_hits: std::sync::OnceLock<f32>,
    /// The choice of the memos on stores of [`HINTED_MIN`] entities or more, from the first runs.
    #[cfg(feature = "turbo-memo")]
    memo_probe: crate::memo_gate::MemoProbe,
    kind: PhantomData<K>,
}

/// The templates and the links of a `UncheckedPolicySet` compiled with templates.
#[derive(Clone, Debug)]
struct Templates {
    templates: Box<[TemplateInfo]>,
    links_info: Box<[LinkInfo]>,
    /// The templates, the links and the forbids program (decision kind), with
    /// the programs fused under `optimize`.
    links: cedarx_kernel::KLinks,
    /// The links by the hash of an `==` slot (`cedarx_kernel::link_index` of
    /// `links`); empty on the full kind loaded by `UncheckedPolicySet::from_bytes`.
    index: cedarx_kernel::KLinkIndex,
}

/// The links of a set without templates, which the kernel reads as
/// `no_links`.
static NO_LINKS: cedarx_kernel::KLinks = cedarx_kernel::KLinks {
    digest: Vec::new(),
    templates: Vec::new(),
    links: Vec::new(),
    forbids: None,
};

/// The index of [`NO_LINKS`]. The kernel's `decide` and `is_authorized` do
/// not read it on a set without templates.
static NO_INDEX: cedarx_kernel::KLinkIndex = cedarx_kernel::KLinkIndex {
    bb: Vec::new(),
    pb: Vec::new(),
    rb: Vec::new(),
    rest: Vec::new(),
};

/// Cedar's authorization decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    /// At least one permit is satisfied and no forbid is.
    Allow,
    /// A forbid is satisfied, or no permit is.
    Deny,
}

impl fmt::Display for Decision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Decision::Allow => "Allow",
            Decision::Deny => "Deny",
        })
    }
}

/// Cedar's response. Policies are indices into the policy set that produced the
/// response, in increasing order. [`PolicySet::get`] gives their ids, and
/// [`Response::determining_ids`] and [`Response::erroring_ids`] list them. A
/// response belongs to the set that produced it: the indices mean nothing for
/// another set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    /// Allow or Deny.
    pub decision: Decision,
    /// The satisfied forbid policies if the decision is `Deny`, the satisfied
    /// permit policies if it is `Allow`.
    pub determining: Vec<u32>,
    /// The policies whose evaluation raised a Cedar error, with the error.
    pub erroring: Vec<(u32, CedarError)>,
}

impl Default for Response {
    /// A deny with no policies, the starting point of
    /// `UncheckedPolicySet::is_authorized_into`.
    fn default() -> Self {
        Response {
            decision: Decision::Deny,
            determining: Vec::new(),
            erroring: Vec::new(),
        }
    }
}

impl Response {
    /// Returns the ids of the determining policies, in index order. `set` must be the set that
    /// produced the response; for another set this panics or returns the wrong ids.
    pub fn determining_ids<'a, K: Kind>(
        &'a self,
        set: &'a PolicySet<K>,
    ) -> impl Iterator<Item = &'a str> {
        self.determining
            .iter()
            .map(move |&i| set.policies()[i as usize].id.as_str())
    }

    /// Returns the ids of the policies whose evaluation raised a Cedar error, with the error, in
    /// index order. `set` must be the set that produced the response.
    pub fn erroring_ids<'a, K: Kind>(
        &'a self,
        set: &'a PolicySet<K>,
    ) -> impl Iterator<Item = (&'a str, CedarError)> {
        self.erroring
            .iter()
            .map(move |&(i, e)| (set.policies()[i as usize].id.as_str(), e))
    }
}

/// How a policy set is loaded.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoadOptions {
    /// Whether to apply the load-time rewrites: fused instructions and, for a set with templates,
    /// the index of the links. Load-time optimization may cost more at compiled policy set load
    /// time, but it can pay off if you plan to cache the loaded program and perform many
    /// authorization calls with it.
    pub optimize: bool,
}

/// Pack `req` into `slot`, reusing its buffers, and return the loaded request.
pub(crate) fn pack_slot<'r>(
    slot: &'r mut Option<LoadedRequest>,
    req: &Request,
) -> Result<&'r mut LoadedRequest, AuthzError> {
    match slot {
        Some(p) => {
            p.repack(req).map_err(AuthzError::Layout)?;
            Ok(p)
        }
        None => Ok(slot.insert(LoadedRequest::new(req).map_err(AuthzError::Layout)?)),
    }
}

/// Load the protobuf `Request` message `bytes` into `slot`, replacing its request, and return the
/// loaded request.
pub(crate) fn pack_slot_protobuf<'r>(
    slot: &'r mut Option<LoadedRequest>,
    bytes: &[u8],
) -> Result<&'r mut LoadedRequest, AuthzError> {
    let err = |e| {
        let (offset, msg) = crate::load::proto_error(e, bytes.len(), "request UIDs or context");
        AuthzError::Protobuf { offset, msg }
    };
    match slot {
        Some(p) => {
            p.repack_protobuf(bytes).map_err(err)?;
            Ok(p)
        }
        None => Ok(slot.insert(LoadedRequest::from_protobuf(bytes).map_err(err)?)),
    }
}

/// The errors of an authorization call. An error is not a decision: the request is neither
/// allowed nor denied.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum AuthzError {
    /// The VM failed while running the program. The error does not identify the policy that was
    /// running.
    Vm(VmFailure),
    /// The request cannot be laid out in the memory of the VM.
    Layout(LayoutError),
    /// The request or the store does not conform to the schema of the [`PolicySet`].
    Invalid(SchemaError),
    /// The protobuf `Request` message cannot be loaded ([`Session::is_authorized_protobuf`]): the
    /// byte offset in the input, and the reason.
    Protobuf {
        /// The byte of the input where the problem was found.
        offset: usize,
        /// What is wrong at that byte.
        msg: String,
    },
    /// Experimental, feature `overlay`: the entities added to the request are rejected
    /// (`Session::is_authorized_with_entities`).
    #[cfg(feature = "overlay")]
    Entities(EntitiesError),
    /// Experimental, feature `slicing`: a request for a `SlicedPolicySet` whose principal, action or
    /// resource is not the UID the set was sliced by (`crate::SliceWith`). The set was not run. This
    /// is a caller or configuration error (the request was sent to the wrong set), not a property of
    /// the request: another set, or the unsliced set, can authorize it.
    #[cfg(feature = "slicing")]
    InvalidForSlice(crate::slice::SliceVar),
    /// Experimental, feature `slicing`: a request for a `SlicedPolicySet` built with a
    /// `crate::SliceWithHierarchy`, whose fixed entity has other ancestors in the store than the ones
    /// the set was sliced by. The set was not run. This is a configuration error: the store and the
    /// set have different hierarchies (`SlicedPolicySet::check_store` detects it before any request).
    #[cfg(feature = "slicing")]
    InvalidHierarchyForSlice(crate::slice::SliceVar),
}

impl fmt::Display for AuthzError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AuthzError::Vm(e) => write!(f, "{e}"),
            AuthzError::Layout(e) => write!(f, "{e}"),
            AuthzError::Invalid(e) => write!(f, "{e}"),
            AuthzError::Protobuf { offset, msg } => write!(f, "request byte {offset}: {msg}"),
            #[cfg(feature = "overlay")]
            AuthzError::Entities(e) => write!(f, "{e}"),
            #[cfg(feature = "slicing")]
            AuthzError::InvalidForSlice(v) => {
                write!(
                    f,
                    "the request's {v} is not the one the policy set was sliced by"
                )
            }
            #[cfg(feature = "slicing")]
            AuthzError::InvalidHierarchyForSlice(v) => {
                write!(
                    f,
                    "the store's ancestors of the request's {v} are not the ones the policy set was sliced by"
                )
            }
        }
    }
}

impl std::error::Error for AuthzError {}

/// `cedarx_kernel::is_authorized` on `store` with the hints of `vm`. Out of line, so that the
/// code of the lookups without hints is not changed by it.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn is_authorized_hinted<K: Kind>(
    set: &UncheckedPolicySet<K>,
    vm: &mut Vm,
    store: &UncheckedStore,
    req: &LoadedRequest,
    acts: Option<Acts<'_>>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    #[cfg(feature = "turbo-memo")]
    if set.memoized(store) {
        let v = vars(req);
        vm.memo.begin(v.principal, v.resource);
        let r = with_actions!(
            acts,
            store.entries() as u32,
            &Memoized {
                store,
                rq: &req.arena.data,
                memo: std::cell::Cell::new(Some(&mut vm.memo)),
            },
            |e| cedarx_kernel::is_authorized(
                &set.prog,
                set.klinks(),
                set.kindex(),
                &set.effects,
                &store.arena.data,
                &req.arena.data,
                &v,
                e,
                &mut vm.work,
                &mut vm.stack,
                &mut vm.refs,
                &mut vm.fields,
                &mut vm.res,
                &mut vm.tres,
                permits,
                forbids,
                erroring,
            )
        );
        if store.entries() >= HINTED_MIN {
            set.memo_probe.record(vm.memo.hits());
        }
        return r;
    }
    with_actions!(
        acts,
        store.entries() as u32,
        &Hinted {
            store,
            hints: &vm.hints,
        },
        |e| cedarx_kernel::is_authorized(
            &set.prog,
            set.klinks(),
            set.kindex(),
            &set.effects,
            &store.arena.data,
            &req.arena.data,
            &vars(req),
            e,
            &mut vm.work,
            &mut vm.stack,
            &mut vm.refs,
            &mut vm.fields,
            &mut vm.res,
            &mut vm.tres,
            permits,
            forbids,
            erroring,
        )
    )
}

/// `cedarx_kernel::decide` on `store` with the hints of `vm`, out of line.
#[inline(never)]
fn decide_hinted<K: Kind>(
    set: &UncheckedPolicySet<K>,
    vm: &mut Vm,
    store: &UncheckedStore,
    req: &LoadedRequest,
    acts: Option<Acts<'_>>,
) -> Result<bool, VmFailure> {
    #[cfg(feature = "turbo-memo")]
    if set.memoized(store) {
        let v = vars(req);
        vm.memo.begin(v.principal, v.resource);
        let r = with_actions!(
            acts,
            store.entries() as u32,
            &Memoized {
                store,
                rq: &req.arena.data,
                memo: std::cell::Cell::new(Some(&mut vm.memo)),
            },
            |e| cedarx_kernel::decide(
                &set.prog,
                set.klinks(),
                set.kindex(),
                &store.arena.data,
                &req.arena.data,
                &v,
                e,
                &mut vm.work,
                &mut vm.stack,
                &mut vm.refs,
                &mut vm.fields,
                &mut vm.res,
                &mut vm.tres,
            )
        );
        if store.entries() >= HINTED_MIN {
            set.memo_probe.record(vm.memo.hits());
        }
        return r;
    }
    with_actions!(
        acts,
        store.entries() as u32,
        &Hinted {
            store,
            hints: &vm.hints,
        },
        |e| cedarx_kernel::decide(
            &set.prog,
            set.klinks(),
            set.kindex(),
            &store.arena.data,
            &req.arena.data,
            &vars(req),
            e,
            &mut vm.work,
            &mut vm.stack,
            &mut vm.refs,
            &mut vm.fields,
            &mut vm.res,
            &mut vm.tres,
        )
    )
}

/// The minimum number of entities above which hints ([`Hinted`]) are used for store lookups.
/// Below it a binary search takes four steps or fewer, as many as checking a hint, and the
/// hints slow down small stores.
pub const HINTED_MIN: usize = 48;

/// The expected hits per run (`memo_gate::expected_hits`) from which the lookups of a run on a
/// store below [`HINTED_MIN`] entities use the memos (the feature `turbo-memo`). A memo hit saves
/// 4 to 8 ns over a search on such a store, and a run through the memo pays 4 to 6 ns more for its
/// first lookup (`begin`, the borrow, the miss), so one hit is about the break even.
#[cfg(feature = "turbo-memo")]
pub const MEMO_MIN_HITS: f32 = 1.0;

impl<K: Kind> UncheckedPolicySet<K> {
    /// The table of hints for the lookups of a run on `store`, if they are to use one. Only
    /// speed depends on it: both give the kernel's answer.
    #[inline(always)]
    pub(crate) fn hinted(&self, store: &UncheckedStore) -> bool {
        self.reads_entities && (store.entries() >= HINTED_MIN || self.memoized(store))
    }

    /// Do the lookups of a run go through the memos of [`Memoized`] (the feature `turbo-memo`)?
    /// On a store below [`HINTED_MIN`] entities, where there are no hints, for a set whose runs
    /// are expected to hit the memos at least [`MEMO_MIN_HITS`] times (a memo pays when a run
    /// repeats lookups; a set with templates has none, `memo_hits` is 0). On a store of
    /// [`HINTED_MIN`] entities up to `cedarx_kernel::index::LARGE`, for a set without templates
    /// whose first runs averaged enough hits (`memo_gate::MemoProbe`). Above that the kernel
    /// resolves the principal and the resource once per run, which the memos would undo
    /// (`Entities::large`), and the memos are not used. Only speed depends on it.
    #[inline(always)]
    fn memoized(&self, store: &UncheckedStore) -> bool {
        #[cfg(feature = "turbo-memo")]
        {
            if !self.reads_entities {
                return false;
            }
            if store.entries() < HINTED_MIN {
                return self.memo_hits() >= MEMO_MIN_HITS;
            }
            self.tpl.is_none() && !cedarx_kernel::Entities::large(store) && self.memo_probe.on()
        }
        #[cfg(not(feature = "turbo-memo"))]
        {
            let _ = store;
            false
        }
    }

    /// Decode a compiled policy set and check its program (the kernel's
    /// [`cedarx_kernel::decode_policy_set`], which runs [`cedarx_kernel::prog::verify`]:
    /// the forward jumps and the stack heights the VM loop relies on). The program
    /// runs as decoded. Fails on a compiled policy set of the other kind. For one request per
    /// load (a cold start). The loader copies what it keeps (the hash, the schema id, the
    /// payload, the sections of the metadata and the program); it keeps no reference to
    /// `bytes`, which the caller can drop after the call.
    pub fn from_bytes(bytes: &[u8]) -> Result<UncheckedPolicySet<K>, LoadError> {
        Self::load(bytes, false)
    }

    /// `UncheckedPolicySet::from_bytes`, then with `options.optimize` the load-time rewrites: the
    /// superinstructions of [`cedarx_kernel::prog::fuse_program`] (and
    /// `pshbol; jmpfal`/`jmptru` as a `jmpalw`) in the program and the template
    /// blocks, and on a full set with templates the index of the links
    /// ([`cedarx_kernel::link_index`]), with which `is_authorized` tests only the
    /// links that can hold on the request.
    ///
    /// This is the constructor for a set that serves many requests: batches, or
    /// long-lived `UncheckedSession`s on one load. The load is longer and each request
    /// shorter. Measured on the benchmarks (`docs/BYTECODE_DESIGN.md` §6.8), the
    /// longer load is paid back after 8 to 22 requests on `large_context` and the
    /// sets with templates, about 90 on `hotel_chains`, 230 on `doc_sharing`, and
    /// more than 1000 on sets the rewrites barely speed up. For a
    /// cold start or a few requests per load, use `UncheckedPolicySet::from_bytes`
    /// (decode and verify only).
    ///
    /// The answers are those of `from_bytes`: `end_to_end` and `end_to_end_t`
    /// (`cedarx/verif`) hold for the program, the links and the index of either
    /// load path.
    pub fn from_bytes_with(
        bytes: &[u8],
        options: &LoadOptions,
    ) -> Result<UncheckedPolicySet<K>, LoadError> {
        Self::load(bytes, options.optimize)
    }

    /// `UncheckedPolicySet::from_bytes` on an owned `Vec`. The kernel's decoder takes a `&Vec<u8>`,
    /// so `from_bytes` copies its slice first and this does not: the peak of the load is lower by
    /// the size of the compiled policy set. The set keeps nothing of the bytes, which are dropped
    /// on return.
    pub fn from_vec(bytes: Vec<u8>) -> Result<UncheckedPolicySet<K>, LoadError> {
        Self::load_vec(&bytes, false)
    }

    /// `UncheckedPolicySet::from_bytes_with` on an owned `Vec`; see
    /// `UncheckedPolicySet::from_vec`.
    pub fn from_vec_with(
        bytes: Vec<u8>,
        options: &LoadOptions,
    ) -> Result<UncheckedPolicySet<K>, LoadError> {
        Self::load_vec(&bytes, options.optimize)
    }

    /// The program kept is `fp` of `CedarxProofs.Fuse.LoadProg kps.prog fp`
    /// (`cedarx/verif`): `kps.prog` without `optims`, the program `fuse_program`
    /// returns with it. The links kept are `flk` of
    /// `CedarxProofs.LinksEnd.LoadLinks kps.links flk`: the decoded links, with each
    /// template block and the forbids program fused the same way. The index of the
    /// links is `lx` of `links::link_index flk = ok lx`, the hypothesis `hlx` of
    /// `CedarxProofs.CorrectOnBytes.end_to_end_decision_t`; on the full kind it is that
    /// index under `optimize` and an index without buckets otherwise
    /// (`CedarxProofs.LinksEnd.LoadIndex flk lx`, the hypothesis `hlx` of
    /// `end_to_end_t`). `decode_policy_set`
    /// is the subject of `CedarxProofs.Artifact.decode_policy_set_correct` and
    /// `CedarxProofs.LinksDecode.decode_policy_set_correct_t`. This link, the kind
    /// check and the moves of `prog`, `effects` and `links` into the set are stated by
    /// this comment and the docstrings of `CedarxProofs.CorrectOnBytes.end_to_end` and
    /// `end_to_end_t`, not proved: this crate is not translated.
    fn load(bytes: &[u8], optims: bool) -> Result<UncheckedPolicySet<K>, LoadError> {
        let table = cedarx_kernel::decode_policy_set(&bytes.to_vec()).map_err(cepa_error)?;
        Self::check_kind(&table, bytes)?;
        Self::finish(table, bytes, optims)
    }

    /// `load` on bytes that are already a `Vec`: `decode_policy_set` takes a `&Vec<u8>`, so this
    /// does not copy the compiled policy set. The set keeps nothing of `bytes`. (`load` drops its
    /// copy right after the decode, so it does not hold it during `finish`.)
    fn load_vec(bytes: &Vec<u8>, optims: bool) -> Result<UncheckedPolicySet<K>, LoadError> {
        let table = cedarx_kernel::decode_policy_set(bytes).map_err(cepa_error)?;
        Self::check_kind(&table, bytes)?;
        Self::finish(table, bytes, optims)
    }

    /// Fail if the decoded compiled policy set is of the other kind.
    pub(crate) fn check_kind(
        table: &cedarx_kernel::KPolicySet,
        bytes: &[u8],
    ) -> Result<(), LoadError> {
        if table.kind != K::CODE {
            // the kind byte follows the magic and the version (8 bytes), the
            // hash, the schema id, the payload, the sections (the links
            // section too), the number of policies and the policy table
            let offset = sections_end(bytes, table.payload.len()).unwrap_or(bytes.len())
                + 4
                + table.ids.iter().map(|id| 4 + id.len() + 1).sum::<usize>();
            let other = if table.kind == cedarx_kernel::KIND_FULL {
                "full"
            } else {
                "decision"
            };
            return Err(LoadError::decode(
                offset,
                format!("a {other} program, expected a {} program", K::NAME),
            ));
        }
        Ok(())
    }

    /// The rest of `load`: the metadata, the policies, the fuse, the links.
    pub(crate) fn finish(
        mut table: cedarx_kernel::KPolicySet,
        bytes: &[u8],
        optims: bool,
    ) -> Result<UncheckedPolicySet<K>, LoadError> {
        let not_utf8 = |_| LoadError::decode(0, "string is not UTF-8");
        let mut input_hash = [0; cedarx_kernel::cepa::HASH_LEN];
        // `decode_policy_set` checked that the compiled policy set holds the hash
        let at = cedarx_kernel::cepa::HASH_AT;
        input_hash.copy_from_slice(&bytes[at..at + cedarx_kernel::cepa::HASH_LEN]);
        let at = cedarx_kernel::cepa::SCHEMA_ID_AT;
        let mut id = [0; cedarx_kernel::schema::SCHEMA_ID_LEN];
        id.copy_from_slice(&bytes[at..at + cedarx_kernel::schema::SCHEMA_ID_LEN]);
        let schema_id = if id == [0; cedarx_kernel::schema::SCHEMA_ID_LEN] {
            None
        } else {
            Some(id)
        };
        // `decode_policy_set` checked that the bytes of the sections are in the
        // compiled policy set
        let sections = table
            .sections
            .iter()
            .map(|&(id, o, n)| (id, bytes[o..o + n].to_vec()))
            .collect();
        let metadata = Metadata {
            version: table.version,
            input_hash,
            payload: String::from_utf8(std::mem::take(&mut table.payload)).map_err(not_utf8)?,
            schema_id,
            sections,
        };
        let ids = std::mem::take(&mut table.ids);
        let mut policies = Vec::with_capacity(ids.len());
        for (id, &e) in ids.into_iter().zip(&table.effects) {
            let id = String::from_utf8(id).map_err(not_utf8)?;
            let effect = if e == cedarx_kernel::PERMIT {
                Effect::Permit
            } else {
                Effect::Forbid
            };
            policies.push(PolicyInfo { id, effect });
        }
        let prog = if optims {
            cedarx_kernel::prog::fuse_program(table.prog)
        } else {
            table.prog
        };
        let tpl = if table.links.templates.is_empty() {
            // `decode_policy_set` reads no link without a template
            None
        } else {
            Some(Box::new(templates_of(
                table.links,
                policies.len(),
                optims,
                K::CODE == cedarx_kernel::KIND_DECISION,
            )?))
        };
        Ok(UncheckedPolicySet {
            reads_entities: prog.find_principal || prog.find_resource || tpl.is_some(),
            #[cfg(feature = "turbo-memo")]
            memo_hits: std::sync::OnceLock::new(),
            #[cfg(feature = "turbo-memo")]
            memo_probe: Default::default(),
            metadata,
            effects: table.effects,
            prog,
            policies: policies.into_boxed_slice(),
            tpl,
            kind: PhantomData,
        })
    }

    /// The hits the memos of a run are expected to have, which the gate compares with
    /// [`MEMO_MIN_HITS`] (the feature `turbo-memo`).
    #[cfg(feature = "turbo-memo")]
    #[doc(hidden)]
    pub fn memo_hits(&self) -> f32 {
        *self.memo_hits.get_or_init(|| {
            if self.tpl.is_some() {
                0.0
            } else {
                crate::memo_gate::expected_hits(&self.prog)
            }
        })
    }

    /// Replace the expected hits, to force the choice of the gate in a test: `f32::INFINITY` for
    /// the memos on a store below [`HINTED_MIN`] entities when the program reads them, `0.0` for
    /// none (the feature `turbo-memo`). Only speed depends on it.
    #[cfg(feature = "turbo-memo")]
    #[doc(hidden)]
    pub fn set_memo_hits(&mut self, hits: f32) {
        self.memo_hits = std::sync::OnceLock::from(hits);
        self.memo_probe.force(hits >= MEMO_MIN_HITS);
    }

    /// The metadata of the compiled policy set.
    pub fn metadata(&self) -> &Metadata {
        &self.metadata
    }

    /// The links the kernel reads: those of the compiled policy set, or [`NO_LINKS`].
    pub(crate) fn klinks(&self) -> &cedarx_kernel::KLinks {
        match &self.tpl {
            Some(t) => &t.links,
            None => &NO_LINKS,
        }
    }

    /// The index of the links the kernel reads, or [`NO_INDEX`].
    pub(crate) fn kindex(&self) -> &cedarx_kernel::KLinkIndex {
        match &self.tpl {
            Some(t) => &t.index,
            None => &NO_INDEX,
        }
    }

    /// The program, as the kernel reads it.
    #[cfg(feature = "slicing")]
    pub(crate) fn prog(&self) -> &Program {
        &self.prog
    }

    /// The effect bytes of the policies, as the kernel reads them.
    pub(crate) fn effects(&self) -> &Vec<u8> {
        &self.effects
    }

    /// Whether the program reads the entity of the principal or of the resource
    /// (the field `reads_entities`).
    pub(crate) fn reads_entities(&self) -> bool {
        self.reads_entities
    }

    /// Whether the set has templates.
    #[cfg(feature = "turbo-memo")]
    pub(crate) fn has_templates(&self) -> bool {
        self.tpl.is_some()
    }

    /// The id and effect of each policy: the static policies, in the order of
    /// the result slots of the program, then the links (`UncheckedPolicySet::links`).
    pub fn policies(&self) -> &[PolicyInfo] {
        &self.policies
    }

    /// The templates of the set, empty for a set without templates.
    pub fn templates(&self) -> &[TemplateInfo] {
        self.tpl.as_ref().map_or(&[], |t| &t.templates)
    }

    /// The links of the set, in the order of their entries in
    /// `UncheckedPolicySet::policies`, which are its last entries.
    pub fn links(&self) -> &[LinkInfo] {
        self.tpl.as_ref().map_or(&[], |t| &t.links_info)
    }

    /// The id and effect of a policy (by index). Panics if `i` is not below
    /// `self.policies().len()`.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        &self.policies[i as usize]
    }

    /// The program: result slot `i` is the status of static policy `i`
    /// (full), or the decision on the static policies, 1 for allow (decision).
    pub fn program(&self) -> &Program {
        &self.prog
    }

    /// The block of template `t` (by index into `UncheckedPolicySet::templates`): one
    /// result slot, 1 iff the template with its slot tests replaced by `true`
    /// is satisfied. Panics if `t` is out of range.
    pub fn template_program(&self, t: u32) -> &Program {
        &self.klinks().templates[t as usize].prog
    }
}

/// The position after the sections of the metadata of a compiled policy set that
/// `decode_policy_set` accepted, whose payload has `payload` bytes. The decoder has read each
/// section header and body, so the reads here are in bounds. `None` if a read is out of range.
fn sections_end(bytes: &[u8], payload: usize) -> Option<usize> {
    let word = |o: usize| le_u32(bytes, o).map(|w| w as usize);
    let mut p = 8 + 2 * cedarx_kernel::cepa::HASH_LEN + 4 + payload;
    let n = word(p)?;
    p += 4;
    for _ in 0..n {
        p += 8 + word(p + 4)?;
    }
    Some(p)
}

/// The UID at offset `o` of the UIDs of a link (`KLink`: the layout of the
/// arena, tag, `[u32 tlen][type][u32 elen][eid]`). The decoder (`rd_slot_uid`) writes `uids`
/// in this layout, so the reads are in bounds. `None` if a read is out of range or a string is
/// not UTF-8.
fn link_uid(uids: &[u8], o: usize) -> Option<EntityUid> {
    let word = |o: usize| le_u32(uids, o).map(|w| w as usize);
    let tl = word(o + 1)?;
    let ty = String::from_utf8(uids.get(o + 5..o + 5 + tl)?.to_vec()).ok()?;
    let el = word(o + 5 + tl)?;
    let eid = String::from_utf8(uids.get(o + 9 + tl..o + 9 + tl + el)?.to_vec()).ok()?;
    Some(EntityUid::new(EntityTypeName::from_encoded(ty), eid))
}

/// The templates and the links of a set whose policy table has `np` entries,
/// the links last, from the decoded links section `links`; the programs fused
/// if `optims`, and the index of the links (`cedarx_kernel::link_index`) built
/// if `decision` or `optims`.
fn templates_of(
    mut links: cedarx_kernel::KLinks,
    np: usize,
    optims: bool,
    decision: bool,
) -> Result<Templates, LoadError> {
    let not_utf8 = |_| LoadError::decode(0, "string is not UTF-8");
    let mut templates = Vec::with_capacity(links.templates.len());
    for t in &links.templates {
        templates.push(TemplateInfo {
            id: String::from_utf8(t.id.clone()).map_err(not_utf8)?,
            effect: if t.effect == cedarx_kernel::PERMIT {
                Effect::Permit
            } else {
                Effect::Forbid
            },
        });
    }
    // the links are the last entries of the policy table
    let ns = np - links.links.len();
    let mut links_info = Vec::with_capacity(links.links.len());
    for (k, l) in links.links.iter().enumerate() {
        let t = &links.templates[l.tpl as usize];
        let uid = |test: u8, o: usize| {
            if test == cedarx_kernel::TEST_NONE {
                Ok(None)
            } else {
                link_uid(&l.uids, o)
                    .map(Some)
                    .ok_or_else(|| LoadError::decode(0, "string is not UTF-8"))
            }
        };
        links_info.push(LinkInfo {
            policy: (ns + k) as u32,
            template: l.tpl,
            principal: uid(t.ptest, l.principal)?,
            resource: uid(t.rtest, l.resource)?,
        });
    }
    if optims {
        for t in &mut links.templates {
            let p = std::mem::replace(&mut t.prog, placeholder());
            t.prog = cedarx_kernel::prog::fuse_program(p);
        }
        links.forbids = links.forbids.map(cedarx_kernel::prog::fuse_program);
    }
    // `decide` reads the index on both load paths; `is_authorized` reads it
    // only if it has buckets, so `from_bytes` keeps an empty one on the full kind.
    let index = if decision || optims {
        cedarx_kernel::link_index(&links)
    } else {
        cedarx_kernel::KLinkIndex {
            bb: Vec::new(),
            pb: Vec::new(),
            rb: Vec::new(),
            rest: Vec::new(),
        }
    };
    Ok(Templates {
        templates: templates.into_boxed_slice(),
        links_info: links_info.into_boxed_slice(),
        links,
        index,
    })
}

/// A program to stand in for a template's block while it is fused.
pub(crate) fn placeholder() -> Program {
    Program {
        ops: Vec::new(),
        lits: Vec::new(),
        heights: Vec::new(),
        cap: 0,
        find_principal: false,
        find_resource: false,
    }
}

impl UncheckedPolicySet<kind::FullProgram> {
    /// Evaluate one policy (by index) on a request: run the full program and
    /// read the policy's slot; for a link, test its slots and, if they hold,
    /// run its template's block and read its slot. Panics if `policy` is not
    /// below `self.policies().len()`.
    pub fn evaluate(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        policy: u32,
    ) -> Result<PolicyResult, AuthzError> {
        let lk = self.klinks();
        let ns = self.policies.len() - lk.links.len();
        let slot = if (policy as usize) < ns {
            vm.run_prog(&self.prog, ns, req, store)
                .map_err(AuthzError::Vm)?;
            policy as usize
        } else {
            let l = &lk.links[policy as usize - ns];
            let t = &lk.templates[l.tpl as usize];
            let (st, rq) = (&store.arena.data, &req.arena.data);
            if !cedarx_kernel::link_holds(st, rq, &vars(req), store, t, l) {
                return Ok(PolicyResult::Bool(false));
            }
            vm.run_prog(&t.prog, 1, req, store)
                .map_err(AuthzError::Vm)?;
            0
        };
        match vm.res[slot] {
            0 => Ok(PolicyResult::Bool(false)),
            1 => Ok(PolicyResult::Bool(true)),
            s => cedarx_kernel::status_error(s)
                .map(PolicyResult::Error)
                .ok_or(AuthzError::Vm(VmFailure::Fault)),
        }
    }

    /// Cedar's `isAuthorized` (the kernel's [`cedarx_kernel::is_authorized`]):
    /// the full program runs and the response is read from its result slots.
    /// If the request and the store conform to the schema the set was compiled
    /// for, the decision and the policy lists are Cedar's and the only VM failure
    /// is `OutOfMemory` (`CedarxProofs.CorrectOnBytes.end_to_end`; with templates
    /// `end_to_end_t`); the conversion of the kernel's lists into a `Response` is
    /// tested, not proved.
    /// A VM failure is an error, not a deny (`docs/BYTECODE_DESIGN.md` §6.6).
    pub fn is_authorized(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
    ) -> Result<Response, AuthzError> {
        let mut out = Response::default();
        self.is_authorized_into(vm, store, req, &mut out)?;
        Ok(out)
    }

    /// `UncheckedPolicySet::is_authorized` writing the response into `out`, whose
    /// vectors keep their capacity from one request to the next, so that a
    /// request allocates nothing once `out` has held a response as large.
    /// On an error `out` is unspecified (but valid).
    pub fn is_authorized_into(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.is_authorized_into_acts(vm, store, req, None, out)
    }

    /// `UncheckedPolicySet::is_authorized_into`, with `Some(acts)` on the store with the
    /// schema's actions (`cedarx_kernel::WithActions`): the run of a checked [`Store`].
    pub(crate) fn is_authorized_into_acts(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        acts: Option<Acts<'_>>,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        // The kernel fills the permits and the forbids; the one that is not
        // the determining set stays in `vm.spare` for the next request.
        let mut permits = std::mem::take(&mut out.determining);
        let mut forbids = std::mem::take(&mut vm.spare);
        let allow = if self.hinted(store) {
            is_authorized_hinted(
                self,
                vm,
                store,
                req,
                acts,
                &mut permits,
                &mut forbids,
                &mut out.erroring,
            )
        } else {
            with_actions!(acts, store.entries() as u32, store, |e| {
                cedarx_kernel::is_authorized(
                    &self.prog,
                    self.klinks(),
                    self.kindex(),
                    &self.effects,
                    &store.arena.data,
                    &req.arena.data,
                    &vars(req),
                    e,
                    &mut vm.work,
                    &mut vm.stack,
                    &mut vm.refs,
                    &mut vm.fields,
                    &mut vm.res,
                    &mut vm.tres,
                    &mut permits,
                    &mut forbids,
                    &mut out.erroring,
                )
            })
        };
        let allow = match allow {
            Ok(allow) => allow,
            Err(e) => {
                out.determining = permits;
                vm.spare = forbids;
                return Err(AuthzError::Vm(e));
            }
        };
        if allow {
            out.decision = Decision::Allow;
            out.determining = permits;
            vm.spare = forbids;
        } else {
            out.decision = Decision::Deny;
            out.determining = forbids;
            vm.spare = permits;
        }
        Ok(())
    }
}

impl UncheckedPolicySet<kind::DecisionProgram> {
    /// The decision only: the decision program (the kernel's
    /// [`cedarx_kernel::decide`]). As compiled, it runs the forbid policies
    /// first and stops at the first satisfied forbid, or at the first
    /// satisfied permit once no forbid is satisfied; the decision is that of
    /// `UncheckedPolicySet::is_authorized` on the full program. With templates, the
    /// decision on the static policies is combined with the links: if it
    /// allows, with a search for a satisfied forbid link; if it denies, with a
    /// search for a satisfied permit link, then, if one is found, for a forbid
    /// link, then the program of the static forbids. Each search stops at the
    /// first satisfied link. If the request and the store conform to the schema, the
    /// decision is Cedar's and the only VM failure is `OutOfMemory`
    /// (`end_to_end_decision`, `end_to_end_decision_t`).
    pub fn decide(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
    ) -> Result<Decision, AuthzError> {
        self.decide_acts(vm, store, req, None)
    }

    /// `UncheckedPolicySet::decide`, with `Some(acts)` on the store with the schema's actions:
    /// the run of a checked [`Store`].
    pub(crate) fn decide_acts(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        acts: Option<Acts<'_>>,
    ) -> Result<Decision, AuthzError> {
        let allow = if self.hinted(store) {
            decide_hinted(self, vm, store, req, acts)
        } else {
            with_actions!(acts, store.entries() as u32, store, |e| {
                cedarx_kernel::decide(
                    &self.prog,
                    self.klinks(),
                    self.kindex(),
                    &store.arena.data,
                    &req.arena.data,
                    &vars(req),
                    e,
                    &mut vm.work,
                    &mut vm.stack,
                    &mut vm.refs,
                    &mut vm.fields,
                    &mut vm.res,
                    &mut vm.tres,
                )
            })
        }
        .map_err(AuthzError::Vm)?;
        Ok(if allow {
            Decision::Allow
        } else {
            Decision::Deny
        })
    }
}

#[cfg(feature = "overlay")]
/// The scratch buffers of a run, borrowed from a `Vm` field by field, so that the entities of the
/// overlay can borrow `vm.ov` and `vm.hints` at the same time.
struct Scr<'a> {
    work: &'a mut Vec<u8>,
    stack: &'a mut Vec<crate::vm::Cell>,
    refs: &'a mut Vec<u32>,
    fields: &'a mut Vec<(u32, u32)>,
    res: &'a mut Vec<u8>,
    tres: &'a mut Vec<u8>,
}

#[cfg(feature = "overlay")]
/// `cedarx_kernel::is_authorized` on `ents`.
#[allow(clippy::too_many_arguments)]
fn is_authorized_over<K: Kind, E: cedarx_kernel::Entities>(
    set: &UncheckedPolicySet<K>,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    v: &cedarx_kernel::Vars,
    ents: &E,
    sc: Scr<'_>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    cedarx_kernel::is_authorized(
        &set.prog,
        set.klinks(),
        set.kindex(),
        &set.effects,
        st,
        rq,
        v,
        ents,
        sc.work,
        sc.stack,
        sc.refs,
        sc.fields,
        sc.res,
        sc.tres,
        permits,
        forbids,
        erroring,
    )
}

#[cfg(feature = "overlay")]
/// `cedarx_kernel::decide` on `ents`.
fn decide_over<K: Kind, E: cedarx_kernel::Entities>(
    set: &UncheckedPolicySet<K>,
    st: &Vec<u8>,
    rq: &Vec<u8>,
    v: &cedarx_kernel::Vars,
    ents: &E,
    sc: Scr<'_>,
) -> Result<bool, VmFailure> {
    cedarx_kernel::decide(
        &set.prog,
        set.klinks(),
        set.kindex(),
        st,
        rq,
        v,
        ents,
        sc.work,
        sc.stack,
        sc.refs,
        sc.fields,
        sc.res,
        sc.tres,
    )
}

#[cfg(feature = "overlay")]
impl<K: Kind> UncheckedPolicySet<K> {
    /// The checks and the packing before an overlay run (`docs/ENTITY_OVERLAY_DESIGN.md` §5.3,
    /// steps 2 to 5): the set has no templates, the added entities are packed behind the request
    /// in `arena` and turned into `ov.ov`, and, if `schema` is given, they pass its entity check.
    /// The guard it returns cuts the arena back when it is dropped, as does an error.
    #[cfg(feature = "overlay")]
    fn open_overlay<'r>(
        &self,
        ov: &mut OvState,
        store: &UncheckedStore,
        arena: &'r mut ArenaBuf,
        added: &[Entity],
        schema: Option<&CompiledSchema>,
    ) -> Result<TailGuard<'r>, AuthzError> {
        if added.len() > OVERLAY_MAX {
            return Err(AuthzError::Entities(EntitiesError::TooMany));
        }
        if self.tpl.is_some() {
            return Err(AuthzError::Entities(EntitiesError::Templates));
        }
        let mut g = TailGuard::new(arena);
        // On a checked store, the errors are those on the store with every schema action, which
        // the store need not hold: an added schema action is `InStore`.
        let sa = schema.map(|cs| cs.overlay_actions(added, &mut ov.key));
        pack_added(store, &mut g, added, ov, sa)?;
        if let Some(cs) = schema {
            cs.check_overlay(&store.arena.data, &g.data, &ov.ov)
                .map_err(AuthzError::Invalid)?;
        }
        Ok(g)
    }
}

#[cfg(feature = "overlay")]
impl<K: Kind> UncheckedPolicySet<K> {
    /// The packing, `prepare_overlay` and, with `schema`, `check_overlay` of an overlay call,
    /// without the run. For `examples/overlay_cost.rs`, which times the phases of the call.
    #[doc(hidden)]
    #[cfg(feature = "internals")]
    #[cfg(feature = "overlay")]
    pub fn probe_open_overlay(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &mut LoadedRequest,
        added: &[Entity],
        schema: Option<&CompiledSchema>,
    ) -> Result<(), AuthzError> {
        self.open_overlay(&mut vm.ov, store, &mut req.arena, added, schema)
            .map(drop)
    }

    /// `prepare_overlay` again on the entities of the last `probe_open_overlay`.
    #[doc(hidden)]
    #[cfg(feature = "internals")]
    #[cfg(feature = "overlay")]
    pub fn probe_reprepare(&self, vm: &mut Vm, store: &UncheckedStore) -> bool {
        vm.ov.reprepare(store)
    }
}

impl UncheckedPolicySet<kind::FullProgram> {
    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// `UncheckedPolicySet::is_authorized` with `added` entities on top of `store`, for this
    /// request only: the result is that of the same call on `UncheckedStore::new` of the
    /// store's entities and `added` (`docs/ENTITY_OVERLAY_DESIGN.md`, `end_to_end_overlay`
    /// in `cedarx/verif`), except where the added entities are refused. `req` is the request
    /// `LoadedRequest::repack` filled, and has the same contents after the call: the records of
    /// the added entities are packed behind it, and cut off again, also on an error and on a panic.
    ///
    /// Refused with `AuthzError::Entities`: more than 16 added entities, a UID given twice or the
    /// UID of an entity of the store, more than 16 parents or 64 ancestors for one entity, a
    /// UID the store names only as an ancestor given parents, an added entity with an added entity
    /// (or itself) among its parents, and a set with templates. An empty
    /// `added` is `UncheckedPolicySet::is_authorized`.
    ///
    /// The unchecked path assumes that the added entities conform to the schema the policies were
    /// compiled for, as it assumes for the store. For entities that do not, the result is not
    /// specified, and the call does not panic.
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &mut LoadedRequest,
        added: &[Entity],
    ) -> Result<Response, AuthzError> {
        let mut out = Response::default();
        self.is_authorized_with_entities_into(vm, store, req, added, &mut out)?;
        Ok(out)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// `UncheckedPolicySet::is_authorized_with_entities` writing the response into `out`, which
    /// keeps its capacity as in `UncheckedPolicySet::is_authorized_into`. On an error `out` is
    /// unspecified (but valid).
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities_into(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &mut LoadedRequest,
        added: &[Entity],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.overlay_into(vm, store, req, added, None, None, out)
    }

    /// The overlay run; with `schema`, the added entities are checked against it (`PolicySet`).
    #[cfg(feature = "overlay")]
    /// With `Some(acts)`, on the store with the schema's actions (a checked [`Store`]).
    #[allow(clippy::too_many_arguments)]
    fn overlay_into(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &mut LoadedRequest,
        added: &[Entity],
        schema: Option<&CompiledSchema>,
        acts: Option<Acts<'_>>,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        if added.is_empty() {
            return self.is_authorized_into_acts(vm, store, req, acts, out);
        }
        let v = vars(req);
        let g = self.open_overlay(&mut vm.ov, store, &mut req.arena, added, schema)?;
        let mut permits = std::mem::take(&mut out.determining);
        let mut forbids = std::mem::take(&mut vm.spare);
        let Vm {
            work,
            stack,
            refs,
            fields,
            res,
            tres,
            hints,
            ov,
            ..
        } = &mut *vm;
        let sc = Scr {
            work,
            stack,
            refs,
            fields,
            res,
            tres,
        };
        let (st, rq) = (&store.arena.data, &g.data);
        // The base layer is `Hinted` as `is_authorized_into` chooses it, never `Memoized`.
        let allow = if self.reads_entities && store.entries() >= HINTED_MIN {
            let base = Hinted { store, hints };
            let ents = Overlaid {
                inner: &base,
                ov: &ov.ov,
            };
            with_actions!(acts, ov.ov.nbase + ov.ov.k, &ents, |e| is_authorized_over(
                self,
                st,
                rq,
                &v,
                e,
                sc,
                &mut permits,
                &mut forbids,
                &mut out.erroring,
            ))
        } else {
            let ents = Overlaid {
                inner: store,
                ov: &ov.ov,
            };
            with_actions!(acts, ov.ov.nbase + ov.ov.k, &ents, |e| is_authorized_over(
                self,
                st,
                rq,
                &v,
                e,
                sc,
                &mut permits,
                &mut forbids,
                &mut out.erroring,
            ))
        };
        drop(g);
        let allow = match allow {
            Ok(allow) => allow,
            Err(e) => {
                out.determining = permits;
                vm.spare = forbids;
                return Err(AuthzError::Vm(e));
            }
        };
        if allow {
            out.decision = Decision::Allow;
            out.determining = permits;
            vm.spare = forbids;
        } else {
            out.decision = Decision::Deny;
            out.determining = forbids;
            vm.spare = permits;
        }
        Ok(())
    }
}

#[cfg(feature = "overlay")]
impl UncheckedPolicySet<kind::DecisionProgram> {
    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// `UncheckedPolicySet::decide` with `added` entities on top of `store`, for this request
    /// only; the refusals, the preconditions and the guarantee are those of
    /// `UncheckedPolicySet::is_authorized_with_entities`.
    #[cfg(feature = "overlay")]
    pub fn decide_with_entities(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &mut LoadedRequest,
        added: &[Entity],
    ) -> Result<Decision, AuthzError> {
        self.overlay_decide(vm, store, req, added, None, None)
    }

    /// The overlay run; with `schema`, the added entities are checked against it (`PolicySet`).
    #[cfg(feature = "overlay")]
    /// With `Some(acts)`, on the store with the schema's actions (a checked [`Store`]).
    fn overlay_decide(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &mut LoadedRequest,
        added: &[Entity],
        schema: Option<&CompiledSchema>,
        acts: Option<Acts<'_>>,
    ) -> Result<Decision, AuthzError> {
        if added.is_empty() {
            return self.decide_acts(vm, store, req, acts);
        }
        let v = vars(req);
        let g = self.open_overlay(&mut vm.ov, store, &mut req.arena, added, schema)?;
        let Vm {
            work,
            stack,
            refs,
            fields,
            res,
            tres,
            hints,
            ov,
            ..
        } = &mut *vm;
        let sc = Scr {
            work,
            stack,
            refs,
            fields,
            res,
            tres,
        };
        let (st, rq) = (&store.arena.data, &g.data);
        let allow = if self.reads_entities && store.entries() >= HINTED_MIN {
            let base = Hinted { store, hints };
            let ents = Overlaid {
                inner: &base,
                ov: &ov.ov,
            };
            with_actions!(acts, ov.ov.nbase + ov.ov.k, &ents, |e| decide_over(
                self, st, rq, &v, e, sc
            ))
        } else {
            let ents = Overlaid {
                inner: store,
                ov: &ov.ov,
            };
            with_actions!(acts, ov.ov.nbase + ov.ov.k, &ents, |e| decide_over(
                self, st, rq, &v, e, sc
            ))
        };
        drop(g);
        let allow = allow.map_err(AuthzError::Vm)?;
        Ok(if allow {
            Decision::Allow
        } else {
            Decision::Deny
        })
    }
}

/// A policy set and a store with the per-thread state to authorize many
/// requests against them: a `Vm` and a `LoadedRequest` whose buffers are
/// reused. A service keeps one `UncheckedSession` per worker thread, each borrowing
/// the shared `UncheckedPolicySet` and `UncheckedStore` (e.g. from an `Arc`). After the first
/// requests, packing and running allocate only when a request is larger than
/// every earlier one. It does not check the request against a schema, even on
/// the set of a [`PolicySet`] (`checked.inner()`); [`Session`]
/// does.
pub struct UncheckedSession<'a, K: Kind = kind::FullProgram> {
    policies: &'a UncheckedPolicySet<K>,
    store: &'a UncheckedStore,
    vm: Vm,
    req: Option<LoadedRequest>,
}

impl<'a, K: Kind> UncheckedSession<'a, K> {
    /// A session on a policy set and a store.
    pub fn new(policies: &'a UncheckedPolicySet<K>, store: &'a UncheckedStore) -> Self {
        UncheckedSession {
            policies,
            store,
            vm: Vm::new(),
            req: None,
        }
    }

    /// Use another store, keeping the buffers.
    pub fn set_store(&mut self, store: &'a UncheckedStore) {
        self.store = store;
    }
}

impl UncheckedSession<'_, kind::FullProgram> {
    /// Lay out the request, then `UncheckedPolicySet::is_authorized`.
    pub fn is_authorized(&mut self, req: &Request) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.is_authorized(&mut self.vm, store, preq)
    }

    /// `UncheckedSession::is_authorized` writing the response into `out`
    /// (`UncheckedPolicySet::is_authorized_into`): no allocation once `out` has held
    /// a response as large.
    pub fn is_authorized_into(
        &mut self,
        req: &Request,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.is_authorized_into(&mut self.vm, store, preq, out)
    }

    /// Load the protobuf `Request` message `bytes` (`UncheckedSession::is_authorized` on the
    /// request `cedarx_kernel::load_request` packs), then `UncheckedPolicySet::is_authorized`.
    pub fn is_authorized_protobuf(&mut self, bytes: &[u8]) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        policies.is_authorized(&mut self.vm, store, preq)
    }

    /// [`UncheckedSession::is_authorized_protobuf`] writing the response into `out`.
    pub fn is_authorized_protobuf_into(
        &mut self,
        bytes: &[u8],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        policies.is_authorized_into(&mut self.vm, store, preq, out)
    }

    /// Evaluate one policy (by index).
    pub fn evaluate(&mut self, req: &Request, policy: u32) -> Result<PolicyResult, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.evaluate(&mut self.vm, store, preq, policy)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Lay out the request, then `UncheckedPolicySet::is_authorized_with_entities`: the request is
    /// authorized as if `added` were entities of the store.
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities(
        &mut self,
        req: &Request,
        added: &[Entity],
    ) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = pack_slot(&mut self.req, req)?;
        policies.is_authorized_with_entities(&mut self.vm, store, preq, added)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// `UncheckedSession::is_authorized_with_entities` writing the response into `out`
    /// (`UncheckedPolicySet::is_authorized_with_entities_into`).
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities_into(
        &mut self,
        req: &Request,
        added: &[Entity],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = pack_slot(&mut self.req, req)?;
        policies.is_authorized_with_entities_into(&mut self.vm, store, preq, added, out)
    }
}

impl UncheckedSession<'_, kind::DecisionProgram> {
    /// Lay out the request, then `UncheckedPolicySet::decide`.
    pub fn decide(&mut self, req: &Request) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.decide(&mut self.vm, store, preq)
    }

    /// Load the protobuf `Request` message `bytes`, then `UncheckedPolicySet::decide`.
    pub fn decide_protobuf(&mut self, bytes: &[u8]) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        policies.decide(&mut self.vm, store, preq)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Lay out the request, then `UncheckedPolicySet::decide_with_entities`.
    #[cfg(feature = "overlay")]
    pub fn decide_with_entities(
        &mut self,
        req: &Request,
        added: &[Entity],
    ) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = pack_slot(&mut self.req, req)?;
        policies.decide_with_entities(&mut self.vm, store, preq, added)
    }
}

/// A store of entities checked against a compiled schema, built and checked in one step by
/// [`Store::from_json`], [`Store::from_protobuf`] or [`Store::new`]. It can be used with any
/// [`PolicySet`] of the same compiled schema.
///
/// The store holds the given entities that are not schema actions. A run looks up every schema
/// action in the action table of the compiled schema, and reads it as an entity with no
/// attributes, no tags and the ancestors given by the schema. The responses are those on the given
/// entities with the ancestors of their action entities closed over the schema's action hierarchy
/// and every missing schema action added.
#[derive(Clone, Debug)]
pub struct Store {
    pub(crate) store: UncheckedStore,
    pub(crate) compiled_schema: u64,
    acts: SchemaActions,
    /// The address of a record with no fields in the store segment.
    empty: u32,
}

/// The compiled schema of a [`Store`], whose action table holds the store's schema actions. Its
/// `Debug` shows only the number of actions.
#[derive(Clone)]
struct SchemaActions(Arc<CompiledSchema>);

impl fmt::Debug for SchemaActions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SchemaActions({} actions)", self.0.ks.acts.len())
    }
}

impl Store {
    /// Loads entities from cedar-policy's JSON entities format and checks them against `schema`.
    /// An action entity of `json` conforms if it has no attributes and no tags, and if its
    /// ancestors, closed over the schema's action hierarchy, are its ancestors in the schema; the
    /// returned store reads it, and every other schema action, from the action table of the
    /// compiled schema. The returned store keeps a clone of the `Arc` `schema` and can be used
    /// with any [`PolicySet`] of `schema`. Entities that do not conform give [`SchemaError::Entity`]. A store that leaves no room in
    /// its arena for the record with no fields, which is laid out before the check, gives
    /// `SchemaError::Layout(LayoutError::TooLarge)`, whether it conforms or not.
    pub fn from_json(schema: &Arc<CompiledSchema>, json: &str) -> Result<Store, SchemaError> {
        let store = UncheckedStore::from_json(json).map_err(SchemaError::Load)?;
        Self::check(schema, store)
    }

    /// Loads entities from cedar-policy's protobuf `Entities` message and checks them against
    /// `schema`, as [`Store::from_json`] does.
    pub fn from_protobuf(schema: &Arc<CompiledSchema>, bytes: &[u8]) -> Result<Store, SchemaError> {
        let store = UncheckedStore::from_protobuf(bytes).map_err(SchemaError::Load)?;
        Self::check(schema, store)
    }

    /// Converts cedar-policy's `Entities` and checks them against `schema`. The entities are encoded
    /// with `Protobuf::encode` and loaded with [`Store::from_protobuf`]. The store is equal to the one
    /// [`Store::from_json`] loads from the same entities, up to the order of set elements.
    #[cfg(feature = "cedar")]
    pub fn from_cedar(
        schema: &Arc<CompiledSchema>,
        entities: &cedar_policy::Entities,
    ) -> Result<Store, SchemaError> {
        let store = crate::cedar::unchecked_store(entities).map_err(|e| match e {
            crate::cedar::ConvertError::Layout(p) => SchemaError::Layout(p),
            crate::cedar::ConvertError::DuplicateEntity(u) => SchemaError::DuplicateEntity(u),
            e => SchemaError::Convert(e.to_string()),
        })?;
        Self::check(schema, store)
    }

    /// Builds a store from `entities` and checks them against `schema`, as [`Store::from_json`]
    /// does.
    pub fn new(
        schema: &Arc<CompiledSchema>,
        entities: impl IntoIterator<Item = Entity>,
    ) -> Result<Store, SchemaError> {
        let store = UncheckedStore::new(entities).map_err(SchemaError::of_store)?;
        Self::check(schema, store)
    }

    /// Lays out the empty record that the runs give the schema actions, checks the store against
    /// the schema with the ancestors of its action entities closed over the schema's action
    /// hierarchy, and clears the data flag of its action entities (`cedarx_kernel::check_store`).
    /// The checked runs then read every schema action from the action table of the compiled
    /// schema (`cedarx_kernel::WithActions`). A store whose entities do not conform gives the
    /// [`SchemaError::Entity`] of the first entity that `cedarx_kernel::check_entity_closed`
    /// rejects.
    ///
    /// In the Lean spec, the runs on this store are runs on `addActions cs es`, where `es` is the
    /// given store and `cs` the compiled schema; `end_to_end_checked` is stated for them
    /// (`GUARANTEES.md` [ACTIONS]).
    fn check(
        schema: &Arc<CompiledSchema>,
        mut store: UncheckedStore,
    ) -> Result<Store, SchemaError> {
        let empty =
            match cedarx_kernel::check_store(&schema.ks, &mut store.arena.data, &mut store.index) {
                Ok(empty) => empty,
                Err(cedarx_kernel::StoreError::Layout(e)) => {
                    return Err(SchemaError::Layout(LayoutError::from(e)));
                }
                Err(cedarx_kernel::StoreError::Entities) => {
                    return Err(schema.store_error(&store.arena.data, store.index()));
                }
            };
        // The checked runs give a schema action the id `nbase + x` and need it below `2^32`
        // (`hlen`); an overlay run starts the table at `entries + k` with `k <= OVERLAY_MAX`.
        if store.entries() + schema.ks.acts.len() + cedarx_kernel::overlay::OVERLAY_MAX
            >= u32::MAX as usize
        {
            return Err(SchemaError::Layout(LayoutError::TooLarge));
        }
        Ok(Store {
            store,
            compiled_schema: schema.id,
            acts: SchemaActions(Arc::clone(schema)),
            empty,
        })
    }

    /// Returns the schema's actions for the checked runs on this store.
    pub(crate) fn actions(&self) -> Acts<'_> {
        Acts {
            ks: &self.acts.0.ks,
            empty: self.empty,
        }
    }

    /// Returns the ancestors of `uid`. For a schema action, they are its ancestors in the schema.
    /// For any other UID the store holds, they are the transitive closure of its parents in the
    /// store. Empty for any other UID.
    pub fn ancestors(&self, uid: &EntityUid) -> std::collections::BTreeSet<EntityUid> {
        let key = crate::arena::uid_key_bytes(uid.ty.encoded().as_bytes(), uid.eid.as_bytes());
        let ks = &self.acts.0.ks;
        if !self.store.holds_key(&key)
            && let Some(x) = cedarx_kernel::find_action_sorted(ks, &key, 0, key.len())
        {
            return ks.acts[x]
                .ancestors
                .iter()
                .map(|s| index_uid(&ks.bytes[s.o..s.o + s.n]))
                .collect();
        }
        // `UncheckedStore::ancestors` fails only on an index key that is not a UID key, and the
        // store loaders write UID keys (`index_uid`).
        self.store.ancestors(uid).unwrap_or_default()
    }

    /// Returns the number of entities in the store: the entities of the store that are not schema
    /// actions, and the schema's actions.
    pub fn len(&self) -> usize {
        self.store.len() + self.acts.0.ks.acts.len()
    }

    /// Returns `true` if the store has no entities: no entity of its own and no schema action.
    pub fn is_empty(&self) -> bool {
        self.store.is_empty() && self.acts.0.ks.acts.is_empty()
    }
}

/// A compiled policy set, loaded from a compiled policy set written by `cedarc` together with the
/// compiled schema of the schema it was compiled for. It authorizes requests on checked stores
/// ([`Store`]) and checks each request against the compiled schema. A `PolicySet` is immutable
/// and can be shared between threads.
///
/// The constructors reject a compiled policy set whose schema id ([`Metadata::schema_id`]) is not
/// the id of the compiled schema ([`CompiledSchema::schema_id`]), or that has no schema id: the
/// compiled policy set and the compiled schema were not compiled from the same schema. The ids are
/// hashes written by `cedarc`. They are not proved, and they do not protect against a compiled
/// policy set made to collide. [`PolicySet::reload`] loads another compiled policy set of the same
/// schema, such as a relinked one.
///
/// With templates, the policies of the set are the static policies, then the links.
///
/// The guarantee is stated by `CedarxProofs.CorrectOnBytesChecked.end_to_end_checked` and
/// `end_to_end_checked_decision` (`cedarx/verif`): on a request and a store that pass the
/// checks, the response is Cedar's. These theorems have the checks in place of the hypothesis
/// that the inputs conform to the schema.
#[derive(Clone, Debug)]
pub struct PolicySet<K: Kind = kind::FullProgram> {
    set: UncheckedPolicySet<K>,
    compiled_schema: Arc<CompiledSchema>,
}

impl<K: Kind> PolicySet<K> {
    /// A policy set with the compiled schema of its schema. Fails if the schema ids
    /// differ, or if the set has none.
    fn build(
        set: UncheckedPolicySet<K>,
        compiled_schema: &Arc<CompiledSchema>,
    ) -> Result<Self, LoadError> {
        Self::same_schema(&set, compiled_schema)?;
        Ok(PolicySet {
            set,
            compiled_schema: Arc::clone(compiled_schema),
        })
    }

    pub(crate) fn same_schema(
        set: &UncheckedPolicySet<K>,
        compiled_schema: &CompiledSchema,
    ) -> Result<(), LoadError> {
        let id = compiled_schema.schema_id();
        match set.metadata.schema_id {
            Some(s) if s == id => Ok(()),
            Some(_) => Err(LoadError::mismatch(
                "the policy set and the compiled schema were compiled from different schemas",
            )),
            None => Err(LoadError::mismatch(
                "the policy set has no schema id to match the compiled schema's",
            )),
        }
    }

    /// Decodes the compiled policy set `bytes`, verifies its programs, and checks that it was
    /// compiled for the schema of `compiled_schema` (the schema ids are equal). Fails on a compiled
    /// policy set of the other kind. The set keeps a clone of the `Arc`, not a copy of the tables,
    /// so one compiled schema, loaded once (`CompiledSchema::from_bytes(..)?.into_shared()`), is
    /// shared by many sets and threads. The set keeps no reference to `bytes`.
    pub fn from_bytes(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: &[u8],
    ) -> Result<Self, LoadError> {
        Self::build(UncheckedPolicySet::from_bytes(artifact)?, compiled_schema)
    }

    /// Same as [`PolicySet::from_bytes`], then, if `options.optimize`, applies the load-time
    /// rewrites: fused instructions in the programs and, for a full set with templates, an index of
    /// the links, with which only the links that can hold on a request are tested. The load is longer
    /// and each request is shorter. On the benchmarks (`docs/BYTECODE_DESIGN.md` §6.8), the longer
    /// load is paid back after 8 to 22 requests on `large_context` and the sets with templates, about
    /// 90 on `hotel_chains`, 230 on `doc_sharing`, and more than 1000 on sets the rewrites barely
    /// speed up.
    ///
    /// The responses are the same as after `from_bytes`: `end_to_end` and `end_to_end_t`
    /// (`cedarx/verif`) hold for both load paths.
    pub fn from_bytes_with(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: &[u8],
        options: &LoadOptions,
    ) -> Result<Self, LoadError> {
        Self::build(
            UncheckedPolicySet::from_bytes_with(artifact, options)?,
            compiled_schema,
        )
    }

    /// Same as [`PolicySet::from_bytes`] on an owned `Vec`. `from_bytes` copies the compiled policy
    /// set before decoding it and this function does not, so the peak memory of the load is lower
    /// by the size of the compiled policy set.
    pub fn from_vec(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: Vec<u8>,
    ) -> Result<Self, LoadError> {
        Self::build(UncheckedPolicySet::from_vec(artifact)?, compiled_schema)
    }

    /// Same as [`PolicySet::from_vec`], with the load-time rewrites of
    /// [`PolicySet::from_bytes_with`] if `options.optimize`.
    pub fn from_vec_with(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: Vec<u8>,
        options: &LoadOptions,
    ) -> Result<Self, LoadError> {
        Self::build(
            UncheckedPolicySet::from_vec_with(artifact, options)?,
            compiled_schema,
        )
    }

    /// Replaces the policy set with the one of `artifact`, for the same compiled schema. Typically
    /// `artifact` was written by `cedarc relink` from the current compiled policy set. `artifact`
    /// is checked as by [`PolicySet::from_bytes`]: it must be of the kind `K` and have the id of
    /// the compiled schema. The stores built for the compiled schema stay valid for the new set. On
    /// an error, the set is unchanged.
    pub fn reload(&mut self, artifact: &[u8]) -> Result<(), LoadError> {
        let set = UncheckedPolicySet::from_bytes(artifact)?;
        Self::same_schema(&set, &self.compiled_schema)?;
        self.set = set;
        Ok(())
    }

    /// Same as [`PolicySet::reload`], with the load-time rewrites of
    /// [`PolicySet::from_bytes_with`] if `options.optimize`.
    pub fn reload_with(&mut self, artifact: &[u8], options: &LoadOptions) -> Result<(), LoadError> {
        let set = UncheckedPolicySet::from_bytes_with(artifact, options)?;
        Self::same_schema(&set, &self.compiled_schema)?;
        self.set = set;
        Ok(())
    }

    /// Returns the compiled schema.
    pub fn compiled_schema(&self) -> &Arc<CompiledSchema> {
        &self.compiled_schema
    }

    /// Returns the metadata of the compiled policy set.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// Returns the id and effect of each policy of the set, indexed as in
    /// [`Response::determining`]: the static policies, then the links.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// Returns the number of policies of the set (the static policies and the links).
    pub fn len(&self) -> usize {
        self.set.policies().len()
    }

    /// Returns `true` if the set has no policies.
    pub fn is_empty(&self) -> bool {
        self.set.policies().is_empty()
    }

    /// Returns the id and effect of the policy of index `i`, the index used in
    /// [`Response::determining`] and [`Response::erroring`]: the static policies, then the links.
    /// `None` if `i` is not below [`PolicySet::len`]. The index is a position in the header of the
    /// compiled policy set. A `SlicedPolicySet` has its own indices (`SlicedPolicySet::policy`
    /// takes a position in the sliced set; `SlicedPolicySet::policy_original` and `original_index`
    /// give the position in the compiled policy set).
    pub fn get(&self, i: u32) -> Option<&PolicyInfo> {
        self.set.policies().get(i as usize)
    }

    /// Returns the templates of the set; empty for a set without templates.
    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    /// Returns the links of the set, in the order of their policy indices (the last indices of the
    /// set).
    pub fn links(&self) -> &[LinkInfo] {
        self.set.links()
    }

    fn same_store(&self, store: &Store) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(SchemaError::OtherCompiledSchema));
        }
        Ok(())
    }

    fn check(&self, store: &Store, req: &LoadedRequest) -> Result<(), AuthzError> {
        self.same_store(store)?;
        self.compiled_schema
            .check_loaded_impl(req)
            .map_err(AuthzError::Invalid)
    }

    /// The inner policy set, without the checks: an `UncheckedSession` or a
    /// call on it does not check the request.
    #[cfg(feature = "internals")]
    #[doc(hidden)]
    pub fn inner(&self) -> &UncheckedPolicySet<K> {
        &self.set
    }

    /// The inner unchecked set (crate-internal, for `MultiPolicySet`).
    #[cfg(not(feature = "internals"))]
    pub(crate) fn inner(&self) -> &UncheckedPolicySet<K> {
        &self.set
    }

    /// The compiled schema (crate-internal, for `MultiPolicySet`).
    pub(crate) fn schema(&self) -> &CompiledSchema {
        &self.compiled_schema
    }
}

#[cfg(feature = "internals")]
impl<K: Kind> PolicySet<K> {
    /// A policy set with an already-loaded compiled schema. Fails if the schema
    /// ids differ, or if the set has none.
    pub fn new(
        set: UncheckedPolicySet<K>,
        compiled_schema: &Arc<CompiledSchema>,
    ) -> Result<Self, LoadError> {
        Self::build(set, compiled_schema)
    }

    /// Checks an `UncheckedStore` against the compiled schema of the set, as [`Store::from_json`]
    /// does, and returns the checked [`Store`]: the store without its action entities, which are
    /// read from the action table of the compiled schema. The checked [`Store`] loaders load and
    /// check in one step; this function only checks.
    pub fn check_store(&self, store: UncheckedStore) -> Result<Store, SchemaError> {
        Store::check(&self.compiled_schema, store)
    }
}

impl PolicySet<kind::FullProgram> {
    /// Authorizes `req` on `store` and returns Cedar's response. This creates a new [`Session`]: a
    /// caller with several requests should keep a `Session`, which reuses its buffers.
    pub fn is_authorized(&self, store: &Store, req: &Request) -> Result<Response, AuthzError> {
        Session::new(self, store).is_authorized(req)
    }

    /// Check the request (`CompiledSchema::check_loaded`), then
    /// `UncheckedPolicySet::is_authorized`. On a request the compiled schema accepts and a store
    /// built for this schema, this has the guarantee of `UncheckedPolicySet::is_authorized`
    /// without the conformance hypothesis (`end_to_end_checked`).
    pub(crate) fn checked_is_authorized(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Response, AuthzError> {
        self.check(store, req)?;
        let mut out = Response::default();
        self.set
            .is_authorized_into_acts(vm, &store.store, req, Some(store.actions()), &mut out)?;
        Ok(out)
    }

    /// Check the request, then `UncheckedPolicySet::is_authorized_into`.
    pub(crate) fn checked_is_authorized_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.check(store, req)?;
        self.set
            .is_authorized_into_acts(vm, &store.store, req, Some(store.actions()), out)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Check the request, then `UncheckedPolicySet::is_authorized_with_entities` with the added
    /// entities checked against the compiled schema, as the store's entities were
    /// (`CompiledSchema::check_store`): an added entity that does not conform is
    /// `AuthzError::Invalid(SchemaError::Entity(uid))`. The store's entities are not checked again. The
    /// result is that of `Session::is_authorized` on a store checked from the store's entities
    /// and `added` (`end_to_end_overlay_checked` in `cedarx/verif`), except where the added entities
    /// are refused (`UncheckedPolicySet::is_authorized_with_entities`). `req` has the same
    /// contents after the call.
    #[cfg(feature = "overlay")]
    pub(crate) fn checked_is_authorized_with_entities(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &mut LoadedRequest,
        added: &[Entity],
    ) -> Result<Response, AuthzError> {
        let mut out = Response::default();
        self.checked_is_authorized_with_entities_into(vm, store, req, added, &mut out)?;
        Ok(out)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// `PolicySet::is_authorized_with_entities` writing the response into `out`.
    #[cfg(feature = "overlay")]
    pub(crate) fn checked_is_authorized_with_entities_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &mut LoadedRequest,
        added: &[Entity],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.check(store, req)?;
        self.set.overlay_into(
            vm,
            &store.store,
            req,
            added,
            Some(&self.compiled_schema),
            Some(store.actions()),
            out,
        )
    }
}

impl PolicySet<kind::DecisionProgram> {
    /// Authorizes `req` on `store` and returns Cedar's decision. This creates a new [`Session`]: a
    /// caller with several requests should keep a `Session`, which reuses its buffers.
    pub fn decide(&self, store: &Store, req: &Request) -> Result<Decision, AuthzError> {
        Session::new(self, store).decide(req)
    }

    /// Check the request, then `UncheckedPolicySet::decide`. On a request the compiled
    /// schema accepts and a store from `check_store`, the decision is Cedar's or the VM
    /// fails with `OutOfMemory` (`end_to_end_checked_decision`).
    pub(crate) fn checked_decide(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Decision, AuthzError> {
        self.check(store, req)?;
        self.set
            .decide_acts(vm, &store.store, req, Some(store.actions()))
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Check the request, then `UncheckedPolicySet::decide_with_entities` with the added
    /// entities checked against the compiled schema (`PolicySet::is_authorized_with_entities`).
    #[cfg(feature = "overlay")]
    pub(crate) fn checked_decide_with_entities(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &mut LoadedRequest,
        added: &[Entity],
    ) -> Result<Decision, AuthzError> {
        self.check(store, req)?;
        self.set.overlay_decide(
            vm,
            &store.store,
            req,
            added,
            Some(&self.compiled_schema),
            Some(store.actions()),
        )
    }
}

#[cfg(feature = "internals")]
#[doc(hidden)]
impl PolicySet<kind::FullProgram> {
    /// Check the request (`CompiledSchema::check_loaded`), then
    /// `UncheckedPolicySet::is_authorized`. On a request the compiled schema accepts and a store
    /// built for this schema, this has the guarantee of `UncheckedPolicySet::is_authorized`
    /// without the conformance hypothesis. `Session::is_authorized` is the checked entry point.
    pub fn is_authorized_loaded(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Response, AuthzError> {
        self.checked_is_authorized(vm, store, req)
    }

    /// Check the request, then `UncheckedPolicySet::is_authorized_into`.
    pub fn is_authorized_loaded_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.checked_is_authorized_into(vm, store, req, out)
    }

    /// Authorizes a loaded request as `is_authorized_loaded` does, without the request check
    /// (`CompiledSchema::check_loaded`), for benchmarks. It rejects a store of another compiled
    /// schema and runs on the store with the schema's actions. On a request that the compiled
    /// schema rejects, no theorem gives the response.
    pub fn is_authorized_loaded_unchecked(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Response, AuthzError> {
        self.same_store(store)?;
        let mut out = Response::default();
        self.set
            .is_authorized_into_acts(vm, &store.store, req, Some(store.actions()), &mut out)?;
        Ok(out)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change. The checked form of
    /// `UncheckedPolicySet::is_authorized_with_entities`.
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &mut LoadedRequest,
        added: &[Entity],
    ) -> Result<Response, AuthzError> {
        self.checked_is_authorized_with_entities(vm, store, req, added)
    }

    /// Experimental: `is_authorized_with_entities` writing the response into `out`.
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &mut LoadedRequest,
        added: &[Entity],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.checked_is_authorized_with_entities_into(vm, store, req, added, out)
    }
}

#[cfg(feature = "internals")]
#[doc(hidden)]
impl PolicySet<kind::DecisionProgram> {
    /// Check the request, then `UncheckedPolicySet::decide`. `Session::decide` is the checked
    /// entry point.
    pub fn decide_loaded(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Decision, AuthzError> {
        self.checked_decide(vm, store, req)
    }

    /// Decides a loaded request as `decide_loaded` does, without the request check, for
    /// benchmarks (as `PolicySet::is_authorized_loaded_unchecked`).
    pub fn decide_loaded_unchecked(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Decision, AuthzError> {
        self.same_store(store)?;
        self.set
            .decide_acts(vm, &store.store, req, Some(store.actions()))
    }

    /// Experimental: the checked form of `UncheckedPolicySet::decide_with_entities`.
    #[cfg(feature = "overlay")]
    pub fn decide_with_entities(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &mut LoadedRequest,
        added: &[Entity],
    ) -> Result<Decision, AuthzError> {
        self.checked_decide_with_entities(vm, store, req, added)
    }
}

/// A session for authorizing requests on one [`PolicySet`] and one [`Store`]. Each request is
/// checked against the compiled schema. The session holds a VM and the buffers of the loaded
/// request, which are reused from one request to the next; a server keeps one session per worker
/// thread.
///
/// A session on a full program has [`Session::is_authorized`], and a session on a decision
/// program has [`Session::decide`]. Calling the method of the other kind does not compile:
///
/// ```compile_fail,E0599
/// fn f(session: &mut cedarx::Session<cedarx::kind::DecisionProgram>, req: &cedarx::Request) {
///     let _ = session.is_authorized(req);
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn f(session: &mut cedarx::Session<cedarx::kind::FullProgram>, req: &cedarx::Request) {
///     let _ = session.decide(req);
/// }
/// ```
pub struct Session<'a, K: Kind = kind::FullProgram> {
    policies: &'a PolicySet<K>,
    store: &'a Store,
    vm: Vm,
    req: Option<LoadedRequest>,
}

impl<'a> Session<'a, kind::FullProgram> {
    /// Returns the ids of the determining policies of `response`, which this session produced
    /// ([`Response::determining_ids`]).
    pub fn determining_ids<'r>(&self, response: &'r Response) -> impl Iterator<Item = &'r str>
    where
        'a: 'r,
    {
        response.determining_ids(self.policies)
    }

    /// Returns the ids of the erroring policies of `response`, which this session produced
    /// ([`Response::erroring_ids`]).
    pub fn erroring_ids<'r>(
        &self,
        response: &'r Response,
    ) -> impl Iterator<Item = (&'r str, CedarError)>
    where
        'a: 'r,
    {
        response.erroring_ids(self.policies)
    }
}

impl<'a, K: Kind> Session<'a, K> {
    /// Creates a session on the policy set `policies` and the store `store`.
    pub fn new(policies: &'a PolicySet<K>, store: &'a Store) -> Self {
        Session {
            policies,
            store,
            vm: Vm::new(),
            req: None,
        }
    }

    /// Replaces the store of the session, keeping the buffers.
    pub fn set_store(&mut self, store: &'a Store) {
        self.store = store;
    }
}

impl Session<'_, kind::FullProgram> {
    /// Checks `req` against the compiled schema, runs the full program on it and the store, and
    /// returns Cedar's response.
    ///
    /// The guarantee is `end_to_end_checked` (`GUARANTEES.md`): on a request accepted by the compiled
    /// schema and a store loaded for the same schema, the response is Cedar's, or the call returns an
    /// `AuthzError`.
    pub fn is_authorized(&mut self, req: &Request) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.checked_is_authorized(&mut self.vm, store, preq)
    }

    /// Same as [`Session::is_authorized`], but writes the response into `out`. The vectors of `out`
    /// keep their capacity, so a request allocates nothing once `out` has held a response as large.
    /// On an error, `out` is unspecified (but valid).
    pub fn is_authorized_into(
        &mut self,
        req: &Request,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.checked_is_authorized_into(&mut self.vm, store, preq, out)
    }

    /// Loads the protobuf `Request` message `bytes` (a `cedar_policy::Request` encoded with
    /// `Protobuf::encode`), then authorizes it as [`Session::is_authorized`] does. A message that does
    /// not have a principal, an action and a resource, that repeats a field or a context key, or that
    /// has an expression that is not a value is rejected with `AuthzError::Protobuf`. The overlay
    /// variants (`*_with_entities`) have no protobuf form.
    ///
    /// The guarantee is `end_to_end_checked_preq` and `end_to_end_proto_checked_preq`
    /// (`GUARANTEES.md`): the request is the one `Cedarx.Proto.request` decodes from the bytes
    /// (`ProtoRequest.load_request_correct`), and the response is Cedar's on it, or the call returns
    /// an `AuthzError`.
    pub fn is_authorized_protobuf(&mut self, bytes: &[u8]) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        policies.checked_is_authorized(&mut self.vm, store, preq)
    }

    /// Same as [`Session::is_authorized_protobuf`], but writes the response into `out`, as
    /// [`Session::is_authorized_into`] does.
    pub fn is_authorized_protobuf_into(
        &mut self,
        bytes: &[u8],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        policies.checked_is_authorized_into(&mut self.vm, store, preq, out)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Authorizes `req` as [`Session::is_authorized`] does, with the entities `added` on top of the
    /// store for this call only. The added entities are checked against the compiled schema; one that
    /// does not conform gives `AuthzError::Invalid(SchemaError::Entity(uid))`. The store's entities
    /// are not checked again.
    ///
    /// The call fails with `AuthzError::Entities` on more than 16 added entities, a UID given twice or
    /// the UID of an entity of the store, more than 16 parents or 64 ancestors for one entity, parents
    /// given to a UID the store names only as an ancestor, an added entity with an added entity (or
    /// itself) among its parents, and a set with templates. An empty `added` is
    /// [`Session::is_authorized`].
    ///
    /// The guarantee is `end_to_end_overlay_checked` (`cedarx/verif`): except where the call fails as
    /// above, the response is that of `Session::is_authorized` on a store checked from the store's
    /// entities and `added` (`docs/ENTITY_OVERLAY_DESIGN.md`).
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities(
        &mut self,
        req: &Request,
        added: &[Entity],
    ) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = pack_slot(&mut self.req, req)?;
        policies.checked_is_authorized_with_entities(&mut self.vm, store, preq, added)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Same as [`Session::is_authorized_with_entities`], but writes the response into `out`, as
    /// [`Session::is_authorized_into`] does.
    #[cfg(feature = "overlay")]
    pub fn is_authorized_with_entities_into(
        &mut self,
        req: &Request,
        added: &[Entity],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = pack_slot(&mut self.req, req)?;
        policies.checked_is_authorized_with_entities_into(&mut self.vm, store, preq, added, out)
    }
}

impl Session<'_, kind::DecisionProgram> {
    /// Checks `req` against the compiled schema, runs the decision program on it and the store, and
    /// returns Cedar's decision.
    ///
    /// The guarantee is `end_to_end_checked_decision` (`GUARANTEES.md`): on a request accepted by
    /// the compiled schema and a store loaded for the same schema, the decision is Cedar's, or the
    /// call returns an `AuthzError`, and the VM fails only with `OutOfMemory`.
    pub fn decide(&mut self, req: &Request) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.checked_decide(&mut self.vm, store, preq)
    }

    /// Loads the protobuf `Request` message `bytes`, then decides it as [`Session::decide`] does. The
    /// messages rejected with `AuthzError::Protobuf` are those of [`Session::is_authorized_protobuf`].
    ///
    /// The guarantee is `end_to_end_checked_decision_preq` and
    /// `end_to_end_proto_checked_decision_preq` (`GUARANTEES.md`).
    pub fn decide_protobuf(&mut self, bytes: &[u8]) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        policies.checked_decide(&mut self.vm, store, preq)
    }

    /// Experimental: the overlay API (`*_with_entities`) may change.
    ///
    /// Decides `req` as [`Session::decide`] does, with the entities `added` on top of the store for
    /// this call only. The checks of the added entities, the failures and the guarantee are those of
    /// [`Session::is_authorized_with_entities`].
    #[cfg(feature = "overlay")]
    pub fn decide_with_entities(
        &mut self,
        req: &Request,
        added: &[Entity],
    ) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = pack_slot(&mut self.req, req)?;
        policies.checked_decide_with_entities(&mut self.vm, store, preq, added)
    }
}
