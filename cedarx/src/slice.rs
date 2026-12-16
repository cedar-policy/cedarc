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

//! Experimental, feature `slicing`: a policy set sliced to fixed request variables
//! (`docs/SLICING_DESIGN.md`). The names and the behavior may change.
//!
//! A host that always serves one principal, action or resource names it in a [`SliceWith`]
//! and loads the artifact with [`SlicedPolicySet::from_bytes`]. The set keeps only the code
//! that can run for those UIDs (`cedarx_kernel::slice_program`), so it holds fewer
//! instructions and policies in memory. It answers only requests whose fixed variables are
//! those UIDs: any other request is `AuthzError::InvalidForSlice`, before the program runs.
//!
//! The policy indices of a response are those of the sliced set; [`SlicedPolicySet::original_index`]
//! maps one back to the artifact's header. A set with templates is loaded unfiltered, with
//! the same check of the requests. `PolicySet::from_bytes` and its tests do not depend on
//! this module.
//!
//! The loaders keep nothing of the artifact bytes: `from_bytes` copies the slice once to give the
//! kernel's decoder the `&Vec<u8>` it takes, and `from_vec` hands it the `Vec` without a copy.
//!
//! A decision artifact is sliced by [`SlicedDecisionSet`]: `slice_program` runs on the decision
//! program with a one-byte effects vector (the decision is one result slot), the policy table is
//! left as it is, and `decide` runs the sliced program at the artifact's fuel (`exec_prog_f`)
//! and reads result slot 0. If no permit survives, the sliced program never writes the slot and
//! `decide` returns `Deny` without running it. A set with templates is loaded unfiltered.
//!
//! A [`SliceWithHierarchy`] also gives the ancestors of each fixed entity (its transitive
//! closure). The set then drops the `principal in G`, `action in G` and `resource in G` tests
//! that the closure decides, and a request is answered only if the store holds exactly that
//! closure for each fixed entity: `slice_matches` first (`AuthzError::InvalidForSlice`), then
//! `slice_hier_matches` on the store's index (`AuthzError::InvalidHierarchyForSlice`). A set
//! built from a [`SliceWith`] keeps every `in` test and never runs the second check.

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;

use cedarx_kernel::{Pin, SliceError, SliceFix, Sliced};

use crate::authz::kind::Kind;

use crate::arena::{PackError, pack_uid};
use crate::authz::{
    AuthzError, Decision, LinkInfo, Metadata, PolicyInfo, PolicySet, Response, Store, TemplateInfo,
    UncheckedPolicySet, kind, pack_slot,
};
use crate::request::PackedRequest;
use crate::schema::CompiledSchema;
use crate::store::{Hinted, UncheckedStore};
use crate::value::{EntityUid, Request};
use crate::vm::{Vm, VmFailure, vars};
use crate::wire::{LoadError, artifact_error};

/// A request variable that a set can be sliced by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceVar {
    Principal,
    Action,
    Resource,
}

impl fmt::Display for SliceVar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            SliceVar::Principal => "principal",
            SliceVar::Action => "action",
            SliceVar::Resource => "resource",
        })
    }
}

/// Experimental. The UIDs to slice a policy set by: any of the principal, the action and the
/// resource, at least one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SliceWith {
    principal: Option<EntityUid>,
    action: Option<EntityUid>,
    resource: Option<EntityUid>,
    dropped_ids: bool,
}

impl SliceWith {
    /// No variable fixed. Loading with it is `SlicingError::Empty`.
    pub fn new() -> Self {
        Self::default()
    }

    pub fn principal(mut self, uid: EntityUid) -> Self {
        self.principal = Some(uid);
        self
    }

    pub fn action(mut self, uid: EntityUid) -> Self {
        self.action = Some(uid);
        self
    }

    pub fn resource(mut self, uid: EntityUid) -> Self {
        self.resource = Some(uid);
        self
    }

    /// Ask the load for the ids of the policies it drops (`SliceReport::dropped_ids`). Off by
    /// default: the ids are strings that the load would otherwise free as it drops the policies.
    pub fn report_dropped_ids(mut self) -> Self {
        self.dropped_ids = true;
        self
    }

    fn fix(&self) -> SliceFix {
        SliceFix {
            principal: self.principal.is_some(),
            action: self.action.is_some(),
            resource: self.resource.is_some(),
        }
    }

    /// The request that holds the fixed UIDs. A variable that is not fixed gets a placeholder
    /// that the kernel does not read.
    fn pack(&self) -> Result<PackedRequest, PackError> {
        let other = || EntityUid::parse_type("X", "");
        PackedRequest::new(&Request {
            principal: self.principal.clone().unwrap_or_else(other),
            action: self.action.clone().unwrap_or_else(other),
            resource: self.resource.clone().unwrap_or_else(other),
            context: Default::default(),
        })
    }
}

/// Experimental. The UIDs to slice a policy set by, with the ancestors of each: any of the
/// principal, the action and the resource, at least one.
///
/// The ancestors of a variable are the transitive closure of the entity's parents, without its
/// descendants. An empty list is a claim that the entity has no ancestors, so there is no
/// conversion from [`SliceWith`]. A set sliced by it answers a request only if the store holds
/// exactly these ancestors for the fixed entity (an entity absent from the store has none);
/// otherwise the request is `AuthzError::InvalidHierarchyForSlice`. Repeated ancestors count once.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SliceWithHierarchy {
    principal: Option<(EntityUid, BTreeSet<EntityUid>)>,
    action: Option<(EntityUid, BTreeSet<EntityUid>)>,
    resource: Option<(EntityUid, BTreeSet<EntityUid>)>,
    dropped_ids: bool,
}

impl SliceWithHierarchy {
    /// No variable fixed. Loading with it is `SlicingError::Empty`.
    pub fn new() -> Self {
        Self::default()
    }

    pub fn principal(
        mut self,
        uid: EntityUid,
        ancestors: impl IntoIterator<Item = EntityUid>,
    ) -> Self {
        self.principal = Some((uid, ancestors.into_iter().collect()));
        self
    }

    pub fn action(
        mut self,
        uid: EntityUid,
        ancestors: impl IntoIterator<Item = EntityUid>,
    ) -> Self {
        self.action = Some((uid, ancestors.into_iter().collect()));
        self
    }

    pub fn resource(
        mut self,
        uid: EntityUid,
        ancestors: impl IntoIterator<Item = EntityUid>,
    ) -> Self {
        self.resource = Some((uid, ancestors.into_iter().collect()));
        self
    }

    /// Fix the principal to `uid`, with the ancestors the store holds for it
    /// (`Store::ancestors`). Equal to `principal(uid, store.ancestors(&uid)?)`; the error is that of `Store::ancestors`. The set is then
    /// valid for a store with the same hierarchy; `SlicedPolicySet::check_store` tests that.
    pub fn principal_from_store(self, store: &Store, uid: EntityUid) -> Result<Self, PackError> {
        let ancestors = store.ancestors(&uid)?;
        Ok(self.principal(uid, ancestors))
    }

    /// As [`SliceWithHierarchy::principal_from_store`], for the action.
    pub fn action_from_store(self, store: &Store, uid: EntityUid) -> Result<Self, PackError> {
        let ancestors = store.ancestors(&uid)?;
        Ok(self.action(uid, ancestors))
    }

    /// As [`SliceWithHierarchy::principal_from_store`], for the resource.
    pub fn resource_from_store(self, store: &Store, uid: EntityUid) -> Result<Self, PackError> {
        let ancestors = store.ancestors(&uid)?;
        Ok(self.resource(uid, ancestors))
    }

    /// Ask the load for the ids of the policies it drops (`SliceReport::dropped_ids`). Off by
    /// default; see [`SliceWith::report_dropped_ids`].
    pub fn report_dropped_ids(mut self) -> Self {
        self.dropped_ids = true;
        self
    }

    /// The fixed UIDs, without the ancestors.
    pub fn uids(&self) -> SliceWith {
        SliceWith {
            principal: self.principal.as_ref().map(|(u, _)| u.clone()),
            action: self.action.as_ref().map(|(u, _)| u.clone()),
            resource: self.resource.as_ref().map(|(u, _)| u.clone()),
            dropped_ids: self.dropped_ids,
        }
    }

    /// The request that holds the fixed UIDs, then the ancestors of each fixed variable; the
    /// pin lists their addresses.
    fn pack(&self) -> Result<(PackedRequest, Pin), PackError> {
        let mut fixed = self.uids().pack()?;
        let mut pin = Pin {
            hier: true,
            ..Pin::default()
        };
        let lists = [
            (&self.principal, &mut pin.principal),
            (&self.action, &mut pin.action),
            (&self.resource, &mut pin.resource),
        ];
        let mut bytes = (Vec::new(), Vec::new());
        for (var, list) in lists {
            if let Some((_, ancestors)) = var {
                for a in ancestors {
                    a.fill_bytes(&mut bytes);
                    list.push(pack_uid(&mut fixed.arena, &bytes)?);
                }
            }
        }
        Ok((fixed, pin))
    }
}

/// Experimental. How a sliced set is loaded.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SliceOptions {
    /// Apply the load-time rewrites of [`crate::LoadOptions::optimize`] to the sliced program.
    pub optimize: bool,
    /// The ancestors of the fixed entities. The set then drops the `in` tests they decide, and
    /// answers a request only if the store holds exactly these ancestors for the fixed
    /// entities. Its UIDs must be those of the [`SliceWith`] given with it, else the load is
    /// `SlicingError::HierarchyMismatch`.
    pub hierarchy: Option<SliceWithHierarchy>,
}

/// Experimental. Why a sliced set could not be built.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SlicingError {
    /// The artifact was refused: not an artifact, a decision artifact, or a schema id that is
    /// not the compiled schema's.
    Load(LoadError),
    /// The `SliceWith` or `SliceWithHierarchy` fixes no variable.
    Empty,
    /// A fixed UID or an ancestor does not pack.
    Pack(PackError),
    /// The kernel refused the program.
    Kernel(SliceError),
    /// `SliceOptions::hierarchy` fixes other UIDs than the `SliceWith` it was given with.
    HierarchyMismatch,
}

impl fmt::Display for SlicingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SlicingError::Load(e) => write!(f, "{e}"),
            SlicingError::Empty => f.write_str("no variable to slice by"),
            SlicingError::Pack(e) => write!(f, "{e}"),
            SlicingError::Kernel(e) => write!(f, "slicing failed: {e:?}"),
            SlicingError::HierarchyMismatch => {
                f.write_str("the hierarchy fixes other UIDs than the SliceWith")
            }
        }
    }
}

impl std::error::Error for SlicingError {}

impl From<LoadError> for SlicingError {
    fn from(e: LoadError) -> Self {
        SlicingError::Load(e)
    }
}

/// What a load of a sliced set dropped. Counts are always filled; `dropped_ids` only if the
/// [`SliceWith`] or [`SliceWithHierarchy`] asked for it (`report_dropped_ids`).
///
/// For a decision set (`SlicedDecisionSet`) the policy table is not filtered, so `kept` is
/// `artifact_policies` and `dropped` is 0; the program is sliced, and `ops` is below
/// `artifact_ops`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceReport {
    /// The entries of the artifact's policy table: the static policies, then the links.
    pub artifact_policies: usize,
    /// The entries of the set's policy table: `len()`.
    pub kept: usize,
    /// `artifact_policies - kept`.
    pub dropped: usize,
    /// The ids of the dropped policies, in the artifact's header order. `Some` only if the
    /// load was asked for them. `None` otherwise.
    pub dropped_ids: Option<Vec<String>>,
    /// The instruction count of the artifact's program. It is the fuel of every run.
    pub artifact_ops: usize,
    /// The instruction count of the program the set keeps (after the load-time rewrites, which
    /// do not change the count).
    pub ops: usize,
    /// False for a set with templates, which is loaded unfiltered: `dropped` is 0 and
    /// `ops == artifact_ops`.
    pub filtered: bool,
}

/// The fixed request of a sliced set and what `check` needs to compare a request with it.
#[derive(Clone, Debug)]
struct Fixed {
    with: SliceWith,
    /// The ancestors the set was sliced by, `None` for a set built from a `SliceWith`.
    hier: Option<SliceWithHierarchy>,
    fix: SliceFix,
    /// The packed request that holds the fixed UIDs and, with `hier`, their ancestors.
    fixed: PackedRequest,
    /// The addresses in `fixed` of the ancestors. Read by `check` only if `hier` is `Some`.
    pin: Pin,
}

impl Fixed {
    fn new(with: &SliceWith, options: &SliceOptions) -> Result<Self, SlicingError> {
        let Some(h) = &options.hierarchy else {
            return Self::plain(with);
        };
        let u = h.uids();
        if (&u.principal, &u.action, &u.resource) != (&with.principal, &with.action, &with.resource)
        {
            return Err(SlicingError::HierarchyMismatch);
        }
        let mut fx = Self::hier(h)?;
        fx.with.dropped_ids |= with.dropped_ids;
        Ok(fx)
    }

    fn plain(with: &SliceWith) -> Result<Self, SlicingError> {
        let fixed = with.pack().map_err(SlicingError::Pack)?;
        Ok(Fixed {
            with: with.clone(),
            hier: None,
            fix: with.fix(),
            fixed,
            pin: Pin::default(),
        })
    }

    fn hier(with: &SliceWithHierarchy) -> Result<Self, SlicingError> {
        let (fixed, pin) = with.pack().map_err(SlicingError::Pack)?;
        let uids = with.uids();
        Ok(Fixed {
            fix: uids.fix(),
            with: uids,
            hier: Some(with.clone()),
            fixed,
            pin,
        })
    }

    /// `slice_matches` on the request, then, for a set built with a `SliceWithHierarchy`,
    /// `slice_hier_matches` on the index of `store`.
    fn check(&self, store: &UncheckedStore, req: &PackedRequest) -> Result<(), AuthzError> {
        let r = cedarx_kernel::slice_matches(
            &self.fixed.arena.data,
            &vars(&self.fixed),
            &req.arena.data,
            &vars(req),
            &self.fix,
        );
        match r {
            0 => Ok(()),
            1 => Err(AuthzError::InvalidForSlice(SliceVar::Principal)),
            2 => Err(AuthzError::InvalidForSlice(SliceVar::Action)),
            _ => Err(AuthzError::InvalidForSlice(SliceVar::Resource)),
        }?;
        if self.hier.is_none() {
            return Ok(());
        }
        let r = cedarx_kernel::slice_hier_matches(
            store.index(),
            &self.fixed.arena.data,
            &self.pin,
            &req.arena.data,
            &vars(req),
            &self.fix,
        );
        match r {
            0 => Ok(()),
            1 => Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Principal)),
            2 => Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Action)),
            _ => Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource)),
        }
    }
}

/// The artifact bytes `load_core` decodes.
#[derive(Clone, Copy)]
enum Input<'a> {
    /// A slice: the decoder takes a `&Vec<u8>`, so it is copied once.
    Borrowed(&'a [u8]),
    /// A `Vec` that the caller owns: no copy.
    Owned(&'a Vec<u8>),
}

/// The result of `load_core`.
struct Loaded<K: Kind> {
    set: UncheckedPolicySet<K>,
    /// The instruction count of the artifact's program.
    fuel: usize,
    /// For each policy of `set`, its position in the artifact's header. `None` if the policy
    /// table is not filtered: the set has templates, or the kind is the decision kind.
    keep: Option<Box<[u32]>>,
    /// Decision kind only: no permit survived the slice, so the sliced program never writes
    /// result slot 0.
    never_allows: bool,
    report: SliceReport,
}

/// Decode `bytes`, slice the program for the fixed request of `fx`, and build the set.
///
/// Full kind: `slice_program` gets the artifact's effects, and the policy table keeps the
/// policies of `keep`. Decision kind: it gets a one-byte effects vector (the decision is one
/// result slot), and the ids and effects of the table are left as they are. A set with
/// templates is not sliced. `fuel` is the artifact's instruction count in all cases.
fn load_core<K: Kind>(
    input: Input<'_>,
    fx: &Fixed,
    optims: bool,
) -> Result<Loaded<K>, SlicingError> {
    let fix = fx.fix;
    if !(fix.principal || fix.action || fix.resource) {
        return Err(SlicingError::Empty);
    }
    let decision = K::CODE == cedarx_kernel::KIND_DECISION;
    // a borrowed slice is copied for the decoder and the copy is dropped at the end of the
    // statement, before the slice and `finish` allocate
    let (mut table, bytes) = match input {
        Input::Borrowed(b) => (
            cedarx_kernel::decode_policy_set(&b.to_vec()).map_err(artifact_error)?,
            b,
        ),
        Input::Owned(v) => (
            cedarx_kernel::decode_policy_set(v).map_err(artifact_error)?,
            &v[..],
        ),
    };
    UncheckedPolicySet::<K>::check_kind(&table, bytes)?;
    let fuel = table.prog.ops.len();
    let artifact_policies = table.ids.len();
    let mut keep = None;
    let mut never_allows = false;
    let mut dropped_ids = fx.with.dropped_ids.then(Vec::new);
    let filtered = table.links.templates.is_empty();
    if filtered {
        let prog = std::mem::replace(&mut table.prog, crate::authz::placeholder());
        let one = vec![0u8];
        let effects = if decision { &one } else { &table.effects };
        let Sliced {
            prog,
            effects,
            keep: kept,
        } = cedarx_kernel::slice_program(
            prog,
            effects,
            &fx.fixed.arena.data,
            &vars(&fx.fixed),
            &fx.pin,
            &fix,
        )
        .map_err(SlicingError::Kernel)?;
        if decision {
            never_allows = kept.is_empty();
        } else {
            if let Some(out) = &mut dropped_ids {
                let mut is_kept = vec![false; table.ids.len()];
                for &k in &kept {
                    is_kept[k as usize] = true;
                }
                for (id, _) in table.ids.iter().zip(&is_kept).filter(|(_, k)| !**k) {
                    let id = String::from_utf8(id.clone())
                        .map_err(|_| LoadError::decode(0, "string is not UTF-8"))?;
                    out.push(id);
                }
            }
            let mut ids = Vec::with_capacity(kept.len());
            for &k in &kept {
                ids.push(std::mem::take(&mut table.ids[k as usize]));
            }
            table.ids = ids;
            table.effects = effects;
            keep = Some(kept.into_boxed_slice());
        }
        table.prog = prog;
    }
    let set = UncheckedPolicySet::<K>::finish(table, bytes, optims)?;
    let kept = set.policies().len();
    let report = SliceReport {
        artifact_policies,
        kept,
        dropped: artifact_policies - kept,
        dropped_ids,
        artifact_ops: fuel,
        ops: set.program().ops.len(),
        filtered,
    };
    Ok(Loaded {
        set,
        fuel,
        keep,
        never_allows,
        report,
    })
}

/// Without the schema check: the sliced set under the `internals` feature, and the part of
/// [`SlicedPolicySet`] that runs requests.
///
/// The program kept is `sp.prog` of `KernelProofs.SliceEnd.end_to_end_sliced` (`cedarx/verif`),
/// fused if `optims`, with `fuel` the instruction count of the artifact's program; the
/// effects, the ids and `keep` are those `slice_program` returned. This link and the
/// check of the request before each run are stated here, not proved: this crate is not
/// translated.
#[derive(Clone, Debug)]
pub struct UncheckedSlicedPolicySet {
    set: UncheckedPolicySet<kind::FullProgram>,
    /// The instruction count of the artifact's program, the fuel of every run.
    fuel: usize,
    /// For each policy of `set`, its position in the artifact's header. `None` if the set was
    /// loaded unfiltered (it has templates).
    keep: Option<Box<[u32]>>,
    fx: Fixed,
    report: SliceReport,
}

impl UncheckedSlicedPolicySet {
    /// Experimental. Decode `bytes`, keep what can run for the UIDs of `with`, and check the
    /// program. With `options.hierarchy`, also drop the `in` tests that the ancestors decide
    /// (`AuthzError::InvalidHierarchyForSlice` for a store that disagrees). With
    /// `options.optimize`, apply the load-time rewrites of `LoadOptions` to the sliced program.
    /// The set keeps nothing of `bytes`; this copies them once (`from_vec` does not).
    pub fn from_bytes(
        bytes: &[u8],
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::load(
            Input::Borrowed(bytes),
            Fixed::new(with, options)?,
            options.optimize,
        )
    }

    /// Experimental. `from_bytes` on an owned `Vec`: the artifact is not copied, so the peak of
    /// the load is lower by its size.
    pub fn from_vec(
        bytes: Vec<u8>,
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::load(
            Input::Owned(&bytes),
            Fixed::new(with, options)?,
            options.optimize,
        )
    }

    fn load(bytes: Input<'_>, fx: Fixed, optims: bool) -> Result<Self, SlicingError> {
        let Loaded {
            set,
            fuel,
            keep,
            report,
            ..
        } = load_core::<kind::FullProgram>(bytes, &fx, optims)?;
        Ok(UncheckedSlicedPolicySet {
            set,
            fuel,
            keep,
            fx,
            report,
        })
    }

    /// The UIDs the set was sliced by.
    pub fn slice_with(&self) -> &SliceWith {
        &self.fx.with
    }

    /// The ancestors the set was sliced by, if it was built with a `SliceWithHierarchy`.
    pub fn slice_with_hierarchy(&self) -> Option<&SliceWithHierarchy> {
        self.fx.hier.as_ref()
    }

    /// What the load kept and dropped.
    pub fn report(&self) -> &SliceReport {
        &self.report
    }

    /// The position in the artifact's header of policy `i` of this set. Panics if `i` is not
    /// below `self.len()`. A set with templates is not filtered: the position is `i`.
    pub fn original_index(&self, i: u32) -> u32 {
        match &self.keep {
            Some(k) => k[i as usize],
            None => i,
        }
    }

    /// The metadata of the artifact.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// The policies kept, then the links.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// The policy at position `i` of the sliced set, the index of `Response::determining`. It is
    /// not a position in the artifact's header: `original_index` maps it back.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    /// `(original_index(i), policy(i))`: the artifact's position of the policy and its id and
    /// effect. Panics if `i` is not below `self.len()`.
    pub fn policy_original(&self, i: u32) -> (u32, &PolicyInfo) {
        (self.original_index(i), self.policy(i))
    }

    pub fn len(&self) -> usize {
        self.set.policies().len()
    }

    pub fn is_empty(&self) -> bool {
        self.set.policies().is_empty()
    }

    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    pub fn links(&self) -> &[LinkInfo] {
        self.set.links()
    }

    /// The inner set, whose program is the sliced one. Running it directly skips the check of
    /// the request and uses the program's own length as the fuel.
    pub fn inner(&self) -> &UncheckedPolicySet<kind::FullProgram> {
        &self.set
    }

    /// The instruction count of the artifact's program.
    pub fn fuel(&self) -> usize {
        self.fuel
    }

    /// Check that `store` has the ancestors the set was sliced by, as the check of a request
    /// does (`AuthzError::InvalidHierarchyForSlice`), without a request: the fixed UIDs are
    /// compared with themselves. `Ok` for a set built from a `SliceWith`. A host can call it
    /// once on the first store it builds. A later change of the hierarchy in the store is not
    /// seen until the next call, or the next request.
    pub fn check_store(&self, store: &UncheckedStore) -> Result<(), AuthzError> {
        self.fx.check(store, &self.fx.fixed)
    }

    /// Experimental. Check that the request's fixed variables are the set's (and, with a
    /// hierarchy, that the store holds their ancestors), then run the sliced program: `UncheckedPolicySet::is_authorized` on it.
    pub fn is_authorized(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &PackedRequest,
    ) -> Result<Response, AuthzError> {
        let mut out = Response::default();
        self.is_authorized_into(vm, store, req, &mut out)?;
        Ok(out)
    }

    /// `UncheckedSlicedPolicySet::is_authorized` writing the response into `out`.
    pub fn is_authorized_into(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &PackedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.fx.check(store, req)?;
        let mut permits = std::mem::take(&mut out.determining);
        let mut forbids = std::mem::take(&mut vm.spare);
        let set = &self.set;
        let allow = if set.hinted(store) {
            sliced_hinted(
                self,
                vm,
                store,
                req,
                &mut permits,
                &mut forbids,
                &mut out.erroring,
            )
        } else {
            cedarx_kernel::is_authorized_f(
                set.prog(),
                self.fuel,
                set.klinks(),
                set.kindex(),
                set.effects(),
                &store.arena.data,
                &req.arena.data,
                &vars(req),
                store,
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

/// `is_authorized_f` on `store` with the hints of `vm`, out of line as the hinted path of
/// `UncheckedPolicySet`. The memos of `turbo-memo` are not used on a sliced set.
#[inline(never)]
fn sliced_hinted(
    s: &UncheckedSlicedPolicySet,
    vm: &mut Vm,
    store: &UncheckedStore,
    req: &PackedRequest,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, crate::program::CedarError)>,
) -> Result<bool, VmFailure> {
    cedarx_kernel::is_authorized_f(
        s.set.prog(),
        s.fuel,
        s.set.klinks(),
        s.set.kindex(),
        s.set.effects(),
        &store.arena.data,
        &req.arena.data,
        &vars(req),
        &Hinted {
            store,
            hints: &vm.hints,
        },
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
}

/// Experimental. A checked policy set sliced to fixed request variables, on the full program:
/// [`PolicySet`] with the UIDs of a [`SliceWith`] fixed. It answers a request whose fixed
/// variables are those UIDs as the unsliced set does, with the policy indices of the sliced
/// set (`SlicedPolicySet::original_index` gives the artifact's), and refuses any other
/// request with `AuthzError::InvalidForSlice`. See `docs/SLICING_DESIGN.md`.
#[derive(Clone, Debug)]
pub struct SlicedPolicySet {
    set: UncheckedSlicedPolicySet,
    compiled_schema: Arc<CompiledSchema>,
}

impl SlicedPolicySet {
    /// Experimental. As [`PolicySet::from_bytes_with`], keeping what can run for the UIDs of
    /// `with`; see [`SliceOptions`] for the load-time rewrites and the ancestors.
    pub fn from_bytes(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: &[u8],
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::build(
            UncheckedSlicedPolicySet::from_bytes(artifact, with, options)?,
            compiled_schema,
        )
    }

    /// Experimental. `from_bytes` on an owned `Vec`, without the copy of the artifact. The set
    /// keeps nothing of the bytes.
    pub fn from_vec(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: Vec<u8>,
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::build(
            UncheckedSlicedPolicySet::from_vec(artifact, with, options)?,
            compiled_schema,
        )
    }

    fn build(
        set: UncheckedSlicedPolicySet,
        compiled_schema: &Arc<CompiledSchema>,
    ) -> Result<Self, SlicingError> {
        PolicySet::<kind::FullProgram>::same_schema(&set.set, compiled_schema)?;
        Ok(SlicedPolicySet {
            set,
            compiled_schema: Arc::clone(compiled_schema),
        })
    }

    pub fn slice_with(&self) -> &SliceWith {
        self.set.slice_with()
    }

    /// The ancestors the set was sliced by, if it was built with a `SliceWithHierarchy`.
    pub fn slice_with_hierarchy(&self) -> Option<&SliceWithHierarchy> {
        self.set.slice_with_hierarchy()
    }

    /// The position in the artifact's header of policy `i` of this set. Panics if `i` is not below
    /// the number of policies of the sliced set.
    pub fn original_index(&self, i: u32) -> u32 {
        self.set.original_index(i)
    }

    pub fn compiled_schema(&self) -> &Arc<CompiledSchema> {
        &self.compiled_schema
    }

    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// The policy at position `i` of the sliced set, the index of `Response::determining`. It
    /// is not a position in the artifact's header (unlike `PolicySet::policy`):
    /// `original_index` maps it back.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    /// `(original_index(i), policy(i))`. Panics if `i` is not below `self.len()`.
    pub fn policy_original(&self, i: u32) -> (u32, &PolicyInfo) {
        self.set.policy_original(i)
    }

    /// What the load kept and dropped.
    pub fn report(&self) -> &SliceReport {
        self.set.report()
    }

    /// The number of policies kept.
    pub fn len(&self) -> usize {
        self.set.len()
    }

    pub fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    pub fn links(&self) -> &[LinkInfo] {
        self.set.links()
    }

    /// The inner set, without the checks.
    #[cfg(feature = "internals")]
    #[doc(hidden)]
    pub fn inner(&self) -> &UncheckedSlicedPolicySet {
        &self.set
    }

    /// The schema check of `PolicySet::is_authorized`. The check of the fixed variables and of
    /// their ancestors is that of `UncheckedSlicedPolicySet::is_authorized`.
    fn check(&self, store: &Store, req: &PackedRequest) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.compiled_schema
            .check_packed_impl(req)
            .map_err(AuthzError::Invalid)
    }

    /// Check that `store` was built for the set's compiled schema
    /// (`AuthzError::Invalid(SchemaError::OtherCompiledSchema)`), then that it holds the
    /// ancestors the set was sliced by (`AuthzError::InvalidHierarchyForSlice`, the error a
    /// request gets), without a request. `Ok` for a set built from a `SliceWith`, which does not
    /// read the hierarchy. A host can call it once on the first store it builds. This is a
    /// different method from `PolicySet::check_store`, which converts an `UncheckedStore`.
    pub fn check_store(&self, store: &Store) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.set.check_store(&store.store)
    }

    /// Experimental. Check the request against the compiled schema, then that its fixed variables
    /// are the set's (`AuthzError::InvalidForSlice`), then, for a set with a hierarchy, that the store
    /// holds the pinned ancestors (`AuthzError::InvalidHierarchyForSlice`), then run the sliced program.
    pub fn is_authorized(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &PackedRequest,
    ) -> Result<Response, AuthzError> {
        self.check(store, req)?;
        self.set.is_authorized(vm, &store.store, req)
    }

    /// `SlicedPolicySet::is_authorized` writing the response into `out`.
    pub fn is_authorized_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &PackedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.check(store, req)?;
        self.set.is_authorized_into(vm, &store.store, req, out)
    }
}

/// Experimental. A [`Session`](crate::Session) on a [`SlicedPolicySet`] and a store.
pub struct SlicedSession<'a> {
    policies: &'a SlicedPolicySet,
    store: &'a Store,
    vm: Vm,
    req: Option<PackedRequest>,
}

impl<'a> SlicedSession<'a> {
    pub fn new(policies: &'a SlicedPolicySet, store: &'a Store) -> Self {
        SlicedSession {
            policies,
            store,
            vm: Vm::new(),
            req: None,
        }
    }

    /// Use another store, keeping the buffers.
    pub fn set_store(&mut self, store: &'a Store) {
        self.store = store;
    }

    /// Pack the request, then [`SlicedPolicySet::is_authorized`].
    pub fn is_authorized(&mut self, req: &Request) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.is_authorized(&mut self.vm, store, preq)
    }

    /// [`SlicedSession::is_authorized`] writing the response into `out`.
    pub fn is_authorized_into(
        &mut self,
        req: &Request,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.is_authorized_into(&mut self.vm, store, preq, out)
    }
}

/// Without the schema check: a decision program sliced to fixed request variables, the part of
/// [`SlicedDecisionSet`] that runs requests.
///
/// The program kept is `sp.prog` of `KernelProofs.SliceDecision.end_to_end_sliced_decision`
/// (`cedarx/verif`), fused if `optims`. `slice_program` ran with a one-byte effects vector, and
/// the ids and effects of the policy table are those of the artifact: `policies()` lists every
/// policy of the artifact, not the ones that survive. The fuel of a run is the instruction count
/// of the artifact's program. A set with templates is not sliced and runs as
/// `UncheckedPolicySet::decide`. The theorem ends at `exec_prog_f` on the sliced program; the
/// read of result slot 0, the shortcut for a program that cannot write it (`keep` empty), and
/// the check of the request before each run are stated here, not proved: this crate is not
/// translated.
#[derive(Clone, Debug)]
pub struct UncheckedSlicedDecisionSet {
    set: UncheckedPolicySet<kind::DecisionProgram>,
    /// The instruction count of the artifact's program, the fuel of every run.
    fuel: usize,
    /// No permit survived the slice. The sliced program never writes result slot 0, so every
    /// request that passes the check is a deny.
    never_allows: bool,
    fx: Fixed,
    report: SliceReport,
}

impl UncheckedSlicedDecisionSet {
    /// Experimental. Decode `bytes`, keep what can run for the UIDs of `with`, and check the
    /// program. With `options.hierarchy`, also drop the `in` tests that the ancestors decide
    /// (`AuthzError::InvalidHierarchyForSlice` for a store that disagrees). With
    /// `options.optimize`, apply the load-time rewrites of `LoadOptions` to the sliced program.
    /// The set keeps nothing of `bytes`; this copies them once (`from_vec` does not).
    pub fn from_bytes(
        bytes: &[u8],
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::load(
            Input::Borrowed(bytes),
            Fixed::new(with, options)?,
            options.optimize,
        )
    }

    /// Experimental. `from_bytes` on an owned `Vec`: the artifact is not copied, so the peak of
    /// the load is lower by its size.
    pub fn from_vec(
        bytes: Vec<u8>,
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::load(
            Input::Owned(&bytes),
            Fixed::new(with, options)?,
            options.optimize,
        )
    }

    fn load(bytes: Input<'_>, fx: Fixed, optims: bool) -> Result<Self, SlicingError> {
        let Loaded {
            set,
            fuel,
            never_allows,
            report,
            ..
        } = load_core::<kind::DecisionProgram>(bytes, &fx, optims)?;
        Ok(UncheckedSlicedDecisionSet {
            set,
            fuel,
            never_allows,
            fx,
            report,
        })
    }

    /// The UIDs the set was sliced by.
    pub fn slice_with(&self) -> &SliceWith {
        &self.fx.with
    }

    /// The ancestors the set was sliced by, if it was built with a `SliceWithHierarchy`.
    pub fn slice_with_hierarchy(&self) -> Option<&SliceWithHierarchy> {
        self.fx.hier.as_ref()
    }

    /// What the load kept and dropped. The policy table is not filtered: `dropped` is 0.
    pub fn report(&self) -> &SliceReport {
        &self.report
    }

    /// The metadata of the artifact.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// Every policy of the artifact, then the links. The table is not filtered.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// The policy at position `i` of the artifact's table.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    pub fn len(&self) -> usize {
        self.set.policies().len()
    }

    pub fn is_empty(&self) -> bool {
        self.set.policies().is_empty()
    }

    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    pub fn links(&self) -> &[LinkInfo] {
        self.set.links()
    }

    /// The inner set, whose program is the sliced one. Running it directly skips the check of
    /// the request and uses the program's own length as the fuel.
    pub fn inner(&self) -> &UncheckedPolicySet<kind::DecisionProgram> {
        &self.set
    }

    /// The instruction count of the artifact's program.
    pub fn fuel(&self) -> usize {
        self.fuel
    }

    /// As `UncheckedSlicedPolicySet::check_store`.
    pub fn check_store(&self, store: &UncheckedStore) -> Result<(), AuthzError> {
        self.fx.check(store, &self.fx.fixed)
    }

    /// Experimental. Check that the request's fixed variables are the set's (and, with a
    /// hierarchy, that the store holds their ancestors), then decide on the sliced program.
    /// A request that fails the check does not touch `vm`. The decision is that of
    /// `UncheckedPolicySet::<kind::DecisionProgram>::decide` on the unsliced artifact.
    pub fn decide(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &PackedRequest,
    ) -> Result<Decision, AuthzError> {
        self.fx.check(store, req)?;
        if self.never_allows {
            return Ok(Decision::Deny);
        }
        if !self.set.templates().is_empty() {
            return self.set.decide(vm, store, req);
        }
        if self.set.hinted(store) {
            sliced_decision_hinted(self, vm, store, req)
        } else {
            cedarx_kernel::exec_prog_f(
                self.set.prog(),
                self.fuel,
                1,
                &store.arena.data,
                &req.arena.data,
                &mut vm.work,
                &mut vm.stack,
                &mut vm.refs,
                &mut vm.fields,
                &vars(req),
                store,
                &mut vm.res,
            )
        }
        .map_err(AuthzError::Vm)?;
        Ok(if vm.res[0] == 1 {
            Decision::Allow
        } else {
            Decision::Deny
        })
    }
}

/// `exec_prog_f` on `store` with the hints of `vm`, out of line as the hinted path of
/// `UncheckedPolicySet::decide`. The memos of `turbo-memo` are not used on a sliced set.
#[inline(never)]
fn sliced_decision_hinted(
    s: &UncheckedSlicedDecisionSet,
    vm: &mut Vm,
    store: &UncheckedStore,
    req: &PackedRequest,
) -> Result<(), VmFailure> {
    cedarx_kernel::exec_prog_f(
        s.set.prog(),
        s.fuel,
        1,
        &store.arena.data,
        &req.arena.data,
        &mut vm.work,
        &mut vm.stack,
        &mut vm.refs,
        &mut vm.fields,
        &vars(req),
        &Hinted {
            store,
            hints: &vm.hints,
        },
        &mut vm.res,
    )
}

/// Experimental. A checked decision policy set sliced to fixed request variables:
/// [`PolicySet`]`<kind::DecisionProgram>` with the UIDs of a [`SliceWith`] fixed. It answers a request
/// whose fixed variables are those UIDs as the unsliced decision set does, and refuses any other
/// request with `AuthzError::InvalidForSlice`. `policies()` lists every policy of the artifact.
#[derive(Clone, Debug)]
pub struct SlicedDecisionSet {
    set: UncheckedSlicedDecisionSet,
    compiled_schema: Arc<CompiledSchema>,
}

impl SlicedDecisionSet {
    /// Experimental. As [`PolicySet::from_bytes_with`], keeping what can run for the UIDs of
    /// `with`; see [`SliceOptions`] for the load-time rewrites and the ancestors.
    pub fn from_bytes(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: &[u8],
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::build(
            UncheckedSlicedDecisionSet::from_bytes(artifact, with, options)?,
            compiled_schema,
        )
    }

    /// Experimental. `from_bytes` on an owned `Vec`, without the copy of the artifact. The set
    /// keeps nothing of the bytes.
    pub fn from_vec(
        compiled_schema: &Arc<CompiledSchema>,
        artifact: Vec<u8>,
        with: &SliceWith,
        options: &SliceOptions,
    ) -> Result<Self, SlicingError> {
        Self::build(
            UncheckedSlicedDecisionSet::from_vec(artifact, with, options)?,
            compiled_schema,
        )
    }

    fn build(
        set: UncheckedSlicedDecisionSet,
        compiled_schema: &Arc<CompiledSchema>,
    ) -> Result<Self, SlicingError> {
        PolicySet::<kind::DecisionProgram>::same_schema(&set.set, compiled_schema)?;
        Ok(SlicedDecisionSet {
            set,
            compiled_schema: Arc::clone(compiled_schema),
        })
    }

    pub fn slice_with(&self) -> &SliceWith {
        self.set.slice_with()
    }

    /// The ancestors the set was sliced by, if it was built with a `SliceWithHierarchy`.
    pub fn slice_with_hierarchy(&self) -> Option<&SliceWithHierarchy> {
        self.set.slice_with_hierarchy()
    }

    /// What the load kept and dropped.
    pub fn report(&self) -> &SliceReport {
        self.set.report()
    }

    pub fn compiled_schema(&self) -> &Arc<CompiledSchema> {
        &self.compiled_schema
    }

    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// Every policy of the artifact, then the links. The table is not filtered.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    pub fn len(&self) -> usize {
        self.set.len()
    }

    pub fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    pub fn links(&self) -> &[LinkInfo] {
        self.set.links()
    }

    /// The inner set, without the checks.
    #[cfg(feature = "internals")]
    #[doc(hidden)]
    pub fn inner(&self) -> &UncheckedSlicedDecisionSet {
        &self.set
    }

    fn check(&self, store: &Store, req: &PackedRequest) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.compiled_schema
            .check_packed_impl(req)
            .map_err(AuthzError::Invalid)
    }

    /// As `SlicedPolicySet::check_store`.
    pub fn check_store(&self, store: &Store) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.set.check_store(&store.store)
    }

    /// Experimental. Check the request against the compiled schema, then that its fixed
    /// variables are the set's (`AuthzError::InvalidForSlice`), then, for a set with a hierarchy,
    /// that the store holds the pinned ancestors (`AuthzError::InvalidHierarchyForSlice`), then
    /// decide on the sliced program.
    pub fn decide(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &PackedRequest,
    ) -> Result<Decision, AuthzError> {
        self.check(store, req)?;
        self.set.decide(vm, &store.store, req)
    }
}

/// Experimental. A [`Session`](crate::Session) on a [`SlicedDecisionSet`] and a store.
pub struct SlicedDecisionSession<'a> {
    policies: &'a SlicedDecisionSet,
    store: &'a Store,
    vm: Vm,
    req: Option<PackedRequest>,
}

impl<'a> SlicedDecisionSession<'a> {
    pub fn new(policies: &'a SlicedDecisionSet, store: &'a Store) -> Self {
        SlicedDecisionSession {
            policies,
            store,
            vm: Vm::new(),
            req: None,
        }
    }

    /// Use another store, keeping the buffers.
    pub fn set_store(&mut self, store: &'a Store) {
        self.store = store;
    }

    /// Pack the request, then [`SlicedDecisionSet::decide`].
    pub fn decide(&mut self, req: &Request) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.decide(&mut self.vm, store, preq)
    }
}
