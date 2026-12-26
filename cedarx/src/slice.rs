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
//! A host that always serves one principal, action or resource names it in a [`SliceWith`] and
//! loads the compiled policy set with [`SlicedPolicySet::from_bytes`]. The set keeps only the code
//! that can run for those UIDs (`cedarx_kernel::slice_program`), so it holds fewer instructions and
//! policies in memory. It answers only requests whose fixed variables are those UIDs: any other
//! request is `AuthzError::InvalidForSlice`, before the program runs.
//!
//! The policy indices of a response are those of the sliced set;
//! [`SlicedPolicySet::original_index`] maps one back to the header of the compiled policy set. A
//! set with templates is loaded unfiltered, with the same check of the requests.
//! `PolicySet::from_bytes` and its tests do not depend on this module.
//!
//! The loaders keep nothing of the bytes of the compiled policy set: `from_bytes` copies the slice
//! once to give the kernel's decoder the `&Vec<u8>` it takes, and `from_vec` hands it the `Vec`
//! without a copy.
//!
//! A compiled policy set of kind decision is sliced by [`SlicedDecisionSet`]: `slice_program` runs
//! on the decision program with a one-byte effects vector (the decision is one result slot), the
//! policy table is left as it is, and `decide` runs the sliced program at the fuel of the compiled
//! policy set (`exec_prog_f`) and reads result slot 0. If no permit survives, the sliced program
//! never writes the slot and `decide` returns `Deny` without running it. A set with templates is
//! loaded unfiltered.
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

use crate::arena::{LayoutError, pack_uid};
use crate::authz::{
    AuthzError, Decision, LinkInfo, Metadata, PolicyInfo, PolicySet, Response, Store, TemplateInfo,
    UncheckedPolicySet, kind, pack_slot,
};
use crate::request::LoadedRequest;
use crate::schema::CompiledSchema;
use crate::store::{Acts, Hinted, UncheckedStore, with_actions};
use crate::value::{EntityUid, Request};
use crate::vm::{Vm, VmFailure, vars};
use crate::wire::{LoadError, cepa_error};

/// A request variable that a set can be sliced by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceVar {
    /// The principal.
    Principal,
    /// The action.
    Action,
    /// The resource.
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
    /// Creates a `SliceWith` that fixes no variable. Loading a set with it fails with
    /// `SlicingError::Empty`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Fixes the principal to `uid`.
    pub fn principal(mut self, uid: EntityUid) -> Self {
        self.principal = Some(uid);
        self
    }

    /// Fixes the action to `uid`.
    pub fn action(mut self, uid: EntityUid) -> Self {
        self.action = Some(uid);
        self
    }

    /// Fixes the resource to `uid`.
    pub fn resource(mut self, uid: EntityUid) -> Self {
        self.resource = Some(uid);
        self
    }

    /// Makes the load report the ids of the policies it drops ([`SliceReport::dropped_ids`]). Off by
    /// default: without it, the load frees the ids as it drops the policies.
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
    fn pack(&self) -> Result<LoadedRequest, LayoutError> {
        let other = || EntityUid::parse_type("X", "");
        LoadedRequest::new(&Request {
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
/// The ancestors of a variable are the transitive closure of the parents of the entity. An empty
/// list states that the entity has no ancestors, so there is no conversion from [`SliceWith`]. A
/// set sliced with a `SliceWithHierarchy` authorizes a request only if the store holds exactly
/// these ancestors for the fixed entity (an entity absent from the store has none); otherwise the
/// request fails with `AuthzError::InvalidHierarchyForSlice`. Repeated ancestors count once.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SliceWithHierarchy {
    principal: Option<(EntityUid, BTreeSet<EntityUid>)>,
    action: Option<(EntityUid, BTreeSet<EntityUid>)>,
    resource: Option<(EntityUid, BTreeSet<EntityUid>)>,
    dropped_ids: bool,
}

impl SliceWithHierarchy {
    /// Creates a `SliceWithHierarchy` that fixes no variable. Loading a set with it fails with
    /// `SlicingError::Empty`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Fixes the principal to `uid`, with the ancestors `ancestors`.
    pub fn principal(
        mut self,
        uid: EntityUid,
        ancestors: impl IntoIterator<Item = EntityUid>,
    ) -> Self {
        self.principal = Some((uid, ancestors.into_iter().collect()));
        self
    }

    /// Fixes the action to `uid`, with the ancestors `ancestors`.
    pub fn action(
        mut self,
        uid: EntityUid,
        ancestors: impl IntoIterator<Item = EntityUid>,
    ) -> Self {
        self.action = Some((uid, ancestors.into_iter().collect()));
        self
    }

    /// Fixes the resource to `uid`, with the ancestors `ancestors`.
    pub fn resource(
        mut self,
        uid: EntityUid,
        ancestors: impl IntoIterator<Item = EntityUid>,
    ) -> Self {
        self.resource = Some((uid, ancestors.into_iter().collect()));
        self
    }

    /// Fixes the principal to `uid`, with the ancestors that `store` holds for it
    /// ([`Store::ancestors`]). This is `principal(uid, store.ancestors(&uid))`. The set is then valid
    /// for a store with the same hierarchy, which [`SlicedPolicySet::check_store`] checks.
    pub fn principal_from_store(self, store: &Store, uid: EntityUid) -> Self {
        let ancestors = store.ancestors(&uid);
        self.principal(uid, ancestors)
    }

    /// Same as [`SliceWithHierarchy::principal_from_store`], for the action.
    pub fn action_from_store(self, store: &Store, uid: EntityUid) -> Self {
        let ancestors = store.ancestors(&uid);
        self.action(uid, ancestors)
    }

    /// Same as [`SliceWithHierarchy::principal_from_store`], for the resource.
    pub fn resource_from_store(self, store: &Store, uid: EntityUid) -> Self {
        let ancestors = store.ancestors(&uid);
        self.resource(uid, ancestors)
    }

    /// Makes the load report the ids of the policies it drops, as
    /// [`SliceWith::report_dropped_ids`] does.
    pub fn report_dropped_ids(mut self) -> Self {
        self.dropped_ids = true;
        self
    }

    /// Returns the fixed UIDs, without the ancestors.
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
    fn pack(&self) -> Result<(LoadedRequest, Pin), LayoutError> {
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
    /// The ancestors of the fixed entities. With them, the load removes the `in` tests that the
    /// ancestors decide, and the set authorizes a request only if the store holds exactly these
    /// ancestors for the fixed entities. Its UIDs must be those of the [`SliceWith`] given with it,
    /// else the load fails with `SlicingError::HierarchyMismatch`.
    pub hierarchy: Option<SliceWithHierarchy>,
}

/// Experimental. The errors of loading a sliced set.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SlicingError {
    /// The compiled policy set was rejected: it is not a compiled policy set, it is a compiled
    /// policy set of kind decision, or its schema id is not the id of the compiled schema.
    Load(LoadError),
    /// The `SliceWith` or `SliceWithHierarchy` fixes no variable.
    Empty,
    /// A fixed UID or an ancestor cannot be laid out in the memory of the VM.
    Layout(LayoutError),
    /// The kernel rejected the program.
    Kernel(SliceError),
    /// `SliceOptions::hierarchy` fixes other UIDs than the `SliceWith` it was given with.
    HierarchyMismatch,
}

impl fmt::Display for SlicingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SlicingError::Load(e) => write!(f, "{e}"),
            SlicingError::Empty => f.write_str("no variable to slice by"),
            SlicingError::Layout(e) => write!(f, "{e}"),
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

/// What the load of a sliced set kept and dropped. The counts are always filled, and
/// `dropped_ids` only if requested with `report_dropped_ids` on the [`SliceWith`] or
/// [`SliceWithHierarchy`].
///
/// For a decision set ([`SlicedDecisionSet`]), the policy table is not filtered, so `kept` is
/// `artifact_policies` and `dropped` is 0; the program is sliced, and `ops` is below
/// `artifact_ops`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceReport {
    /// The number of entries of the policy table of the compiled policy set: the static policies,
    /// then the links.
    pub artifact_policies: usize,
    /// The number of entries of the policy table of the set (its `len()`).
    pub kept: usize,
    /// `artifact_policies - kept`.
    pub dropped: usize,
    /// The ids of the dropped policies, in the order of the header of the compiled policy set.
    /// `Some` only if requested, `None` otherwise.
    pub dropped_ids: Option<Vec<String>>,
    /// The instruction count of the program of the compiled policy set. It is the fuel of every
    /// run.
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
    /// The loaded request that holds the fixed UIDs and, with `hier`, their ancestors.
    fixed: LoadedRequest,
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
        let fixed = with.pack().map_err(SlicingError::Layout)?;
        Ok(Fixed {
            with: with.clone(),
            hier: None,
            fix: with.fix(),
            fixed,
            pin: Pin::default(),
        })
    }

    fn hier(with: &SliceWithHierarchy) -> Result<Self, SlicingError> {
        let (fixed, pin) = with.pack().map_err(SlicingError::Layout)?;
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
    /// `slice_hier_matches` on the index of `store`. With `Some(ks)` (a checked store, which need
    /// not hold the schema's actions), `checked_hier_matches`: the pins of a variable that is an
    /// action of the schema are compared with its ancestors in the schema instead of the store's.
    fn check(
        &self,
        store: &UncheckedStore,
        req: &LoadedRequest,
        ks: Option<&cedarx_kernel::KSchema>,
    ) -> Result<(), AuthzError> {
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
        let r = match ks {
            Some(ks) => cedarx_kernel::checked_hier_matches(
                ks,
                store.index(),
                &self.fixed.arena.data,
                &self.pin,
                &req.arena.data,
                &vars(req),
                &self.fix,
            ),
            None => cedarx_kernel::slice_hier_matches(
                store.index(),
                &self.fixed.arena.data,
                &self.pin,
                &req.arena.data,
                &vars(req),
                &self.fix,
            ),
        };
        match r {
            0 => Ok(()),
            1 => Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Principal)),
            2 => Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Action)),
            _ => Err(AuthzError::InvalidHierarchyForSlice(SliceVar::Resource)),
        }
    }
}

/// The bytes of the compiled policy set `load_core` decodes.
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
    /// The instruction count of the program of the compiled policy set.
    fuel: usize,
    /// For each policy of `set`, its position in the header of the compiled policy set. `None` if
    /// the policy table is not filtered: the set has templates, or the kind is the decision kind.
    keep: Option<Box<[u32]>>,
    /// Decision kind only: no permit survived the slice, so the sliced program never writes
    /// result slot 0.
    never_allows: bool,
    report: SliceReport,
}

/// Decode `bytes`, slice the program for the fixed request of `fx`, and build the set.
///
/// Full kind: `slice_program` gets the effects of the compiled policy set, and the policy table
/// keeps the policies of `keep`. Decision kind: it gets a one-byte effects vector (the decision is
/// one result slot), and the ids and effects of the table are left as they are. A set with
/// templates is not sliced. `fuel` is the instruction count of the compiled policy set in all
/// cases.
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
            cedarx_kernel::decode_policy_set(&b.to_vec()).map_err(cepa_error)?,
            b,
        ),
        Input::Owned(v) => (
            cedarx_kernel::decode_policy_set(v).map_err(cepa_error)?,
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
/// The program kept is `sp.prog` of `CedarxProofs.SliceEnd.end_to_end_sliced` (`cedarx/verif`),
/// fused if `optims`, with `fuel` the instruction count of the program of the compiled policy set;
/// the effects, the ids and `keep` are those `slice_program` returned. This link and the check of
/// the request before each run are stated here, not proved: this crate is not translated.
#[derive(Clone, Debug)]
pub struct UncheckedSlicedPolicySet {
    set: UncheckedPolicySet<kind::FullProgram>,
    /// The instruction count of the program of the compiled policy set, the fuel of every run.
    fuel: usize,
    /// For each policy of `set`, its position in the header of the compiled policy set. `None` if
    /// the set was loaded unfiltered (it has templates).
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

    /// Experimental. `from_bytes` on an owned `Vec`: the compiled policy set is not copied, so the
    /// peak of the load is lower by its size.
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

    /// The position in the header of the compiled policy set of policy `i` of this set. Panics if
    /// `i` is not below `self.len()`. A set with templates is not filtered: the position is `i`.
    pub fn original_index(&self, i: u32) -> u32 {
        match &self.keep {
            Some(k) => k[i as usize],
            None => i,
        }
    }

    /// The metadata of the compiled policy set.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// The policies kept, then the links.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// The policy at position `i` of the sliced set, the index of `Response::determining`. It is
    /// not a position in the header of the compiled policy set: `original_index` maps it back.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    /// `(original_index(i), policy(i))`: the position of the compiled policy set of the policy and
    /// its id and effect. Panics if `i` is not below `self.len()`.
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

    /// The instruction count of the program of the compiled policy set.
    pub fn fuel(&self) -> usize {
        self.fuel
    }

    /// Check that `store` has the ancestors the set was sliced by, as the check of a request
    /// does (`AuthzError::InvalidHierarchyForSlice`), without a request: the fixed UIDs are
    /// compared with themselves. `Ok` for a set built from a `SliceWith`. A host can call it
    /// once on the first store it builds. A later change of the hierarchy in the store is not
    /// seen until the next call, or the next request.
    pub fn check_store(&self, store: &UncheckedStore) -> Result<(), AuthzError> {
        self.fx.check(store, &self.fx.fixed, None)
    }

    /// `UncheckedSlicedPolicySet::check_store`, with `Some(ks)` for a checked store
    /// (`Fixed::check`).
    pub(crate) fn check_store_ks(
        &self,
        store: &UncheckedStore,
        ks: Option<&cedarx_kernel::KSchema>,
    ) -> Result<(), AuthzError> {
        self.fx.check(store, &self.fx.fixed, ks)
    }

    /// Experimental. Check that the request's fixed variables are the set's (and, with a
    /// hierarchy, that the store holds their ancestors), then run the sliced program: `UncheckedPolicySet::is_authorized` on it.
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

    /// `UncheckedSlicedPolicySet::is_authorized` writing the response into `out`.
    pub fn is_authorized_into(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.is_authorized_into_acts(vm, store, req, None, out)
    }

    /// `UncheckedSlicedPolicySet::is_authorized_into`, with `Some(acts)` on the store with the
    /// schema's actions: the run of a checked [`Store`].
    pub(crate) fn is_authorized_into_acts(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        acts: Option<Acts<'_>>,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.fx.check(store, req, acts.map(|a| a.ks))?;
        let mut permits = std::mem::take(&mut out.determining);
        let mut forbids = std::mem::take(&mut vm.spare);
        let set = &self.set;
        let allow = if set.hinted(store) {
            sliced_hinted(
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
                cedarx_kernel::is_authorized_f(
                    set.prog(),
                    self.fuel,
                    set.klinks(),
                    set.kindex(),
                    set.effects(),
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

/// `is_authorized_f` on `store` with the hints of `vm`, out of line as the hinted path of
/// `UncheckedPolicySet`. The memos of `turbo-memo` are not used on a sliced set.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn sliced_hinted(
    s: &UncheckedSlicedPolicySet,
    vm: &mut Vm,
    store: &UncheckedStore,
    req: &LoadedRequest,
    acts: Option<Acts<'_>>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, crate::program::CedarError)>,
) -> Result<bool, VmFailure> {
    with_actions!(
        acts,
        store.entries() as u32,
        &Hinted {
            store,
            hints: &vm.hints,
        },
        |e| cedarx_kernel::is_authorized_f(
            s.set.prog(),
            s.fuel,
            s.set.klinks(),
            s.set.kindex(),
            s.set.effects(),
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

/// Experimental. A [`PolicySet`] sliced to fixed request variables, for the full program. The set
/// keeps only what can run for the UIDs of a [`SliceWith`]. It authorizes a request whose fixed
/// variables are those UIDs with the response of the unsliced set, but with the policy indices of
/// the sliced set ([`SlicedPolicySet::original_index`] maps them to the positions in the compiled
/// policy set). It rejects any other request with `AuthzError::InvalidForSlice`. See
/// `docs/SLICING_DESIGN.md`.
///
/// The guarantee is `CedarxProofs.SliceEnd.end_to_end_sliced` (`cedarx/verif`), about the sliced
/// program. That this type runs the program of the theorem, and the check of the request before
/// each run, are not proved.
#[derive(Clone, Debug)]
pub struct SlicedPolicySet {
    set: UncheckedSlicedPolicySet,
    compiled_schema: Arc<CompiledSchema>,
}

impl SlicedPolicySet {
    /// Experimental. Loads `artifact` as [`PolicySet::from_bytes`] does, and keeps only what can run
    /// for the UIDs of `with`. [`SliceOptions`] sets the load-time rewrites and the ancestors.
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

    /// Experimental. Same as [`SlicedPolicySet::from_bytes`] on an owned `Vec`, without the copy of
    /// the compiled policy set.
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

    /// Returns the UIDs the set was sliced by.
    pub fn slice_with(&self) -> &SliceWith {
        self.set.slice_with()
    }

    /// Returns the ancestors the set was sliced by, if it was built with a
    /// [`SliceWithHierarchy`].
    pub fn slice_with_hierarchy(&self) -> Option<&SliceWithHierarchy> {
        self.set.slice_with_hierarchy()
    }

    /// Returns the position in the header of the compiled policy set of policy `i` of this set.
    /// Panics if `i` is not below [`SlicedPolicySet::len`].
    pub fn original_index(&self, i: u32) -> u32 {
        self.set.original_index(i)
    }

    /// Returns the compiled schema.
    pub fn compiled_schema(&self) -> &Arc<CompiledSchema> {
        &self.compiled_schema
    }

    /// Returns the metadata of the compiled policy set.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// Returns the id and effect of each policy kept, then of the links.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// Returns the policy at position `i` of the sliced set, the index used in
    /// [`Response::determining`]. It is not a position in the header of the compiled policy set
    /// (unlike [`PolicySet::get`]): [`SlicedPolicySet::original_index`] maps it back.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    /// Returns `(original_index(i), policy(i))`. Panics if `i` is not below [`SlicedPolicySet::len`].
    pub fn policy_original(&self, i: u32) -> (u32, &PolicyInfo) {
        self.set.policy_original(i)
    }

    /// Returns what the load kept and dropped.
    pub fn report(&self) -> &SliceReport {
        self.set.report()
    }

    /// Returns the number of policies kept.
    pub fn len(&self) -> usize {
        self.set.len()
    }

    /// Returns `true` if the set kept no policies.
    pub fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    /// Returns the templates of the set.
    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    /// Returns the links of the set.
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
    fn check(&self, store: &Store, req: &LoadedRequest) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.compiled_schema
            .check_loaded_impl(req)
            .map_err(AuthzError::Invalid)
    }

    /// Checks that `store` was built for the compiled schema of the set (else
    /// `AuthzError::Invalid(SchemaError::OtherCompiledSchema)`), and that it holds the ancestors the
    /// set was sliced by (else `AuthzError::InvalidHierarchyForSlice`, the error a request would
    /// get). Returns `Ok` for a set built from a `SliceWith`, which does not depend on the
    /// hierarchy. A host can call it once on the first store it builds.
    pub fn check_store(&self, store: &Store) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.set
            .check_store_ks(&store.store, Some(store.actions().ks))
    }

    /// Experimental. Checks `req` against the compiled schema, checks that its fixed variables are
    /// those of the set (else `AuthzError::InvalidForSlice`) and, for a set with a hierarchy, that
    /// the store holds the fixed ancestors (else `AuthzError::InvalidHierarchyForSlice`), then runs
    /// the sliced program and returns Cedar's response.
    pub fn is_authorized(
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

    /// Same as [`SlicedPolicySet::is_authorized`], but writes the response into `out`.
    pub fn is_authorized_into(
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
}

/// Experimental. A session for authorizing requests on one [`SlicedPolicySet`] and one store,
/// as [`Session`](crate::Session) does for a [`PolicySet`].
pub struct SlicedSession<'a> {
    policies: &'a SlicedPolicySet,
    store: &'a Store,
    vm: Vm,
    req: Option<LoadedRequest>,
}

impl<'a> SlicedSession<'a> {
    /// Creates a session on `policies` and `store`.
    pub fn new(policies: &'a SlicedPolicySet, store: &'a Store) -> Self {
        SlicedSession {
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

    /// Authorizes `req` as [`SlicedPolicySet::is_authorized`] does and returns Cedar's response.
    pub fn is_authorized(&mut self, req: &Request) -> Result<Response, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.is_authorized(&mut self.vm, store, preq)
    }

    /// Same as [`SlicedSession::is_authorized`], but writes the response into `out`.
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
/// The program kept is `sp.prog` of `CedarxProofs.SliceDecision.end_to_end_sliced_decision`
/// (`cedarx/verif`), fused if `optims`. `slice_program` ran with a one-byte effects vector, and the
/// ids and effects of the policy table are those of the compiled policy set: `policies()` lists
/// every policy of the compiled policy set, not the ones that survive. The fuel of a run is the
/// instruction count of the program of the compiled policy set. A set with templates is not sliced
/// and runs as `UncheckedPolicySet::decide`. The theorem ends at `exec_prog_f` on the sliced
/// program; the read of result slot 0, the shortcut for a program that cannot write it (`keep`
/// empty), and the check of the request before each run are stated here, not proved: this crate is
/// not translated.
#[derive(Clone, Debug)]
pub struct UncheckedSlicedDecisionSet {
    set: UncheckedPolicySet<kind::DecisionProgram>,
    /// The instruction count of the program of the compiled policy set, the fuel of every run.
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

    /// Experimental. `from_bytes` on an owned `Vec`: the compiled policy set is not copied, so the
    /// peak of the load is lower by its size.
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

    /// The metadata of the compiled policy set.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// Every policy of the compiled policy set, then the links. The table is not filtered.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// The policy at position `i` of the table of the compiled policy set.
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

    /// The instruction count of the program of the compiled policy set.
    pub fn fuel(&self) -> usize {
        self.fuel
    }

    /// As `UncheckedSlicedPolicySet::check_store`.
    pub fn check_store(&self, store: &UncheckedStore) -> Result<(), AuthzError> {
        self.fx.check(store, &self.fx.fixed, None)
    }

    /// `UncheckedSlicedDecisionSet::check_store`, with `Some(ks)` for a checked store.
    pub(crate) fn check_store_ks(
        &self,
        store: &UncheckedStore,
        ks: Option<&cedarx_kernel::KSchema>,
    ) -> Result<(), AuthzError> {
        self.fx.check(store, &self.fx.fixed, ks)
    }

    /// Experimental. Check that the request's fixed variables are the set's (and, with a
    /// hierarchy, that the store holds their ancestors), then decide on the sliced program.
    /// A request that fails the check does not touch `vm`. The decision is that of
    /// `UncheckedPolicySet::<kind::DecisionProgram>::decide` on the unsliced compiled policy set.
    pub fn decide(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
    ) -> Result<Decision, AuthzError> {
        self.decide_acts(vm, store, req, None)
    }

    /// `UncheckedSlicedDecisionSet::decide`, with `Some(acts)` on the store with the schema's
    /// actions: the run of a checked [`Store`].
    pub(crate) fn decide_acts(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        acts: Option<Acts<'_>>,
    ) -> Result<Decision, AuthzError> {
        self.fx.check(store, req, acts.map(|a| a.ks))?;
        if self.never_allows {
            return Ok(Decision::Deny);
        }
        if !self.set.templates().is_empty() {
            return self.set.decide_acts(vm, store, req, acts);
        }
        if self.set.hinted(store) {
            sliced_decision_hinted(self, vm, store, req, acts)
        } else {
            with_actions!(acts, store.entries() as u32, store, |e| {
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
                    e,
                    &mut vm.res,
                )
            })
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
    req: &LoadedRequest,
    acts: Option<Acts<'_>>,
) -> Result<(), VmFailure> {
    with_actions!(
        acts,
        store.entries() as u32,
        &Hinted {
            store,
            hints: &vm.hints,
        },
        |e| cedarx_kernel::exec_prog_f(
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
            e,
            &mut vm.res,
        )
    )
}

/// Experimental. A [`PolicySet`]`<kind::DecisionProgram>` sliced to fixed request variables.
/// The set keeps only what can run for the UIDs of a [`SliceWith`]. It decides a request whose
/// fixed variables are those UIDs as the unsliced set does, and rejects any other request with
/// `AuthzError::InvalidForSlice`. [`SlicedDecisionSet::policies`] lists every policy of the
/// compiled policy set.
///
/// The guarantee is `CedarxProofs.SliceDecision.end_to_end_sliced_decision` (`cedarx/verif`),
/// about the sliced program. That this type runs the program of the theorem, and the check of the
/// request before each run, are not proved.
#[derive(Clone, Debug)]
pub struct SlicedDecisionSet {
    set: UncheckedSlicedDecisionSet,
    compiled_schema: Arc<CompiledSchema>,
}

impl SlicedDecisionSet {
    /// Experimental. Loads `artifact` as [`PolicySet::from_bytes`] does, and keeps only what can run
    /// for the UIDs of `with`. [`SliceOptions`] sets the load-time rewrites and the ancestors.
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

    /// Experimental. Same as [`SlicedDecisionSet::from_bytes`] on an owned `Vec`, without the copy
    /// of the compiled policy set.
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

    /// Returns the UIDs the set was sliced by.
    pub fn slice_with(&self) -> &SliceWith {
        self.set.slice_with()
    }

    /// Returns the ancestors the set was sliced by, if it was built with a
    /// [`SliceWithHierarchy`].
    pub fn slice_with_hierarchy(&self) -> Option<&SliceWithHierarchy> {
        self.set.slice_with_hierarchy()
    }

    /// Returns what the load kept and dropped.
    pub fn report(&self) -> &SliceReport {
        self.set.report()
    }

    /// Returns the compiled schema.
    pub fn compiled_schema(&self) -> &Arc<CompiledSchema> {
        &self.compiled_schema
    }

    /// Returns the metadata of the compiled policy set.
    pub fn metadata(&self) -> &Metadata {
        self.set.metadata()
    }

    /// Returns the id and effect of every policy of the compiled policy set, then of the links. The
    /// table is not filtered.
    pub fn policies(&self) -> &[PolicyInfo] {
        self.set.policies()
    }

    /// Returns the policy at position `i` of the table of the compiled policy set.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.set.policy(i)
    }

    /// Returns the number of policies of the compiled policy set.
    pub fn len(&self) -> usize {
        self.set.len()
    }

    /// Returns `true` if the compiled policy set has no policies.
    pub fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    /// Returns the templates of the set.
    pub fn templates(&self) -> &[TemplateInfo] {
        self.set.templates()
    }

    /// Returns the links of the set.
    pub fn links(&self) -> &[LinkInfo] {
        self.set.links()
    }

    /// The inner set, without the checks.
    #[cfg(feature = "internals")]
    #[doc(hidden)]
    pub fn inner(&self) -> &UncheckedSlicedDecisionSet {
        &self.set
    }

    fn check(&self, store: &Store, req: &LoadedRequest) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.compiled_schema
            .check_loaded_impl(req)
            .map_err(AuthzError::Invalid)
    }

    /// Same as [`SlicedPolicySet::check_store`].
    pub fn check_store(&self, store: &Store) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(
                crate::schema::SchemaError::OtherCompiledSchema,
            ));
        }
        self.set
            .check_store_ks(&store.store, Some(store.actions().ks))
    }

    /// Experimental. Checks `req` against the compiled schema, checks that its fixed variables are
    /// those of the set (else `AuthzError::InvalidForSlice`) and, for a set with a hierarchy, that
    /// the store holds the fixed ancestors (else `AuthzError::InvalidHierarchyForSlice`), then runs
    /// the sliced program and returns Cedar's decision.
    pub fn decide(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Decision, AuthzError> {
        self.check(store, req)?;
        self.set
            .decide_acts(vm, &store.store, req, Some(store.actions()))
    }
}

/// Experimental. A session for deciding requests on one [`SlicedDecisionSet`] and one store, as
/// [`Session`](crate::Session) does for a [`PolicySet`].
pub struct SlicedDecisionSession<'a> {
    policies: &'a SlicedDecisionSet,
    store: &'a Store,
    vm: Vm,
    req: Option<LoadedRequest>,
}

impl<'a> SlicedDecisionSession<'a> {
    /// Creates a session on `policies` and `store`.
    pub fn new(policies: &'a SlicedDecisionSet, store: &'a Store) -> Self {
        SlicedDecisionSession {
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

    /// Decides `req` as [`SlicedDecisionSet::decide`] does and returns Cedar's decision.
    pub fn decide(&mut self, req: &Request) -> Result<Decision, AuthzError> {
        let (policies, store) = (self.policies, self.store);
        let preq = &*pack_slot(&mut self.req, req)?;
        policies.decide(&mut self.vm, store, preq)
    }
}
