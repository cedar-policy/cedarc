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

//! Several full policy sets of one schema, run as one: Cedar's response on the
//! union of their policies (`docs/MULTI_POLICY_SET.md` §4).

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use std::collections::HashMap;

use cedarx_kernel::schema::SCHEMA_ID_LEN;
use cedarx_kernel::{KLinkIndex, KLinks, Program};

use crate::authz::{
    AuthzError, Decision, HINTED_MIN, PolicyInfo, Response, Store, UncheckedPolicySet, pack_slot,
    pack_slot_protobuf,
};
use crate::program::CedarError;
use crate::request::LoadedRequest;
use crate::schema::{CompiledSchema, SchemaError};
#[cfg(feature = "turbo-memo")]
use crate::store::Memoized;
use crate::store::{Acts, Hinted, UncheckedStore, with_actions};
use crate::value::Request;
use crate::vm::{Vm, VmFailure, vars};
use crate::wire::LoadError;

/// A list of full policy sets compiled for the same schema, authorized as the
/// union of their policies. Full programs only: the deny of a decision program does not
/// distinguish a satisfied forbid from no satisfied permit, so the decisions of several sets do not
/// give the decision of their union (`docs/MULTI_POLICY_SET.md` §1).
///
/// A response refers to a policy by its global index: its index in the
/// concatenation of the sets' policy tables (`UncheckedPolicySet::policies`), in
/// the order of the list. `UncheckedMultiPolicySet::policy` gives its id and
/// effect, `UncheckedMultiPolicySet::locate` its set and its index in the set.
///
/// The runner borrows the sets, so that one per combination of sets (for
/// example the subsets fetched for a request) costs a vector of references and
/// one of offsets. `UncheckedMultiPolicySet::new` checks that every set has a schema
/// id and that they are equal, that the policy ids are distinct across the
/// sets, and that the sets have fewer than `2^32` policies in total.
#[derive(Clone, Debug)]
pub struct UncheckedMultiPolicySet<'a> {
    sets: Vec<&'a UncheckedPolicySet>,
    /// `starts[i]` is the global index of the first policy of set `i`;
    /// `starts[k]` is the number of policies.
    starts: Vec<u32>,
    /// Whether some set reads the entity of the principal or of the resource:
    /// the lookups of a run then go through [`Hinted`] on a store of
    /// [`HINTED_MIN`] entities or more.
    reads_entities: bool,
    /// The sum of the sets' expected memo hits (`UncheckedPolicySet::memo_hits`), on first use.
    #[cfg(feature = "turbo-memo")]
    memo_hits: std::sync::OnceLock<f32>,
    /// As `UncheckedPolicySet`'s: the choice of the memos on stores of `HINTED_MIN` entities or more.
    #[cfg(feature = "turbo-memo")]
    memo_probe: crate::memo_gate::MemoProbe,
}

fn load_error(msg: String) -> LoadError {
    LoadError::mismatch(msg)
}

impl<'a> UncheckedMultiPolicySet<'a> {
    /// A runner over `sets`, in that order. Fails if a set has no schema id, if
    /// two schema ids differ, if two sets have a policy with the same id (the
    /// union of Cedar policy sets is a policy set only if its ids are
    /// distinct), or if the sets have `2^32` policies or more. The empty list
    /// is accepted: its response is a deny with no policies, Cedar's on no
    /// policies.
    pub fn new(sets: &[&'a UncheckedPolicySet]) -> Result<Self, LoadError> {
        let mut id = None;
        for (i, s) in sets.iter().enumerate() {
            match (s.metadata().schema_id, id) {
                (None, _) => {
                    return Err(load_error(format!("policy set {i} has no schema id")));
                }
                (Some(a), None) => id = Some(a),
                (Some(a), Some(b)) if a == b => {}
                (Some(_), Some(_)) => {
                    return Err(load_error(format!(
                        "policy sets 0 and {i} were compiled from different schemas"
                    )));
                }
            }
        }
        let mut seen: HashMap<&str, usize> = HashMap::new();
        for (i, s) in sets.iter().enumerate() {
            for p in s.policies() {
                if let Some(j) = seen.insert(&p.id, i) {
                    return Err(load_error(format!(
                        "policy id {:?} is in policy sets {j} and {i}",
                        p.id
                    )));
                }
            }
        }
        let mut starts = Vec::with_capacity(sets.len() + 1);
        let mut total: u64 = 0;
        starts.push(0);
        for s in sets {
            total += s.policies().len() as u64;
            if total > u32::MAX as u64 {
                return Err(load_error(
                    "the policy sets have 2^32 policies or more".to_string(),
                ));
            }
            starts.push(total as u32);
        }
        Ok(UncheckedMultiPolicySet {
            sets: sets.to_vec(),
            starts,
            reads_entities: sets.iter().any(|s| s.reads_entities()),
            #[cfg(feature = "turbo-memo")]
            memo_hits: std::sync::OnceLock::new(),
            #[cfg(feature = "turbo-memo")]
            memo_probe: Default::default(),
        })
    }

    /// The sets, in the order of the list.
    pub fn sets(&self) -> &[&'a UncheckedPolicySet] {
        &self.sets
    }

    /// The schema id of the sets, `None` for the empty list.
    pub fn schema_id(&self) -> Option<[u8; SCHEMA_ID_LEN]> {
        self.sets.first().and_then(|s| s.metadata().schema_id)
    }

    /// The number of policies of all the sets.
    pub fn len(&self) -> usize {
        self.starts[self.sets.len()] as usize
    }

    /// Whether the sets have no policy.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The set of global index `i` and the index of the policy in that set.
    /// Panics if `i` is not below `self.len()`.
    pub fn locate(&self, i: u32) -> (usize, u32) {
        assert!(
            (i as usize) < self.len(),
            "policy index {i} out of range ({} policies)",
            self.len()
        );
        // the last set whose start is at most `i`; it has a policy, since the
        // next start is above `i`
        let s = self.starts.partition_point(|&st| st <= i) - 1;
        (s, i - self.starts[s])
    }

    /// The id and effect of the policy of global index `i`. Panics if `i` is
    /// not below `self.len()`.
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        let (s, j) = self.locate(i);
        self.sets[s].policy(j)
    }

    #[inline(always)]
    fn hinted(&self, store: &UncheckedStore) -> bool {
        self.reads_entities && (store.entries() >= HINTED_MIN || self.memoized(store))
    }

    /// The sum of the sets' expected memo hits.
    #[cfg(feature = "turbo-memo")]
    fn memo_hits(&self) -> f32 {
        *self
            .memo_hits
            .get_or_init(|| self.sets.iter().map(|s| s.memo_hits()).sum())
    }

    /// As `UncheckedPolicySet::memoized`, on the sum of the sets' expected hits.
    #[inline(always)]
    fn memoized(&self, store: &UncheckedStore) -> bool {
        #[cfg(feature = "turbo-memo")]
        {
            if !self.reads_entities {
                return false;
            }
            if store.entries() < HINTED_MIN {
                return self.memo_hits() >= crate::authz::MEMO_MIN_HITS;
            }
            !self.sets.iter().any(|s| s.has_templates())
                && !cedarx_kernel::Entities::large(store)
                && self.memo_probe.on()
        }
        #[cfg(not(feature = "turbo-memo"))]
        {
            let _ = store;
            false
        }
    }

    /// Cedar's `isAuthorized` on the union of the sets' policies (the kernel's
    /// [`cedarx_kernel::is_authorized_many`]): each set's full program runs, in
    /// order, on the same request, store and `Vm`, and the response holds
    /// global indices. If the request and the store conform to the schema the
    /// sets were compiled for, the decision and the policy lists are Cedar's on
    /// the concatenation of the sets' policies and the only VM failure is
    /// `OutOfMemory` (`CedarxProofs.CorrectOnBytesMany.end_to_end_many`, for both
    /// load paths and with templates). That the schema ids stand for one schema
    /// is not proved (they are hashes, as for [`crate::PolicySet`]), and
    /// the conversion of the kernel's lists into a `Response` is tested, not
    /// proved. A VM failure is an error, not a deny.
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

    /// `UncheckedMultiPolicySet::is_authorized` writing the response into `out`, whose
    /// vectors keep their capacity from one request to the next
    /// (`UncheckedPolicySet::is_authorized_into`). On an error `out` is unspecified
    /// (but valid).
    pub fn is_authorized_into(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.is_authorized_into_acts(vm, store, req, None, out)
    }

    /// `UncheckedMultiPolicySet::is_authorized_into`, with `Some(acts)` on the store with the
    /// schema's actions (`cedarx_kernel::WithActions`): the run of a checked [`Store`].
    pub(crate) fn is_authorized_into_acts(
        &self,
        vm: &mut Vm,
        store: &UncheckedStore,
        req: &LoadedRequest,
        acts: Option<Acts<'_>>,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        // As in `UncheckedPolicySet::is_authorized_into`: the one of the permits and the
        // forbids that is not the determining set stays in `vm.spare`.
        let mut permits = std::mem::take(&mut out.determining);
        let mut forbids = std::mem::take(&mut vm.spare);
        let allow = if self.hinted(store) {
            is_authorized_many_hinted(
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
                cedarx_kernel::is_authorized_many(
                    self,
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
                    &mut vm.mpermits,
                    &mut vm.mforbids,
                    &mut vm.merroring,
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

/// `cedarx_kernel::is_authorized_many` on `store` with the hints of `vm`, out
/// of line, as `is_authorized_hinted` in `authz.rs`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn is_authorized_many_hinted(
    m: &UncheckedMultiPolicySet<'_>,
    vm: &mut Vm,
    store: &UncheckedStore,
    req: &LoadedRequest,
    acts: Option<Acts<'_>>,
    permits: &mut Vec<u32>,
    forbids: &mut Vec<u32>,
    erroring: &mut Vec<(u32, CedarError)>,
) -> Result<bool, VmFailure> {
    #[cfg(feature = "turbo-memo")]
    if m.memoized(store) {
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
            |e| cedarx_kernel::is_authorized_many(
                m,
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
                &mut vm.mpermits,
                &mut vm.mforbids,
                &mut vm.merroring,
                permits,
                forbids,
                erroring,
            )
        );
        if store.entries() >= HINTED_MIN {
            m.memo_probe.record(vm.memo.hits());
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
        |e| cedarx_kernel::is_authorized_many(
            m,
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
            &mut vm.mpermits,
            &mut vm.mforbids,
            &mut vm.merroring,
            permits,
            forbids,
            erroring,
        )
    )
}

/// The programs the kernel runs: set `i`'s program, links, index of the links
/// and effects, as `UncheckedPolicySet::is_authorized_into` passes them to
/// `cedarx_kernel::is_authorized`. This, and that the programs are those of the
/// load paths (`PartFrom` in `CedarxProofs.CorrectOnBytesMany`), are stated in the
/// docstring of `end_to_end_many`, not proved: this crate is not translated.
impl cedarx_kernel::Parts for UncheckedMultiPolicySet<'_> {
    fn count(&self) -> usize {
        self.sets.len()
    }

    fn part(&self, i: usize) -> Option<(&Program, &KLinks, &KLinkIndex, &Vec<u8>)> {
        self.sets
            .get(i)
            .map(|s| (s.program(), s.klinks(), s.kindex(), s.effects()))
    }
}

/// A `UncheckedMultiPolicySet` and a store with a `Vm` and a `LoadedRequest`
/// whose buffers are reused, as [`crate::UncheckedSession`]. One per worker thread. It
/// does not check the request against a schema; [`MultiSession`] does.
pub struct UncheckedMultiSession<'a> {
    policies: &'a UncheckedMultiPolicySet<'a>,
    store: &'a UncheckedStore,
    vm: Vm,
    req: Option<LoadedRequest>,
}

impl<'a> UncheckedMultiSession<'a> {
    /// A session on a runner and a store.
    pub fn new(policies: &'a UncheckedMultiPolicySet<'a>, store: &'a UncheckedStore) -> Self {
        UncheckedMultiSession {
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

    /// Lay out the request, then `UncheckedMultiPolicySet::is_authorized`.
    pub fn is_authorized(&mut self, req: &Request) -> Result<Response, AuthzError> {
        let preq = &*pack_slot(&mut self.req, req)?;
        self.policies.is_authorized(&mut self.vm, self.store, preq)
    }

    /// `UncheckedMultiSession::is_authorized` writing the response into `out`
    /// (`UncheckedMultiPolicySet::is_authorized_into`).
    pub fn is_authorized_into(
        &mut self,
        req: &Request,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let preq = &*pack_slot(&mut self.req, req)?;
        self.policies
            .is_authorized_into(&mut self.vm, self.store, preq, out)
    }

    /// Load the protobuf `Request` message `bytes`, then `UncheckedMultiPolicySet::is_authorized`.
    pub fn is_authorized_protobuf(&mut self, bytes: &[u8]) -> Result<Response, AuthzError> {
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        self.policies.is_authorized(&mut self.vm, self.store, preq)
    }

    /// `UncheckedMultiSession::is_authorized_protobuf` writing the response into `out`.
    pub fn is_authorized_protobuf_into(
        &mut self,
        bytes: &[u8],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        self.policies
            .is_authorized_into(&mut self.vm, self.store, preq, out)
    }
}

/// A list of full policy sets compiled for the same schema, authorized as the union of their
/// policies. Like [`crate::PolicySet`], it authorizes requests on checked stores and checks each
/// request against the compiled schema.
///
/// Only full programs are supported: the deny of a decision program does not distinguish a
/// satisfied forbid from no satisfied permit, so the decisions of several sets do not give the
/// decision of their union (`docs/MULTI_POLICY_SET.md` §1).
///
/// A response refers to a policy by its global index: its index in the concatenation of the
/// policies of the sets ([`crate::PolicySet::policies`]), in the order of the list.
/// [`MultiPolicySet::policy`] returns its id and effect, and [`MultiPolicySet::locate`] its set
/// and its index in the set. A `MultiPolicySet` borrows the sets, so building one for each
/// combination of sets (for example, the sets fetched for a request) costs two small vectors.
///
/// The guarantee is `CedarxProofs.CorrectOnBytesMany.end_to_end_many_checked` (`cedarx/verif`): on
/// a request and a store that pass the checks, the response is Cedar's on the concatenation of the
/// policies of the sets. That equal schema ids stand for one schema is not proved: the ids are
/// hashes, as for [`crate::PolicySet`].
#[derive(Clone, Debug)]
pub struct MultiPolicySet<'a> {
    multi: UncheckedMultiPolicySet<'a>,
    compiled_schema: &'a CompiledSchema,
}

impl<'a> MultiPolicySet<'a> {
    /// Creates a `MultiPolicySet` over `sets`, in that order. Fails on the empty list, if two
    /// schema ids differ, if two sets have a policy with the same id (the union of Cedar policy sets
    /// is a policy set only if its ids are distinct), or if the sets have `2^32` policies or more.
    /// The compiled schema of the first set is used for the checks. Nothing is cloned.
    pub fn new(sets: &[&'a crate::PolicySet]) -> Result<Self, LoadError> {
        let compiled_schema = match sets.first() {
            Some(s) => s.schema(),
            None => {
                return Err(load_error(
                    "a MultiPolicySet needs at least one set".to_string(),
                ));
            }
        };
        for (i, s) in sets.iter().enumerate() {
            if !std::ptr::eq(s.schema(), compiled_schema)
                && s.schema().schema_id() != compiled_schema.schema_id()
            {
                return Err(load_error(format!(
                    "policy sets 0 and {i} were compiled from different schemas"
                )));
            }
        }
        let inner: Vec<&'a UncheckedPolicySet> = sets.iter().map(|s| s.inner()).collect();
        let multi = UncheckedMultiPolicySet::new(&inner)?;
        Ok(MultiPolicySet {
            multi,
            compiled_schema,
        })
    }

    /// Returns the compiled schema of the sets.
    pub fn compiled_schema(&self) -> &CompiledSchema {
        self.compiled_schema
    }

    /// Returns the number of policies of all the sets.
    pub fn len(&self) -> usize {
        self.multi.len()
    }

    /// Returns `true` if the sets have no policies.
    pub fn is_empty(&self) -> bool {
        self.multi.is_empty()
    }

    /// Returns the id and effect of the policy of global index `i`. Panics if `i` is not below
    /// [`MultiPolicySet::len`].
    pub fn policy(&self, i: u32) -> &PolicyInfo {
        self.multi.policy(i)
    }

    /// Returns the index of the set of the policy of global index `i`, and the index of the policy
    /// in that set. Panics if `i` is not below [`MultiPolicySet::len`].
    pub fn locate(&self, i: u32) -> (usize, u32) {
        self.multi.locate(i)
    }

    fn check(&self, store: &Store, req: &LoadedRequest) -> Result<(), AuthzError> {
        if store.compiled_schema != self.compiled_schema.id {
            return Err(AuthzError::Invalid(SchemaError::OtherCompiledSchema));
        }
        self.compiled_schema
            .check_loaded_impl(req)
            .map_err(AuthzError::Invalid)
    }

    pub(crate) fn run_checked(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Response, AuthzError> {
        self.check(store, req)?;
        let mut out = Response::default();
        self.multi.is_authorized_into_acts(
            vm,
            &store.store,
            req,
            Some(store.actions()),
            &mut out,
        )?;
        Ok(out)
    }

    pub(crate) fn run_checked_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.check(store, req)?;
        self.multi
            .is_authorized_into_acts(vm, &store.store, req, Some(store.actions()), out)
    }

    /// Authorizes `req` on `store` and returns Cedar's response, with global indices. This creates a
    /// new [`MultiSession`]: a caller with several requests should keep a `MultiSession`, which
    /// reuses its buffers.
    pub fn is_authorized(&self, store: &Store, req: &Request) -> Result<Response, AuthzError> {
        MultiSession::new(self, store).is_authorized(req)
    }

    /// Check the request (`CompiledSchema::check_loaded`) and that the store
    /// was checked with this compiled schema, then
    /// `UncheckedMultiPolicySet::is_authorized`. On a request the compiled schema
    /// accepts and a store built for this schema, this has the guarantee of
    /// `UncheckedMultiPolicySet::is_authorized` without the conformance hypothesis
    /// (`end_to_end_many_checked`).
    #[cfg(feature = "internals")]
    #[doc(hidden)]
    pub fn is_authorized_loaded(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
    ) -> Result<Response, AuthzError> {
        self.run_checked(vm, store, req)
    }

    /// Check the request, then `UncheckedMultiPolicySet::is_authorized_into`.
    #[cfg(feature = "internals")]
    #[doc(hidden)]
    pub fn is_authorized_loaded_into(
        &self,
        vm: &mut Vm,
        store: &Store,
        req: &LoadedRequest,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        self.run_checked_into(vm, store, req, out)
    }
}

/// A session for authorizing requests on one [`MultiPolicySet`] and one [`Store`]. Each request
/// is checked against the compiled schema. The session holds a VM and the buffers of the loaded
/// request, which are reused from one request to the next; a server keeps one session per worker
/// thread.
pub struct MultiSession<'a> {
    policies: &'a MultiPolicySet<'a>,
    store: &'a Store,
    vm: Vm,
    req: Option<LoadedRequest>,
}

impl<'a> MultiSession<'a> {
    /// Returns the ids of the determining policies of `response`, which this session produced, in
    /// index order.
    pub fn determining_ids<'r>(&self, response: &'r Response) -> impl Iterator<Item = &'r str>
    where
        'a: 'r,
    {
        let p = self.policies;
        response
            .determining
            .iter()
            .map(move |&i| p.policy(i).id.as_str())
    }

    /// Returns the ids of the erroring policies of `response`, which this session produced, with the
    /// error, in index order.
    pub fn erroring_ids<'r>(
        &self,
        response: &'r Response,
    ) -> impl Iterator<Item = (&'r str, CedarError)>
    where
        'a: 'r,
    {
        let p = self.policies;
        response
            .erroring
            .iter()
            .map(move |&(i, e)| (p.policy(i).id.as_str(), e))
    }

    /// Creates a session on `policies` and `store`.
    pub fn new(policies: &'a MultiPolicySet<'a>, store: &'a Store) -> Self {
        MultiSession {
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

    /// Checks `req` against the compiled schema, runs the full program of each set on it and the
    /// store, in order, and returns Cedar's response on the union of the sets, with global indices.
    /// A VM failure is an error, not a deny.
    pub fn is_authorized(&mut self, req: &Request) -> Result<Response, AuthzError> {
        let preq = &*pack_slot(&mut self.req, req)?;
        self.policies.run_checked(&mut self.vm, self.store, preq)
    }

    /// Same as [`MultiSession::is_authorized`], but writes the response into `out`, as
    /// [`crate::Session::is_authorized_into`] does.
    pub fn is_authorized_into(
        &mut self,
        req: &Request,
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let preq = &*pack_slot(&mut self.req, req)?;
        self.policies
            .run_checked_into(&mut self.vm, self.store, preq, out)
    }

    /// Loads the protobuf `Request` message `bytes`, as [`crate::Session::is_authorized_protobuf`]
    /// does, then authorizes it as [`MultiSession::is_authorized`] does.
    ///
    /// The guarantee is `end_to_end_many_checked_preq` (`GUARANTEES.md`).
    pub fn is_authorized_protobuf(&mut self, bytes: &[u8]) -> Result<Response, AuthzError> {
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        self.policies.run_checked(&mut self.vm, self.store, preq)
    }

    /// Same as [`MultiSession::is_authorized_protobuf`], but writes the response into `out`.
    pub fn is_authorized_protobuf_into(
        &mut self,
        bytes: &[u8],
        out: &mut Response,
    ) -> Result<(), AuthzError> {
        let preq = &*pack_slot_protobuf(&mut self.req, bytes)?;
        self.policies
            .run_checked_into(&mut self.vm, self.store, preq, out)
    }
}
