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

//! From the inputs of Cedar's type-aware partial evaluation (TPE,
//! `cedar_policy::PolicySet::tpe`, cedar-policy 4.16) to a partial input.
//! `docs/symbolic-vm-design.md` §15 compares the two; the reading of each part
//! of a TPE input is in §15.1 there.
//!
//! - A principal or resource whose eid is unknown is a UID of known type
//!   with an unknown eid (`uidh`).
//! - An unknown context, or unknown attributes of an entity, are read with
//!   the schema, as TPE reads them: the required fields are present with
//!   unknown values, and the record is open only if some field is optional.
//!   An unknown value of a single entity type is a `uidh`.
//! - Unknown tags are an empty open table, or a closed one if the entity
//!   type has no tags; unknown ancestors likewise, if no entity type can be
//!   an ancestor of the entity's.
//! - A listed entity exists; the store is open, since TPE leaves the
//!   entities it does not list unknown. An unlisted entity the input
//!   mentions (the principal, the resource, a UID in a known value or among
//!   known ancestors) is added with its existence unknown and its data read
//!   with the schema, as above.
//! - An entity of the `absent` list given to [`from_tpe`] does not exist.
//!   This is an extension: TPE cannot say it.
//!
//! Every TPE input converts; [`from_tpe`] fails only when a value cannot be
//! packed (the limits of `cedarx_kernel::pack_value`), or when an entity is
//! both listed and absent.
//!
//! [`FromTpe::instance`] does what `TpeResponse::reauthorize` needs before
//! it evaluates: it checks that a concrete request and store agree with the
//! partial input, and gives the values of the holes, so that the leaves of
//! a run can be evaluated on them ([`Instance::decision`]).

use std::collections::{BTreeMap, HashMap, HashSet};

use cedar_policy_core::ast::{EntityType as CType, EntityUID as CUid, Value as CValue};
use cedar_policy_core::tpe::entities::PartialEntities as CEntities;
use cedar_policy_core::tpe::request::{PartialEntityUID, PartialRequest as CRequest};
use cedar_policy_core::validator::types::{Attributes, EntityKind, OpenTag, Type};
use cedar_policy_core::validator::{ValidatorEntityType, ValidatorSchema};
use cedarx::cedar::{self, ConvertError};
use cedarx::{Entity, EntityTypeName, EntityUid, Request, Value};
use cedarx_kernel::exec::cbool;
use cedarx_kernel::{Cell, LayoutError, TAG_INT};
use cedarz_kernel::input::{EX_NO, EX_UNKNOWN, PEntity};
use cedarz_kernel::vm::Run;

use crate::eval::holding;
use crate::input::{Concrete, NewIndex, PInput, entity, pack_cell, uid_key_bytes};

/// The location of the value of a hole in a concrete input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum At {
    Principal,
    Resource,
    /// The context (empty path), or a field of it.
    Context(Vec<String>),
    /// An attribute of an entity, or a field of it (the path is not empty).
    Attr(EntityUid, Vec<String>),
}

/// The `At` values that have a path: the context and the attributes of an entity.
#[derive(Clone)]
enum Path {
    Context(Vec<String>),
    Attr(EntityUid, Vec<String>),
}

impl Path {
    fn child(&self, k: &str) -> Path {
        let push = |p: &Vec<String>| {
            let mut p = p.clone();
            p.push(k.to_string());
            p
        };
        match self {
            Path::Context(p) => Path::Context(push(p)),
            Path::Attr(u, p) => Path::Attr(u.clone(), push(p)),
        }
    }

    fn at(&self) -> At {
        match self {
            Path::Context(p) => At::Context(p.clone()),
            Path::Attr(u, p) => At::Attr(u.clone(), p.clone()),
        }
    }
}

/// Where a hole is, in Cedar syntax: `principal`, `context.a.b`,
/// `User::"alice".address.city`; the names `cedarz::pretty::Pretty` takes.
impl std::fmt::Display for At {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (head, path) = match self {
            At::Principal => return f.write_str("principal"),
            At::Resource => return f.write_str("resource"),
            At::Context(p) => ("context".to_string(), p),
            At::Attr(u, p) => (
                format!("{}::{:?}", u.ty.encoded().replace(":/", "::"), u.eid),
                p,
            ),
        };
        f.write_str(&head)?;
        for k in path {
            write!(f, ".{k}")?;
        }
        Ok(())
    }
}

/// A request variable: known, or of known type.
#[derive(Clone, Debug)]
enum Var {
    Known(EntityUid),
    Typed(EntityTypeName),
}

/// The known parts of a listed entity; `None` is unknown.
struct Known {
    uid: EntityUid,
    attrs: Option<BTreeMap<String, Value>>,
    tags: Option<BTreeMap<String, Value>>,
    ancestors: Option<Vec<Vec<u8>>>,
}

/// A converted TPE input: the partial input, the locations of its holes, and the known parts, to
/// check a concrete input against.
pub struct FromTpe<I> {
    pub input: PInput<I>,
    /// The location of each hole: `holes[n]` is the location of hole `n`.
    pub holes: Vec<At>,
    principal: Var,
    action: EntityUid,
    resource: Var,
    context: Option<BTreeMap<String, Value>>,
    known: Vec<Known>,
    /// The entities that do not exist.
    absent: Vec<EntityUid>,
}

fn pack_err(e: LayoutError) -> ConvertError {
    ConvertError::Convert(format!("cannot pack a value: {e:?}"))
}

fn ety(t: &CType) -> EntityTypeName {
    EntityTypeName::parse(&t.to_string())
}

fn uid(u: &CUid) -> EntityUid {
    EntityUid::new(ety(u.entity_type()), <_ as AsRef<str>>::as_ref(u.eid()))
}

fn value(v: &CValue) -> Result<Value, ConvertError> {
    cedar::value(&cedar_policy::EvalResult::from(v.clone()))
}

fn values<'a, K: ToString + 'a>(
    m: impl IntoIterator<Item = (&'a K, &'a CValue)>,
) -> Result<BTreeMap<String, Value>, ConvertError> {
    m.into_iter()
        .map(|(k, v)| Ok((k.to_string(), value(v)?)))
        .collect()
}

struct Low<'s, I> {
    p: PInput<I>,
    holes: Vec<At>,
    schema: &'s ValidatorSchema,
}

impl<I: NewIndex> Low<'_, I> {
    fn hole(&mut self, at: At) -> u32 {
        self.holes.push(at);
        self.p.hole()
    }

    fn uidh(&mut self, ty: &CType, at: At) -> u32 {
        self.holes.push(at);
        self.p.uidh(&ety(ty))
    }

    /// An unknown value of type `ty`, at `at`.
    fn shaped(&mut self, ty: &Type, at: Path) -> u32 {
        match ty {
            Type::Record {
                attrs,
                open_attributes,
            } => {
                let (fs, open) = self.fields(attrs, &at);
                if open || *open_attributes == OpenTag::OpenAttributes {
                    self.holes.push(at.at());
                    self.p.orec(fs)
                } else {
                    self.p.rec_of(fs)
                }
            }
            Type::Entity(EntityKind::Entity(lub)) => match lub.get_single_entity() {
                Some(t) => self.uidh(t, at.at()),
                None => self.hole(at.at()),
            },
            _ => self.hole(at.at()),
        }
    }

    /// The required fields of a record of type `attrs`, unknown; and whether
    /// some field is optional.
    fn fields(&mut self, attrs: &Attributes, at: &Path) -> (Vec<(Vec<u8>, u32)>, bool) {
        let mut fs = Vec::new();
        let mut open = false;
        for (k, a) in attrs.iter() {
            if a.is_required {
                let t = self.shaped(&a.attr_type, at.child(k));
                fs.push((k.as_bytes().to_vec(), t));
            } else {
                open = true;
            }
        }
        (fs, open)
    }

    fn lits(&mut self, m: &BTreeMap<String, Value>) -> Result<Vec<(Vec<u8>, u32)>, ConvertError> {
        m.iter()
            .map(|(k, v)| Ok((k.as_bytes().to_vec(), self.p.value(v).map_err(pack_err)?)))
            .collect()
    }

    fn var(&mut self, v: &PartialEntityUID, at: At) -> Result<(u32, Var), ConvertError> {
        Ok(match &v.eid {
            Some(e) => {
                let u = EntityUid::new(ety(&v.ty), <_ as AsRef<str>>::as_ref(e));
                (self.p.uid(&u).map_err(pack_err)?, Var::Known(u))
            }
            None => (self.uidh(&v.ty, at), Var::Typed(ety(&v.ty))),
        })
    }

    /// Whether some entity type can be an ancestor of an entity of type `et`
    /// (`None`: an action, or a type the schema does not declare).
    fn may_have_ancestors(&self, et: Option<&ValidatorEntityType>) -> bool {
        et.is_none_or(|et| {
            self.schema
                .entity_types()
                .any(|e| e.has_descendant_entity_type(et.name()))
        })
    }

    /// Unknown attributes of `u`, of type `et`: the required ones present
    /// with unknown values.
    fn unknown_attrs(&mut self, pe: &mut PEntity, et: Option<&ValidatorEntityType>, u: &EntityUid) {
        match et {
            Some(et) => {
                let (fs, open) = self.fields(et.attributes(), &Path::Attr(u.clone(), Vec::new()));
                pe.attrs = fs;
                pe.attrs_open = open || et.open_attributes() == OpenTag::OpenAttributes;
            }
            None => pe.attrs_open = true,
        }
    }
}

/// Whether an entity of type `et` may have tags (`None`: an action, or a
/// type the schema does not declare).
fn may_have_tags(et: Option<&ValidatorEntityType>) -> bool {
    et.is_none_or(|et| et.tag_type().is_some())
}

/// Call `f` on the UIDs in a value.
fn uids_in(v: &Value, f: &mut impl FnMut(&EntityUid, Option<Vec<u8>>)) {
    match v {
        Value::EntityUid(u) => f(u, None),
        Value::Set(s) => s.iter().for_each(|x| uids_in(x, f)),
        Value::Record(m) => m.values().for_each(|x| uids_in(x, f)),
        _ => {}
    }
}

/// Converts a TPE input to a partial input. `schema` must be the schema that `req` and `es` were
/// built with. `absent` lists the entities that do not exist, which TPE cannot express; an
/// entity listed both in `es` and in `absent` is an error.
pub fn from_tpe<I: NewIndex>(
    schema: &cedar_policy::Schema,
    req: &cedar_policy::PartialRequest,
    es: &cedar_policy::PartialEntities,
    absent: &[EntityUid],
) -> Result<FromTpe<I>, ConvertError> {
    let vs: &ValidatorSchema = schema.as_ref();
    let r: &CRequest = req.as_ref();
    let ents: &CEntities = es.as_ref();
    let mut lo = Low {
        p: PInput::new(),
        holes: Vec::new(),
        schema: vs,
    };
    let (principal, pv) = lo.var(r.principal(), At::Principal)?;
    let action_uid = uid(r.action());
    let action = lo.p.uid(&action_uid).map_err(pack_err)?;
    let (resource, rv) = lo.var(r.resource(), At::Resource)?;
    let (context, cv) = match r.context_attrs() {
        Some(m) => {
            let m = values(m.iter())?;
            (lo.p.record(&m).map_err(pack_err)?, Some(m))
        }
        None => match vs.context_type(r.action()) {
            Some(ty) => (lo.shaped(ty, Path::Context(Vec::new())), None),
            None => (lo.hole(At::Context(Vec::new())), None),
        },
    };
    lo.p.req = crate::PRequest {
        principal,
        action,
        resource,
        context,
    };

    // In key order, so that the terms do not depend on the order of a hash map.
    let mut listed: Vec<_> = ents
        .entities()
        .map(|e| {
            let u = uid(e.uid());
            (uid_key_bytes(&u), u, e)
        })
        .collect();
    listed.sort_by(|a, b| a.0.cmp(&b.0));
    let keys: HashSet<Vec<u8>> = listed.iter().map(|(k, _, _)| k.clone()).collect();
    let mut gone: BTreeMap<Vec<u8>, EntityUid> = BTreeMap::new();
    for u in absent {
        let k = uid_key_bytes(u);
        if keys.contains(&k) {
            return Err(ConvertError::Convert(format!("{u:?} is listed and absent")));
        }
        gone.insert(k, u.clone());
    }
    let types: HashMap<EntityTypeName, &ValidatorEntityType> =
        vs.entity_types().map(|t| (ety(t.name()), t)).collect();
    // The unlisted UIDs the input mentions, by key.
    let mut mentioned: BTreeMap<Vec<u8>, EntityUid> = BTreeMap::new();
    let mut note = |u: &EntityUid, k: Option<Vec<u8>>| {
        let k = k.unwrap_or_else(|| uid_key_bytes(u));
        if !keys.contains(&k) && !gone.contains_key(&k) && types.contains_key(&u.ty) {
            mentioned.entry(k).or_insert_with(|| u.clone());
        }
    };
    for v in [&pv, &rv] {
        if let Var::Known(u) = v {
            note(u, None);
        }
    }
    for v in cv.iter().flat_map(|m| m.values()) {
        uids_in(v, &mut note);
    }
    let mut known = Vec::with_capacity(listed.len());
    for (key, u, e) in listed {
        let et = types.get(&u.ty).copied();
        let mut pe = entity(key);
        let attrs = e.attrs().map(|m| values(m.iter())).transpose()?;
        let tags = e.tags().map(|m| values(m.iter())).transpose()?;
        match &attrs {
            Some(m) => pe.attrs = lo.lits(m)?,
            None => lo.unknown_attrs(&mut pe, et, &u),
        }
        match &tags {
            Some(m) => pe.tags = lo.lits(m)?,
            None => pe.tags_open = may_have_tags(et),
        }
        let ancestors = e.ancestors().map(|s| {
            let mut ks: Vec<Vec<u8>> = s
                .iter()
                .map(|a| {
                    let a = uid(a);
                    let k = uid_key_bytes(&a);
                    note(&a, Some(k.clone()));
                    k
                })
                .collect();
            ks.sort();
            ks.dedup();
            ks
        });
        match &ancestors {
            Some(ks) => pe.ancestors = ks.clone(),
            None => pe.anc_open = lo.may_have_ancestors(et),
        }
        for v in attrs.iter().chain(&tags).flat_map(|m| m.values()) {
            uids_in(v, &mut note);
        }
        lo.p.insert(pe);
        known.push(Known {
            uid: u,
            attrs,
            tags,
            ancestors,
        });
    }
    // An unlisted entity the input mentions: it may not exist, and if it
    // does, its data is read with the schema, as for a listed entity whose
    // parts are unknown. This is what TPE knows of it; the store's open flag
    // alone would leave its ancestors unknown even when no entity type can
    // be one.
    for (k, u) in mentioned {
        let et = types.get(&u.ty).copied();
        let mut pe = entity(k);
        pe.exists = EX_UNKNOWN;
        lo.unknown_attrs(&mut pe, et, &u);
        pe.tags_open = may_have_tags(et);
        pe.anc_open = lo.may_have_ancestors(et);
        lo.p.insert(pe);
    }
    // An absent entity: it does not exist, so it has no attributes, tags or
    // ancestors (the closed tables `entity` gives).
    for k in gone.keys() {
        let mut pe = entity(k.clone());
        pe.exists = EX_NO;
        lo.p.insert(pe);
    }
    lo.p.store.is_open = true;
    assert_eq!(lo.holes.len(), lo.p.holes as usize);
    Ok(FromTpe {
        input: lo.p,
        holes: lo.holes,
        principal: pv,
        action: action_uid,
        resource: rv,
        context: cv,
        known,
        absent: gone.into_values().collect(),
    })
}

/// Equal values, with sets compared as sets.
fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Set(x), Value::Set(y)) => {
            x.iter().all(|u| y.iter().any(|v| same(u, v)))
                && y.iter().all(|v| x.iter().any(|u| same(u, v)))
        }
        (Value::Record(x), Value::Record(y)) => same_rec(x, y),
        _ => a == b,
    }
}

fn same_rec(x: &BTreeMap<String, Value>, y: &BTreeMap<String, Value>) -> bool {
    x.len() == y.len()
        && x.iter()
            .zip(y.iter())
            .all(|((k, u), (l, v))| k == l && same(u, v))
}

fn at_path(m: &BTreeMap<String, Value>, p: &[String]) -> Option<Value> {
    let Some((k, rest)) = p.split_first() else {
        return Some(Value::Record(m.clone()));
    };
    match (m.get(k)?, rest.is_empty()) {
        (v, true) => Some(v.clone()),
        (Value::Record(r), false) => at_path(r, rest),
        _ => None,
    }
}

fn mismatch<T>(what: impl std::fmt::Display) -> Result<T, ConvertError> {
    Err(ConvertError::Convert(format!(
        "the concrete input does not agree with the partial one: {what}"
    )))
}

/// A concrete input for a converted one: its store and the values of the holes, packed after the
/// values of the partial input.
pub struct Instance {
    pub st: Vec<u8>,
    pub store: Concrete,
    pub sigma: Vec<Cell>,
}

impl<I: NewIndex> FromTpe<I> {
    fn check_var(v: &Var, x: &EntityUid, what: &str) -> Result<(), ConvertError> {
        match v {
            Var::Known(u) if u != x => mismatch(format!("{what} {x:?}, expected {u:?}")),
            Var::Typed(t) if *t != x.ty => mismatch(format!("{what} {x:?}, expected type {t:?}")),
            _ => Ok(()),
        }
    }

    /// Checks that `req` and `es` agree with the known parts, as `TpeResponse::reauthorize` does
    /// (`check_consistency`), and returns the values of the holes. `es` must hold the action
    /// entities: pass the entities of a `cedarx::Store`, or cedar-policy `Entities` read with the
    /// schema.
    pub fn instance(&self, req: &Request, es: &[Entity]) -> Result<Instance, ConvertError> {
        Self::check_var(&self.principal, &req.principal, "principal")?;
        Self::check_var(&self.resource, &req.resource, "resource")?;
        if req.action != self.action {
            return mismatch(format!("action {:?}", req.action));
        }
        if let Some(c) = &self.context
            && !same_rec(c, &req.context)
        {
            return mismatch("context");
        }
        let by: HashMap<&EntityUid, &Entity> = es.iter().map(|e| (&e.uid, e)).collect();
        if let Some(u) = self.absent.iter().find(|u| by.contains_key(u)) {
            return mismatch(format!("{u:?} is absent, but in the store"));
        }
        let mut st = self.input.st.clone();
        let store = Concrete::pack(&mut st, es).map_err(pack_err)?;
        for k in &self.known {
            let Some(e) = by.get(&k.uid) else {
                return mismatch(format!("{:?} is listed, but not in the store", k.uid));
            };
            if k.attrs.as_ref().is_some_and(|a| !same_rec(a, &e.attrs)) {
                return mismatch(format!("attributes of {:?}", k.uid));
            }
            if k.tags.as_ref().is_some_and(|a| !same_rec(a, &e.tags)) {
                return mismatch(format!("tags of {:?}", k.uid));
            }
            if let Some(ks) = &k.ancestors
                && !store.has_ancestors(&uid_key_bytes(&k.uid), ks)
            {
                return mismatch(format!("ancestors of {:?}", k.uid));
            }
        }
        let mut sigma = Vec::with_capacity(self.holes.len());
        for at in &self.holes {
            let v = match at {
                At::Principal => Some(Value::EntityUid(req.principal.clone())),
                At::Resource => Some(Value::EntityUid(req.resource.clone())),
                At::Context(p) => at_path(&req.context, p),
                At::Attr(u, p) => match by.get(u) {
                    Some(e) => at_path(&e.attrs, p),
                    // An unlisted entity that does not exist: its attributes
                    // are never read, so the value does not matter.
                    None => {
                        sigma.push(cbool(false));
                        continue;
                    }
                },
            };
            let Some(v) = v else {
                return mismatch(format!("no value at {at:?}"));
            };
            let pv = crate::input::pvalue(&v).map_err(pack_err)?;
            sigma.push(pack_cell(&mut st, &pv).map_err(pack_err)?);
        }
        Ok(Instance { st, store, sigma })
    }
}

impl Instance {
    /// The first leaf of `run` whose guard holds, and its result slots, on
    /// this input; `li` is the literal segment of the program that ran.
    fn outcome<I>(&self, run: &Run<I>, li: &Vec<u8>) -> Option<(usize, Vec<Cell>)> {
        let (i, res) = holding(run, &self.st, li, &self.store, &self.sigma)?.next()?;
        Some((i, res.unwrap_or_default()))
    }

    /// Returns the decision of a run of the decision program on this input, if it is known: `true`
    /// for allow.
    pub fn decision<I>(&self, run: &Run<I>, li: &Vec<u8>) -> Option<bool> {
        let (_, res) = self.outcome(run, li)?;
        let c = res.first()?;
        (c.tag == TAG_INT).then_some(c.pay == 1)
    }
}
