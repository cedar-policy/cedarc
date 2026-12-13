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

//! The example catalog `cedarz/catalog`: one schema, one policy set, one
//! concrete entity store, and cases, each an explicit partial request and
//! partial entities in the JSON format of Cedar's type-aware partial
//! evaluation (cedar-policy/cedar#2581), with a few extensions for what
//! cedarz can leave unknown and TPE cannot (`catalog/README.md`). For each
//! case the decision and the full program run on the partial input, and the
//! leaves are written as Cedar-like text (`cedarz::pretty`) to a report,
//! which must equal `catalog/expected.txt`; `CEDARZ_BLESS=1` rewrites it.
//!
//! Each case also names a concrete input: the concrete store, and the
//! partial request with the values of its unknowns (`instance`). The test
//! checks that the partial input is consistent with it, and the invariant of
//! docs/symbolic-vm-design.md §10 on it, as `tests/differential.rs` does: some
//! leaf's guard holds on the concrete input, and every such leaf has cedarx's
//! result slots. And the runs with `FastIndex` and `SimpleIndex` give the same
//! leaves.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

mod common;

use cedarx::{EntityUid, Value, Vm, cedar};
use cedarx_kernel::Cell;
use cedarz::pretty::Pretty;
use cedarz::term::{EMPTY, Segs};
use cedarz::{
    Concrete, EX_NO, EX_UNKNOWN, EX_YES, FastIndex, PInput, Run, SOut, SimpleIndex, uid_key_bytes,
};
use serde_json::{Map, Value as Json, json};

use common::{check_leaves, compile, same_runs};

type F = FastIndex;
type Res<T> = Result<T, String>;

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The schema, as JSON: the shapes of entities and contexts.
struct Types {
    ns: Json,
}

const EXTS: [&str; 4] = ["decimal", "datetime", "duration", "ipaddr"];

impl Types {
    fn new(text: &str) -> Types {
        let (f, _) = cedar_policy::SchemaFragment::from_cedarschema_str(text).unwrap();
        let mut j = f.to_json_value().unwrap();
        Types { ns: j[""].take() }
    }

    /// `ty` with a named common type replaced by its definition.
    fn resolve<'a>(&'a self, ty: &'a Json) -> &'a Json {
        if ty["type"] == "EntityOrCommon"
            && let Some(n) = ty["name"].as_str()
        {
            let c = &self.ns["commonTypes"][n];
            if !c.is_null() {
                return self.resolve(c);
            }
        }
        if let Some(n) = ty["type"].as_str() {
            let c = &self.ns["commonTypes"][n];
            if !c.is_null() {
                return self.resolve(c);
            }
        }
        ty
    }

    fn shape(&self, ety: &str) -> Option<&Json> {
        let s = &self.ns["entityTypes"][ety]["shape"];
        (!s.is_null()).then(|| self.resolve(s))
    }

    fn tag_type(&self, ety: &str) -> Option<&Json> {
        let s = &self.ns["entityTypes"][ety]["tags"];
        (!s.is_null()).then(|| self.resolve(s))
    }

    fn context(&self, action: &str) -> Option<&Json> {
        let s = &self.ns["actions"][action]["appliesTo"]["context"];
        (!s.is_null()).then(|| self.resolve(s))
    }

    /// The type of field `k` of the record type `rec`, and whether it is
    /// required.
    fn field<'a>(&'a self, rec: &'a Json, k: &str) -> Option<(&'a Json, bool)> {
        let a = &rec["attributes"][k];
        (!a.is_null()).then(|| (self.resolve(a), a["required"].as_bool().unwrap_or(true)))
    }

    /// The JSON value `v` of type `ty` with Cedar's implicit forms (an entity
    /// as `{"type", "id"}`, an extension value as `{"fn", "arg"}`, both
    /// allowed with a schema) made explicit (`__entity`, `__extn`).
    fn explicit(&self, v: &Json, ty: Option<&Json>) -> Json {
        let Some(ty) = ty.map(|t| self.resolve(t)) else {
            return v.clone();
        };
        let name = ty["name"].as_str().unwrap_or("");
        let kind = match ty["type"].as_str().unwrap_or("") {
            "EntityOrCommon" if EXTS.contains(&name) => "Extension",
            "EntityOrCommon" if !self.ns["entityTypes"][name].is_null() => "Entity",
            k => k,
        };
        match (kind, v) {
            ("Entity", Json::Object(m)) if !m.contains_key("__entity") => json!({ "__entity": v }),
            ("Extension", Json::Object(m)) if !m.contains_key("__extn") => json!({ "__extn": v }),
            ("Set", Json::Array(a)) => Json::Array(
                a.iter()
                    .map(|e| self.explicit(e, Some(&ty["element"])))
                    .collect(),
            ),
            ("Record", Json::Object(m)) => Json::Object(
                m.iter()
                    .map(|(k, e)| (k.clone(), self.explicit(e, self.field(ty, k).map(|f| f.0))))
                    .collect(),
            ),
            _ => v.clone(),
        }
    }

    /// A Cedar value from its JSON form.
    fn value(&self, v: &Json, ty: Option<&Json>) -> Res<Value> {
        let x = json!({ "x": self.explicit(v, ty) });
        let c = cedar_policy::Context::from_json_value(x, None).map_err(|e| format!("{v}: {e}"))?;
        let mut m = cedar::context(&c).map_err(|e| e.to_string())?;
        Ok(m.remove("x").unwrap())
    }
}

fn uid_of_json(j: &Json) -> Res<EntityUid> {
    let j = j.get("__entity").unwrap_or(j).clone();
    let u = cedar_policy::EntityUid::from_json(j.clone()).map_err(|e| format!("{j}: {e}"))?;
    Ok(cedar::uid(&u))
}

fn uid_of_str(s: &str) -> Res<EntityUid> {
    let u: cedar_policy::EntityUid = s.parse().map_err(|e| format!("{s}: {e}"))?;
    Ok(cedar::uid(&u))
}

/// A UID as Cedar writes it.
fn show_uid(u: &EntityUid) -> String {
    format!("{}::{:?}", u.ty.encoded(), u.eid)
}

/// A partial value: known, unknown (present, of unknown value), or a record
/// some of whose fields are known.
#[derive(Clone, Debug)]
enum PV {
    Known(Value),
    Hole,
    Rec(PRec),
}

/// A partial record: its fields, the fields known to be absent, and whether
/// the fields not listed are absent (`closed`) or unknown. With `tree`, the
/// record is closed and each field of `maybe` may or may not be there: a
/// field known absent next to fields whose presence is unknown, which the
/// input states with an `ite` over the records (`PInput::maybe_record`).
#[derive(Clone, Debug, Default)]
struct PRec {
    fields: BTreeMap<String, PV>,
    absent: BTreeSet<String>,
    closed: bool,
    maybe: BTreeSet<String>,
    tree: bool,
}

fn check_keys(o: &Map<String, Json>, allowed: &[&str], what: &str) -> Res<()> {
    match o.keys().find(|k| !allowed.contains(&k.as_str())) {
        Some(k) => Err(format!("{what}: unknown key {k:?}")),
        None => Ok(()),
    }
}

/// A partial record from the values and the knowledge of #2581, for the
/// record type `rec` (or, for tags, every key of type `elem`). A field the
/// knowledge marks `present` is unknown; `absent` is absent; an object
/// refines a record value. A field neither has: when the record type
/// declares it required, it is present with an unknown value; otherwise it
/// is unknown, or absent if `unstated_absent` (an extension).
fn prec(
    t: &Types,
    values: Option<&Map<String, Json>>,
    know: Option<&Json>,
    rec: Option<&Json>,
    elem: Option<&Json>,
    unstated_absent: bool,
    path: &str,
) -> Res<PRec> {
    let empty = Map::new();
    let know = match know {
        None => &empty,
        Some(Json::Object(m)) => m,
        Some(k) => return Err(format!("{path}: knowledge {k} is not an object")),
    };
    let values = values.unwrap_or(&empty);
    let ty = |k: &str| -> Res<(Option<&Json>, bool)> {
        match (rec, elem) {
            (Some(r), _) => t
                .field(r, k)
                .map(|(ty, req)| (Some(ty), req))
                .ok_or(format!("{path}.{k}: not declared")),
            (None, e) => Ok((e, false)),
        }
    };
    let mut out = PRec::default();
    let mut unknown = false;
    for (k, v) in values {
        let (fty, _) = ty(k)?;
        let pv = match know.get(k) {
            None => PV::Known(t.value(v, fty)?),
            Some(n @ Json::Object(_)) => match v {
                Json::Object(vm) => PV::Rec(prec(
                    t,
                    Some(vm),
                    Some(n),
                    fty,
                    None,
                    unstated_absent,
                    &format!("{path}.{k}"),
                )?),
                _ => {
                    return Err(format!(
                        "{path}.{k}: knowledge refines a value that is not a record"
                    ));
                }
            },
            Some(_) => return Err(format!("{path}.{k}: both a value and a state")),
        };
        out.fields.insert(k.clone(), pv);
    }
    for (k, n) in know {
        if values.contains_key(k) {
            continue;
        }
        let (fty, _) = ty(k)?;
        match n {
            Json::String(s) if s == "present" => {
                out.fields.insert(k.clone(), PV::Hole);
            }
            Json::String(s) if s == "absent" => {
                out.absent.insert(k.clone());
            }
            Json::String(s) if s == "unknown" => {
                unknown = true;
                out.maybe.insert(k.clone());
            }
            Json::Object(_) => {
                let r = prec(
                    t,
                    None,
                    Some(n),
                    fty,
                    None,
                    unstated_absent,
                    &format!("{path}.{k}"),
                )?;
                out.fields.insert(k.clone(), PV::Rec(r));
            }
            _ => return Err(format!("{path}.{k}: bad state {n}")),
        }
    }
    let mut open = unknown;
    // Whether the keys that may be there are not all known: tags, without
    // `unstated` absent.
    let mut open_keys = false;
    match rec {
        Some(r) => {
            let declared: Vec<String> = r["attributes"]
                .as_object()
                .map(|m| m.keys().cloned().collect())
                .unwrap_or_default();
            for k in declared {
                if out.fields.contains_key(&k) || out.absent.contains(&k) || know.contains_key(&k) {
                    continue;
                }
                let (_, required) = ty(&k)?;
                if required && unstated_absent {
                    return Err(format!(
                        "{path}.{k}: required, but unstated and the others absent"
                    ));
                } else if required {
                    out.fields.insert(k, PV::Hole);
                } else if !unstated_absent {
                    open = true;
                    out.maybe.insert(k);
                }
            }
        }
        None => {
            open |= !unstated_absent;
            open_keys = !unstated_absent;
        }
    }
    // A field known absent while others may or may not be there: exactly,
    // an `ite` over the records with and without each of them, if they are
    // few enough for the VM to read through; otherwise the absent fields are
    // marked unknown, which is sound and loses that they are absent.
    if open && !out.absent.is_empty() {
        if !open_keys && out.maybe.len() <= cedarz::ITE_DEPTH {
            out.tree = true;
        } else {
            out.absent.clear();
        }
    }
    out.closed = !open || out.tree;
    Ok(out)
}

/// A request variable: known, of known type, or unknown.
#[derive(Clone, Debug)]
enum PUid {
    Known(EntityUid),
    Typed(String),
    Unknown,
}

struct PReq {
    principal: PUid,
    action: PUid,
    resource: PUid,
    /// `None`: unknown.
    context: Option<PRec>,
}

fn var(j: &Map<String, Json>, v: &str) -> Res<PUid> {
    let ty = j.get(&format!("{v}_type")).and_then(Json::as_str);
    let eid = j.get(&format!("{v}_eid")).and_then(Json::as_str);
    Ok(match (ty, eid) {
        (Some(t), Some(e)) => PUid::Known(uid_of_json(&json!({"type": t, "id": e}))?),
        (Some(t), None) => PUid::Typed(t.to_string()),
        (None, None) => PUid::Unknown,
        (None, Some(_)) => return Err(format!("{v}_eid without {v}_type")),
    })
}

fn preq(t: &Types, j: &Json) -> Res<PReq> {
    let o = j.as_object().ok_or("request: not an object")?;
    check_keys(
        o,
        &[
            "principal_type",
            "principal_eid",
            "action",
            "resource_type",
            "resource_eid",
            "context",
            "knowledge",
        ],
        "request",
    )?;
    let action = match o.get("action").and_then(Json::as_str) {
        Some(a) => PUid::Known(uid_of_str(a)?),
        None => PUid::Unknown,
    };
    let know = o
        .get("knowledge")
        .map(|k| &k["context"])
        .filter(|k| !k.is_null());
    let values = o.get("context");
    let context = if values.is_none() && know.is_none() {
        None
    } else {
        let shape = match &action {
            PUid::Known(a) => t.context(&a.eid),
            _ => None,
        };
        let vm = match values {
            None => None,
            Some(Json::Object(m)) => Some(m),
            Some(v) => return Err(format!("context {v} is not an object")),
        };
        Some(prec(t, vm, know, shape, None, false, "context")?)
    };
    Ok(PReq {
        principal: var(o, "principal")?,
        action,
        resource: var(o, "resource")?,
        context,
    })
}

#[derive(Clone)]
struct PEnt {
    uid: EntityUid,
    exists: u8,
    /// `None`: unknown.
    attrs: Option<PRec>,
    tags: Option<PRec>,
    /// The direct parents, and whether there may be others; `None`: unknown.
    parents: Option<(Vec<EntityUid>, bool)>,
}

/// An entity of the concrete store, every part known.
fn known_ent(e: &cedarx::Entity) -> PEnt {
    let rec = |m: &BTreeMap<String, Value>| PRec {
        fields: m
            .iter()
            .map(|(k, v)| (k.clone(), PV::Known(v.clone())))
            .collect(),
        absent: BTreeSet::new(),
        closed: true,
        ..PRec::default()
    };
    PEnt {
        uid: e.uid.clone(),
        exists: EX_YES,
        attrs: Some(rec(&e.attrs)),
        tags: Some(rec(&e.tags)),
        parents: Some((e.parents.clone(), false)),
    }
}

/// An entity of `absent_entities`: it does not exist, so it has nothing.
fn absent_ent(uid: EntityUid) -> PEnt {
    let none = PRec {
        closed: true,
        ..PRec::default()
    };
    PEnt {
        uid,
        exists: EX_NO,
        attrs: Some(none.clone()),
        tags: Some(none),
        parents: Some((Vec::new(), false)),
    }
}

fn pent(t: &Types, j: &Json) -> Res<PEnt> {
    let o = j.as_object().ok_or("entity: not an object")?;
    check_keys(
        o,
        &["uid", "attrs", "parents", "tags", "knowledge"],
        "entity",
    )?;
    let uid = uid_of_json(o.get("uid").ok_or("entity without uid")?)?;
    let name = show_uid(&uid);
    let ety = uid.ty.encoded();
    let empty = json!({});
    let know = o.get("knowledge").unwrap_or(&empty);
    check_keys(
        know.as_object().ok_or("knowledge: not an object")?,
        &["attrs", "tags", "entity", "unstated"],
        &name,
    )?;
    let unstated = |tbl: &str| know["unstated"][tbl].as_str().unwrap_or("");
    let exists = match know["entity"].as_str() {
        None | Some("present") => EX_YES,
        Some("unknown") => EX_UNKNOWN,
        Some(s) => return Err(format!("{name}: bad entity state {s:?}")),
    };
    let obj = |k: &str| -> Res<Option<&Map<String, Json>>> {
        match o.get(k) {
            None => Ok(None),
            Some(Json::Object(m)) => Ok(Some(m)),
            Some(v) => Err(format!("{name}.{k}: {v} is not an object")),
        }
    };
    let table = |k: &str, rec: Option<&Json>, elem: Option<&Json>| -> Res<Option<PRec>> {
        let kn = know.get(k).filter(|k| !k.is_null());
        let absent = unstated(k) == "absent";
        if obj(k)?.is_none() && kn.is_none() && !absent {
            return Ok(None);
        }
        prec(t, obj(k)?, kn, rec, elem, absent, &format!("{name}.{k}")).map(Some)
    };
    let attrs = table("attrs", t.shape(ety), None)?;
    let tags = table("tags", None, t.tag_type(ety))?;
    let parents = match o.get("parents") {
        Some(Json::Array(a)) => Some((
            a.iter().map(uid_of_json).collect::<Res<Vec<_>>>()?,
            unstated("parents") == "unknown",
        )),
        Some(v) => return Err(format!("{name}.parents: {v} is not a list")),
        None if unstated("parents") == "absent" => Some((Vec::new(), false)),
        None => None,
    };
    Ok(PEnt {
        uid,
        exists,
        attrs,
        tags,
        parents,
    })
}

// Consistency of a partial input with a concrete one.

fn check_rec(r: &PRec, v: &BTreeMap<String, Value>, path: &str) -> Res<()> {
    for (k, f) in &r.fields {
        let p = format!("{path}.{k}");
        let x = v
            .get(k)
            .ok_or(format!("{p} is listed, but the concrete input has none"))?;
        match f {
            PV::Known(y) if y != x => {
                return Err(format!("{p} is {y:?}, but {x:?} in the concrete input"));
            }
            PV::Rec(s) => match x {
                Value::Record(m) => check_rec(s, m, &p)?,
                _ => return Err(format!("{p} is a record, but not in the concrete input")),
            },
            _ => {}
        }
    }
    for k in &r.absent {
        if v.contains_key(k) {
            return Err(format!(
                "{path}.{k} is absent, but not in the concrete input"
            ));
        }
    }
    if r.closed
        && let Some(k) = v
            .keys()
            .find(|k| !r.fields.contains_key(*k) && !(r.tree && r.maybe.contains(*k)))
    {
        return Err(format!(
            "{path}: no other field, but the concrete input has {k}"
        ));
    }
    Ok(())
}

fn check_uid(u: &PUid, x: &EntityUid, what: &str) -> Res<()> {
    match u {
        PUid::Known(y) if y != x => {
            Err(format!("{what} is {y:?}, but {x:?} in the concrete input"))
        }
        PUid::Typed(t) if *t != x.ty.encoded() => Err(format!(
            "{what} has type {t}, but {x:?} in the concrete input"
        )),
        _ => Ok(()),
    }
}

fn check_ent(e: &PEnt, x: Option<&cedarx::Entity>) -> Res<()> {
    let name = show_uid(&e.uid);
    let Some(x) = x else {
        return match e.exists {
            EX_YES => Err(format!("{name} exists, but not in the concrete input")),
            _ => Ok(()),
        };
    };
    if e.exists == EX_NO {
        return Err(format!(
            "{name} does not exist, but does in the concrete input"
        ));
    }
    if let Some(a) = &e.attrs {
        check_rec(a, &x.attrs, &name)?;
    }
    if let Some(a) = &e.tags {
        check_rec(a, &x.tags, &format!("{name}.tags"))?;
    }
    if let Some((ps, open)) = &e.parents {
        let want: BTreeSet<_> = ps.iter().map(show_uid).collect();
        let got: BTreeSet<_> = x.parents.iter().map(show_uid).collect();
        if !want.is_subset(&got) || (!open && want != got) {
            return Err(format!(
                "{name}: parents {want:?}, but {got:?} in the concrete input"
            ));
        }
    }
    Ok(())
}

/// The translation of a partial input to cedarz's.
struct Low<'a> {
    p: &'a mut PInput<F>,
    holes: Vec<String>,
    sigma: Vec<Cell>,
}

impl Low<'_> {
    /// Record the next hole: its name and its concrete value.
    fn name(&mut self, name: &str, inst: Option<&Value>) {
        let c = match inst {
            Some(v) => {
                let t = self.p.value(v).unwrap();
                self.p.cell(t).unwrap()
            }
            // The entity does not exist in the concrete input, so its
            // attributes are never read on it.
            None => cedarx_kernel::exec::cbool(false),
        };
        self.holes.push(name.to_string());
        self.sigma.push(c);
    }

    fn pv(&mut self, pv: &PV, inst: Option<&Value>, path: &str) -> u32 {
        let t = match pv {
            PV::Known(v) => self.p.value(v).unwrap(),
            PV::Hole => {
                self.name(path, inst);
                self.p.hole()
            }
            PV::Rec(r) => {
                let im = match inst {
                    Some(Value::Record(m)) => Some(m),
                    _ => None,
                };
                let fs = self.fields(r, im, path);
                if r.tree {
                    let maybe: Vec<(Vec<u8>, u32)> = r
                        .maybe
                        .iter()
                        .map(|k| {
                            self.name(&format!("{path}.{k}"), im.and_then(|m| m.get(k)));
                            (k.as_bytes().to_vec(), self.p.hole())
                        })
                        .collect();
                    let (t, _) = self.p.maybe_record(fs, maybe);
                    for k in &r.maybe {
                        let there = im.is_some_and(|m| m.contains_key(k));
                        self.name(&format!("{path} has {k}"), Some(&Value::Bool(there)));
                    }
                    t
                } else if r.closed {
                    self.p.rec_of(fs)
                } else {
                    self.name(path, inst);
                    self.p.orec(fs)
                }
            }
        };
        assert_eq!(self.holes.len(), self.p.holes() as usize);
        t
    }

    fn fields(
        &mut self,
        r: &PRec,
        inst: Option<&BTreeMap<String, Value>>,
        path: &str,
    ) -> Vec<(Vec<u8>, u32)> {
        r.fields
            .iter()
            .map(|(k, f)| {
                let t = self.pv(f, inst.and_then(|m| m.get(k)), &format!("{path}.{k}"));
                (k.as_bytes().to_vec(), t)
            })
            .collect()
    }

    /// An entity table: the listed entries, and whether it is open. A table
    /// cannot be an `ite`: fields whose presence is unknown leave it open,
    /// and an absent one is then unknown.
    fn table(
        &mut self,
        r: &Option<PRec>,
        inst: Option<&BTreeMap<String, Value>>,
        path: &str,
    ) -> (Vec<(Vec<u8>, u32)>, bool) {
        match r {
            Some(r) => (self.fields(r, inst, path), !r.closed || r.tree),
            None => (Vec::new(), true),
        }
    }

    fn var(&mut self, u: &PUid, inst: &EntityUid, name: &str) -> u32 {
        let t = match u {
            PUid::Known(x) => self.p.uid(x).unwrap(),
            PUid::Typed(_) => {
                self.name(name, Some(&Value::EntityUid(inst.clone())));
                self.p.uidh(&inst.ty)
            }
            PUid::Unknown => {
                self.name(name, Some(&Value::EntityUid(inst.clone())));
                self.p.hole()
            }
        };
        assert_eq!(self.holes.len(), self.p.holes() as usize);
        t
    }
}

/// cedarz's partial input for the partial request `preq` and the partial
/// store `pstore`, in the segment of the concrete input (`ents`, `r`), with
/// the concrete store; and the names and concrete values of its holes.
#[allow(clippy::too_many_arguments)]
fn lower(
    preq: &PReq,
    pstore: &BTreeMap<String, PEnt>,
    by_uid: &BTreeMap<String, &cedarx::Entity>,
    ents: &[cedarx::Entity],
    r: &cedarx::Request,
    open_store: bool,
    zset: &cedarz::PolicySet<cedarx::kind::DecisionProgram>,
    cesc: &[u8],
) -> (PInput<F>, Concrete, Vec<String>, Vec<Cell>) {
    let (mut input, conc) = PInput::<F>::concrete(ents, r).unwrap();
    let mut lo = Low {
        p: &mut input,
        holes: Vec::new(),
        sigma: Vec::new(),
    };
    let principal = lo.var(&preq.principal, &r.principal, "principal");
    let action = lo.var(&preq.action, &r.action, "action");
    let resource = lo.var(&preq.resource, &r.resource, "resource");
    let rv = Value::Record(r.context.clone());
    let context = match &preq.context {
        None => lo.pv(&PV::Hole, Some(&rv), "context"),
        Some(cx) => lo.pv(&PV::Rec(cx.clone()), Some(&rv), "context"),
    };
    let mut pes = Vec::new();
    for (u, e) in pstore {
        let x = by_uid.get(u).copied();
        let mut pe = cedarz::entity(uid_key_bytes(&e.uid));
        pe.exists = e.exists;
        (pe.attrs, pe.attrs_open) = lo.table(&e.attrs, x.map(|x| &x.attrs), u);
        (pe.tags, pe.tags_open) = lo.table(&e.tags, x.map(|x| &x.tags), &format!("{u}.tags"));
        (pe.ancestors, pe.anc_open) = ancestors(pstore, open_store, e);
        pes.push(pe);
    }
    *lo.p.request_mut() = cedarz::PRequest {
        principal,
        action,
        resource,
        context,
    };
    lo.p.set_entities(pes);
    lo.p.store_mut().is_open = open_store;
    lo.p.set_schema(zset, cesc).unwrap();
    let (holes, sigma) = (lo.holes, lo.sigma);
    (input, conc, holes, sigma)
}

/// The ancestors of `u` in the partial store, and whether there may be
/// others: the closure of the listed parents. An unlisted entity has none
/// in a closed store, and unknown ones in an open store.
fn ancestors(store: &BTreeMap<String, PEnt>, open_store: bool, u: &PEnt) -> (Vec<Vec<u8>>, bool) {
    let mut seen = BTreeSet::new();
    let mut open = false;
    let mut todo = vec![u.clone()];
    while let Some(e) = todo.pop() {
        match &e.parents {
            None => open = true,
            Some((ps, o)) => {
                open |= *o;
                for p in ps {
                    if seen.insert(uid_key_bytes(p)) {
                        match store.get(&show_uid(p)) {
                            Some(pe) => todo.push(pe.clone()),
                            None => open |= open_store,
                        }
                    }
                }
            }
        }
    }
    (seen.into_iter().collect(), open)
}

/// A subterm that occurs more than once is named when its text is longer.
const SHARE_MIN: usize = 30;

/// The leaves of a run. For the full program, the slots that are not a
/// constant are listed one per line, then the policies that are true, and
/// those that are an error; the others are false.
fn leaves(out: &mut String, what: &str, run: &Run<F>, pr: &mut Pretty<'_, F>, ids: &[String]) {
    let Some(ls) = run.leaves.as_ref() else {
        writeln!(out, "{what}: no leaves (out of fuel or memory)").unwrap();
        return;
    };
    let decision = what == "decision";
    let n = ls.len();
    writeln!(
        out,
        "{what}: {n} {}",
        if n == 1 { "leaf" } else { "leaves" }
    )
    .unwrap();
    let mut roots = Vec::new();
    for l in ls {
        roots.push(l.guard);
        match &l.out {
            SOut::Done(r) => roots.extend(r),
            SOut::Ok(v) => roots.push(*v),
            SOut::Err(_) => {}
        }
    }
    let defs = pr.share(&roots, SHARE_MIN);
    if !defs.is_empty() {
        writeln!(out, "  where").unwrap();
        for (k, x) in defs {
            writeln!(out, "    {}", pr.definition(k, x)).unwrap();
        }
    }
    for (i, l) in ls.iter().enumerate() {
        writeln!(out, "  [{}] when {}", i + 1, pr.guard(l.guard)).unwrap();
        let res = match &l.out {
            SOut::Done(r) => r,
            SOut::Err(e) => {
                writeln!(out, "      => uncaught error {e:?}").unwrap();
                continue;
            }
            SOut::Ok(v) => {
                writeln!(out, "      => returns {}", pr.term(*v)).unwrap();
                continue;
            }
        };
        if decision {
            writeln!(out, "      => {}", pr.slot(res[0], true)).unwrap();
            continue;
        }
        let mut t = Vec::new();
        let mut errs = Vec::new();
        for (k, &x) in res.iter().enumerate() {
            let s = pr.slot(x, false);
            match s.as_str() {
                "false" => {}
                "true" => t.push(ids[k].clone()),
                e if e.starts_with("error ") => errs.push(format!("{}: {e}", ids[k])),
                _ => writeln!(out, "      {}: {s}", ids[k]).unwrap(),
            }
        }
        for e in errs {
            writeln!(out, "      {e}").unwrap();
        }
        let t = if t.is_empty() {
            "none".to_string()
        } else {
            t.join(", ")
        };
        writeln!(out, "      true: {t}; the others false").unwrap();
    }
}

/// Set the value at `path` (dot-separated) of the JSON object `o`; `null`
/// removes it.
fn set_path(o: &mut Json, path: &[&str], v: &Json) {
    let (last, init) = path.split_last().unwrap();
    let mut cur = o;
    for k in init {
        cur = &mut cur[*k];
    }
    let m = cur.as_object_mut().expect("an object");
    if v.is_null() {
        m.remove(*last);
    } else {
        m.insert(last.to_string(), v.clone());
    }
}

/// The concrete request of a case: the known parts of the partial request,
/// and the values of the `instance` for its unknowns.
fn instance_request(
    j: &Json,
    inst: &Json,
    schema: &cedar_policy::Schema,
) -> Res<cedar_policy::Request> {
    let var = |v: &str| -> Res<cedar_policy::EntityUid> {
        let u = match (
            j[format!("{v}_type")].as_str(),
            j[format!("{v}_eid")].as_str(),
            inst.get(v),
        ) {
            (Some(t), Some(e), None) => json!({"type": t, "id": e}),
            (_, None, Some(u)) => u.get("__entity").unwrap_or(u).clone(),
            _ => {
                return Err(format!(
                    "{v}: give the eid or an instance, not both or neither"
                ));
            }
        };
        cedar_policy::EntityUid::from_json(u.clone()).map_err(|e| format!("{u}: {e}"))
    };
    let action = match (j["action"].as_str(), inst.get("action")) {
        (Some(a), None) => a.parse().map_err(|e| format!("{a}: {e}"))?,
        (None, Some(u)) => {
            cedar_policy::EntityUid::from_json(u.get("__entity").unwrap_or(u).clone())
                .map_err(|e| format!("{u}: {e}"))?
        }
        _ => return Err("action: give it or an instance, not both or neither".to_string()),
    };
    let mut ctx = match inst.get("context") {
        Some(c) => c.clone(),
        None => j.get("context").cloned().unwrap_or(json!({})),
    };
    for (k, v) in inst.as_object().into_iter().flatten() {
        if let Some(p) = k.strip_prefix("context.") {
            set_path(&mut ctx, &p.split('.').collect::<Vec<_>>(), v);
        } else if !["principal", "action", "resource", "context"].contains(&k.as_str()) {
            return Err(format!("instance: unknown key {k}"));
        }
    }
    let c = cedar_policy::Context::from_json_value(ctx, Some((schema, &action)))
        .map_err(|e| e.to_string())?;
    cedar_policy::Request::new(var("principal")?, action, var("resource")?, c, Some(schema))
        .map_err(|e| e.to_string())
}

/// A JSON object with one key per line, each value on one line.
fn lines(j: &Json, pad: &str) -> String {
    let Some(o) = j.as_object() else {
        return serde_json::to_string(j).unwrap();
    };
    let ls: Vec<String> = o
        .iter()
        .map(|(k, v)| {
            format!(
                "{pad}  {}: {}",
                Json::String(k.clone()),
                serde_json::to_string(v).unwrap()
            )
        })
        .collect();
    format!("{{\n{}\n{pad}}}", ls.join(",\n"))
}

#[test]
fn catalog() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("catalog");
    let schema_text = read(&dir.join("schema.cedarschema"));
    let (schema, _) = cedar_policy::Schema::from_cedarschema_str(&schema_text).unwrap();
    let types = Types::new(&schema_text);
    let ps: cedar_policy::PolicySet = read(&dir.join("policies.cedar")).parse().unwrap();
    let mut policies = cedar_policy::PolicySet::new();
    for p in ps.policies() {
        let id = p.annotation("id").expect("every policy has an @id");
        policies
            .add(p.new_id(cedar_policy::PolicyId::new(id)))
            .unwrap();
    }
    let es =
        cedar_policy::Entities::from_json_str(&read(&dir.join("entities.json")), Some(&schema))
            .unwrap();
    let cj: Json = serde_json::from_str(&read(&dir.join("cases.json"))).unwrap();

    // Every case carries the compiled schema; the concrete store passes its checks.
    let c = compile(&schema, &policies, &es).unwrap();
    assert!(
        c.schema_ok,
        "entities.json passes the checks of the compiled schema"
    );
    let (zset, zdset, ents) = (&c.zset, &c.zdset, &c.ents);
    let ids: Vec<String> = zset
        .kernel_set()
        .ids
        .iter()
        .map(|b| String::from_utf8_lossy(b).to_string())
        .collect();
    let by_uid: BTreeMap<String, &cedarx::Entity> =
        ents.iter().map(|e| (show_uid(&e.uid), e)).collect();
    let unlisted_default = cj["unlisted_entities"]
        .as_str()
        .unwrap_or("unknown")
        .to_string();
    let cases = cj["cases"].as_array().unwrap();

    let mut out = String::new();
    let mut failures = Vec::new();
    writeln!(
        out,
        "The cedarz example catalog: {} cases on cedarz/catalog/{{schema.cedarschema, policies.cedar, entities.json}}.\n\
         Written by cedarz/tests/catalog.rs from cedarz/catalog/cases.json; to regenerate:\n\
         CEDARZ_BLESS=1 cargo test --release --features cedar --test catalog\n\
         The input format is in cedarz/catalog/README.md.\n\n\
         Reading it: ?{{P}} is the unknown value at P; exists(E) is \"E exists\"; raises(e, Err) is\n\
         \"evaluating e raises Err\". The VM writes the negation of a fact t as `t == false`, which, unlike\n\
         `!t`, is false when t is not a boolean; when t is the negation `!u` of a boolean u, it writes u.\n\
         $n names a subterm that occurs more than once in a program's leaves. A leaf applies when its\n\
         guard holds. In the decision program a leaf ends with ALLOW or DENY; in the full program,\n\
         with the status of each policy: true, false, or the error its evaluation raises. Each case\n\
         states which leaves hold on its concrete input, and checks them against cedarx.\n\n\
         Guards are terms, not Cedar: a read that would raise is false, and `&&` does not short-circuit,\n\
         so conjuncts may come in any order. Errors are the explicit raises(...) conditions the VM\n\
         forks on, and states that fault (a type error) are dropped; see \"Reading the output\" in\n\
         cedarz/catalog/README.md.\n\n\
         Every case's store carries the compiled schema's tables (cedarc --schema): where the store does\n\
         not say, the VM reads from them what holds of every entity of a type.\n\n\
         Policies, in the order of the full program's slots: {}.\n\
         Unlisted entities, unless a case says otherwise: {unlisted_default}.",
        cases.len(),
        ids.join(", "),
    )
    .unwrap();

    let mut vm = Vm::new();
    for (n, case) in cases.iter().enumerate() {
        let name = case["name"].as_str().unwrap();
        let fail = |m: String| -> ! { panic!("{name}: {m}") };
        let unlisted = case["unlisted_entities"]
            .as_str()
            .unwrap_or(&unlisted_default)
            .to_string();
        let open_store = match unlisted.as_str() {
            "unknown" => true,
            "absent" => false,
            s => fail(format!("unlisted_entities {s:?}")),
        };
        let rj = &case["request"];
        let preq = preq(&types, rj).unwrap_or_else(|e| fail(e));
        let ej: &[Json] = case["entities"].as_array().map_or(&[], Vec::as_slice);
        let mut overrides: Vec<PEnt> = ej
            .iter()
            .map(|e| pent(&types, e))
            .collect::<Res<_>>()
            .unwrap_or_else(|e| fail(e));
        let aj: &[Json] = case["absent_entities"]
            .as_array()
            .map_or(&[], Vec::as_slice);
        for a in aj {
            let u = uid_of_json(a).unwrap_or_else(|e| fail(e));
            if overrides.iter().any(|e| e.uid == u) {
                fail(format!("{} is listed and absent", show_uid(&u)));
            }
            overrides.push(absent_ent(u));
        }

        // the concrete input
        let empty = json!({});
        let inst = case.get("instance").unwrap_or(&empty);
        let creq = instance_request(rj, inst, &schema).unwrap_or_else(|e| fail(e));
        let r = cedar::request(&creq).unwrap();
        let check = || -> Res<()> {
            check_uid(&preq.principal, &r.principal, "principal")?;
            check_uid(&preq.action, &r.action, "action")?;
            check_uid(&preq.resource, &r.resource, "resource")?;
            if let Some(cx) = &preq.context {
                check_rec(cx, &r.context, "context")?;
            }
            for e in &overrides {
                check_ent(e, by_uid.get(&show_uid(&e.uid)).copied())?;
            }
            Ok(())
        };
        check().unwrap_or_else(|e| fail(format!("not consistent with the concrete input: {e}")));

        // the partial store: the concrete entities, but those the case lists
        let mut pstore: BTreeMap<String, PEnt> = ents
            .iter()
            .map(|e| (show_uid(&e.uid), known_ent(e)))
            .collect();
        for e in &overrides {
            pstore.insert(show_uid(&e.uid), e.clone());
        }

        // cedarx on the concrete input
        let (want_dec, want_full) = c.slots(&mut vm, &r);
        let allow = want_dec[0] == 1;

        // the partial input, in the segment of the concrete one
        let (input, conc, holes, sigma) = lower(
            &preq, &pstore, &by_uid, ents, &r, open_store, &c.zdset, &c.cesc,
        );

        writeln!(
            out,
            "\n== {} {name}\n{}",
            n + 1,
            case["about"].as_str().unwrap()
        )
        .unwrap();
        writeln!(out, "request: {}", lines(rj, "")).unwrap();
        if ej.is_empty() {
            writeln!(out, "entities: those of entities.json").unwrap();
        } else {
            writeln!(out, "entities: those of entities.json, but").unwrap();
            for e in ej {
                writeln!(out, "  {}", lines(e, "  ")).unwrap();
            }
        }
        if !aj.is_empty() {
            let us: Vec<String> = aj.iter().map(|a| a.to_string()).collect();
            writeln!(out, "absent entities: {}", us.join(", ")).unwrap();
        }
        if unlisted != unlisted_default {
            writeln!(out, "unlisted entities: {unlisted}").unwrap();
        }
        if !holes.is_empty() {
            let segs = Segs::new(input.segment(), &EMPTY, &EMPTY);
            let pr0 = Pretty::new(input.terms(), segs, &holes);
            let hs: Vec<String> = holes
                .iter()
                .zip(&sigma)
                .map(|(h, c)| format!("?{{{h}}} = {}", pr0.cell(*c)))
                .collect();
            writeln!(out, "concrete values: {}", hs.join(", ")).unwrap();
        }

        let input_m: PInput<SimpleIndex> = input.reindex();
        let mut held = Vec::new();
        for (what, run, li, want, run_m) in [
            (
                "decision",
                zdset.decide(&input),
                &zdset.program().lits,
                want_dec.clone(),
                zdset.decide(&input_m),
            ),
            (
                "full",
                zset.full(&input),
                &zset.program().lits,
                want_full.clone(),
                zset.full(&input_m),
            ),
        ] {
            let segs = Segs::new(input.segment(), li, &run.wk);
            let mut pr = Pretty::new(&run.terms, segs, &holes);
            leaves(&mut out, what, &run, &mut pr, &ids);
            if let Err(m) = same_runs(&run, &run_m) {
                failures.push(format!("{name} {what}: FastIndex and SimpleIndex: {m}"));
            }
            match check_leaves(&run, li, &input, &conc, &sigma, &want) {
                Ok(h) => held.push(format!(
                    "{what} {}",
                    h.iter()
                        .map(|i| format!("[{i}]"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )),
                Err(m) => {
                    failures.push(format!("{name} {what}: {m}"));
                    held.push(format!("{what}: MISMATCH, {m}"));
                }
            }
        }
        let dec = if allow { "ALLOW" } else { "DENY" };
        writeln!(
            out,
            "on the concrete input: cedarx gives {dec}; the leaves that hold are {}, with cedarx's results",
            held.join(" and ")
        )
        .unwrap();
    }

    if let Err(m) = compare_or_bless(&dir.join("expected.txt"), &out) {
        failures.push(m);
    }
    for f in &failures {
        eprintln!("FAIL {f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
}

/// Check that the report `out` equals the file at `path`, or with
/// `CEDARZ_BLESS` set, write it there.
fn compare_or_bless(path: &Path, out: &str) -> Res<()> {
    if std::env::var("CEDARZ_BLESS").is_ok_and(|v| !v.is_empty() && v != "0") {
        std::fs::write(path, out).unwrap();
        return Ok(());
    }
    let want = std::fs::read_to_string(path).unwrap_or_default();
    if want == out {
        return Ok(());
    }
    let got = std::env::temp_dir().join("cedarz-catalog.txt");
    std::fs::write(&got, out).unwrap();
    Err(format!(
        "the report differs from {}; it is in {} (CEDARZ_BLESS=1 to accept it)",
        path.display(),
        got.display()
    ))
}
