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

//! Fixtures for the differential test and the benchmark: a schema, a policy
//! set, entities, and generated requests.
//!
//! A fixture directory holds `schema.cedarschema`, `policy.cedar`,
//! `entities.json` and optionally `queries/*/*.json` (`{principal, action,
//! resource, context}`). Requests are every (principal, action, resource)
//! the schema allows, over the fixture's entities of the right types plus one
//! UID per type that is not an entity, with each context found in the queries
//! for that action, and the empty context. Requests that cedar-policy rejects
//! against the schema are dropped, so every request conforms to it.
//!
//! A policy set with templates gets generated links (`with_links`): per
//! template, the links over a few candidate uids that the Lean link check
//! (`cedarx-template-check --templates`) accepts, at most `MAX_LINKS`.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{
    Context, Entities, EntityId, EntityUid, PolicyId, PolicySet, Request, Schema, SlotId,
};

/// The `cedarc` binary that the tests of the command line run (`cli_diff`, `formats`): `$CEDARC`,
/// else the binary that `cargo build --release` in `cedarc/` writes in this repository, else
/// `cedarc` on `$PATH`. Everything else calls the `cedarc` library (`crate::compile_bytes`).
pub fn cedarc() -> PathBuf {
    if let Some(p) = std::env::var_os("CEDARC") {
        return PathBuf::from(p);
    }
    let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("../cedarc/target/release/cedarc");
    if built.exists() {
        built
    } else {
        PathBuf::from("cedarc")
    }
}

/// The inputs of `cedarc` in the `pb` format, the only format the Lean `cedarc` reads: the
/// protobuf `Schema` of a schema and the protobuf `PolicySet` of a policy set, each in a file.
pub struct PbInputs {
    pub schema: PathBuf,
    pub policies: PathBuf,
    /// The contents of the policies file. `cedarc` writes their SHA-256 as the input hash of
    /// the compiled policy set (`cedarc::metadata` of these bytes).
    pub policies_bytes: Vec<u8>,
}

impl PbInputs {
    /// Encodes `schema` and `policies`, and writes them to `<stem>.schema.pb` and
    /// `<stem>.policies.pb` in `dir`.
    pub fn write(
        dir: &Path,
        stem: &str,
        schema: &Schema,
        policies: &PolicySet,
    ) -> Result<PbInputs, String> {
        let s = schema.encode().map_err(|e| format!("schema: {e}"))?;
        let p = policies.encode().map_err(|e| format!("policies: {e}"))?;
        let inputs = PbInputs {
            schema: dir.join(format!("{stem}.schema.pb")),
            policies: dir.join(format!("{stem}.policies.pb")),
            policies_bytes: p,
        };
        std::fs::write(&inputs.schema, s).map_err(|e| e.to_string())?;
        std::fs::write(&inputs.policies, &inputs.policies_bytes).map_err(|e| e.to_string())?;
        Ok(inputs)
    }

    /// Returns the arguments of `cedarc` that compile these inputs to `out`: with `mode` `full` or
    /// `decision`, the policy set to a compiled policy set of that kind; with `schema`, the schema
    /// alone to a compiled schema.
    pub fn args(&self, mode: &str, out: &Path) -> Vec<String> {
        let s = self.schema.display().to_string();
        let o = out.display().to_string();
        match mode {
            "schema" => vec!["--schema".into(), s, o],
            _ => vec![
                "--schema".into(),
                s,
                "--policies".into(),
                self.policies.display().to_string(),
                format!("--{mode}"),
                o,
            ],
        }
    }

    /// Deletes the two files.
    pub fn remove(&self) {
        let _ = std::fs::remove_file(&self.schema);
        let _ = std::fs::remove_file(&self.policies);
    }
}

pub struct Fixture {
    pub name: String,
    pub schema: Schema,
    pub policies: PolicySet,
    pub entities: Entities,
    pub requests: Vec<Request>,
    /// The schema in Cedar syntax, as read.
    pub schema_text: String,
    /// The policies in Cedar syntax, as read (the `policy.cedar` file or the
    /// task's policies). `PolicySet::to_cedar` reorders policies and fails on
    /// links, so the original text is kept for the format-equivalence test.
    pub policies_text: String,
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The `cedar-example-use-cases` directory of a checkout of
/// [cedar-examples](https://github.com/cedar-policy/cedar-examples): `$CEDAR_EXAMPLES` names the
/// checkout. Its files are read in place, not copied into this repository.
pub fn examples_dir() -> Option<PathBuf> {
    let d = PathBuf::from(std::env::var_os("CEDAR_EXAMPLES")?).join("cedar-example-use-cases");
    d.is_dir().then_some(d)
}

/// The first of `names` that exists in `dir`.
fn pick(dir: &Path, names: &[&str]) -> PathBuf {
    names
        .iter()
        .map(|n| dir.join(n))
        .find(|p| p.exists())
        .unwrap_or_else(|| dir.join(names[0]))
}

/// The policies, schema and entities files of a fixture directory: `policy.cedar`,
/// `schema.cedarschema` and `entities.json` in `benches/`; `policies.cedar`,
/// `policies.cedarschema` and `entities.json` in cedar-examples.
fn case_files(dir: &Path) -> (PathBuf, PathBuf, PathBuf) {
    (
        pick(dir, &["policy.cedar", "policies.cedar"]),
        pick(dir, &["schema.cedarschema", "policies.cedarschema"]),
        dir.join("entities.json"),
    )
}

/// The name of a fixture directory: its name in `benches/`; in cedar-examples, its path below
/// `examples_dir` without a final `/static` (`hotel_chains`, `hotel_chains/templated`).
pub fn case_name(dir: &Path) -> String {
    if let Some(rel) = examples_dir().and_then(|e| dir.strip_prefix(&e).ok().map(Path::to_path_buf))
    {
        let n = rel.to_string_lossy().to_string();
        return n.strip_suffix("/static").map(str::to_string).unwrap_or(n);
    }
    dir.file_name().unwrap().to_string_lossy().to_string()
}

/// The use cases of cedar-examples that are not fixtures, because cedar-policy rejects their
/// entities against their schema: in `document_cloud`, `Document::"alice_public"` has a
/// `manageACL` of type `Document` where the schema declares `DocumentShare`; in
/// `github_example`, the entity type `Organization` is not in the schema.
const EXAMPLES_SKIPPED: [&str; 2] = ["document_cloud", "github_example"];

/// Fixture directories: the repository's `benches/*` that have a schema and no
/// `request.json`, and the use cases of cedar-examples (`examples_dir`; a use case with
/// `static` and `templated` versions gives both), in the order of their names. Those of
/// `benches/` with a `request.json` hold one request each, for the benchmark
/// (`examples/bench.rs`).
pub fn fixture_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Ok(rd) = std::fs::read_dir(repo_root().join("benches")) {
        for e in rd.flatten() {
            let p = e.path();
            if p.join("schema.cedarschema").exists() && !p.join("request.json").exists() {
                dirs.push(p);
            }
        }
    }
    if let Some(ex) = examples_dir()
        && let Ok(rd) = std::fs::read_dir(&ex)
    {
        for e in rd.flatten() {
            let p = e.path();
            if EXAMPLES_SKIPPED.iter().any(|n| p.ends_with(n)) {
                continue;
            }
            for d in [p.clone(), p.join("static"), p.join("templated")] {
                if d.join("policies.cedarschema").exists() {
                    dirs.push(d);
                }
            }
        }
    }
    dirs.sort_by_key(|d| case_name(d));
    dirs
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The name, schema text, schema, policies text, policies and entities of the
/// fixture directory `dir`.
fn read_case(dir: &Path) -> (String, String, Schema, String, PolicySet, Entities) {
    let name = case_name(dir);
    let (pfile, sfile, efile) = case_files(dir);
    let schema_text = read(&sfile);
    let (schema, _) = Schema::from_cedarschema_str(&schema_text)
        .unwrap_or_else(|e| panic!("{name}: schema: {e:?}"));
    let policies_text = read(&pfile);
    let policies =
        PolicySet::from_str(&policies_text).unwrap_or_else(|e| panic!("{name}: policies: {e:?}"));
    let entities = Entities::from_json_str(&read(&efile), Some(&schema))
        .unwrap_or_else(|e| panic!("{name}: entities: {e:?}"));
    (name, schema_text, schema, policies_text, policies, entities)
}

pub fn load(dir: &Path, max_requests: usize) -> Fixture {
    let (name, schema_text, schema, policies_text, policies, entities) = read_case(dir);
    let policies =
        with_links(&schema, &entities, policies).unwrap_or_else(|e| panic!("{name}: links: {e}"));

    let contexts = query_contexts(dir);
    let requests = generate(&schema, &entities, &contexts, max_requests);
    Fixture {
        name,
        schema,
        policies,
        entities,
        requests,
        schema_text,
        policies_text,
    }
}

/// The contexts of the requests in `dir/queries/*/*.json` (`benches/`) and in
/// `dir/ALLOW/*.json` and `dir/DENY/*.json` (cedar-examples), by action.
fn query_contexts(dir: &Path) -> BTreeMap<String, Vec<serde_json::Value>> {
    let mut contexts: BTreeMap<String, Vec<serde_json::Value>> = BTreeMap::new();
    let mut subs: Vec<PathBuf> = vec![dir.join("ALLOW"), dir.join("DENY")];
    if let Ok(rd) = std::fs::read_dir(dir.join("queries")) {
        subs.extend(rd.flatten().map(|e| e.path()));
    }
    {
        let mut files = Vec::new();
        for sub in subs {
            if let Ok(rd2) = std::fs::read_dir(&sub) {
                files.extend(
                    rd2.flatten()
                        .map(|f| f.path())
                        .filter(|f| f.extension().is_some_and(|e| e == "json")),
                );
            }
        }
        files.sort();
        for f in files {
            let q: serde_json::Value = serde_json::from_str(&read(&f)).unwrap();
            let a = q["action"].as_str().unwrap().to_string();
            contexts.entry(a).or_default().push(q["context"].clone());
        }
    }
    contexts
}

/// Every (principal, action, resource) the schema allows, over the entities of
/// the right types plus one UID per type that is not an entity, with each
/// context of `contexts` for that action and the empty context, up to
/// `max_requests`. Requests cedar-policy rejects against the schema are dropped.
pub fn generate(
    schema: &Schema,
    entities: &Entities,
    contexts: &BTreeMap<String, Vec<serde_json::Value>>,
    max_requests: usize,
) -> Vec<Request> {
    // Entities by type, plus a UID that is not an entity.
    let mut by_type: BTreeMap<String, BTreeSet<EntityUid>> = BTreeMap::new();
    for e in entities.iter() {
        let u = e.uid();
        by_type
            .entry(u.type_name().to_string())
            .or_default()
            .insert(u);
    }
    let missing = |t: &cedar_policy::EntityTypeName| {
        EntityUid::from_type_name_and_id(t.clone(), EntityId::new(MISSING))
    };

    let mut requests = Vec::new();
    let mut actions: Vec<EntityUid> = schema.actions().cloned().collect();
    actions.sort();
    'outer: for a in &actions {
        let mut ctxs: Vec<Context> = vec![Context::empty()];
        for c in contexts.get(&a.to_string()).into_iter().flatten() {
            match Context::from_json_value(c.clone(), Some((schema, a))) {
                Ok(c) => ctxs.push(c),
                Err(e) if std::env::var_os("FIXTURE_DEBUG").is_some() => {
                    eprintln!("{a}: context {c}: {e}")
                }
                Err(_) => {}
            }
        }
        let uids = |ts: Option<Vec<&cedar_policy::EntityTypeName>>| -> Vec<EntityUid> {
            let mut v = Vec::new();
            // The schema gives the types in hash order; sort them, so that the
            // requests, and those kept under `max_requests`, do not change
            // from run to run.
            let mut ts = ts.unwrap_or_default();
            ts.sort_by_cached_key(|t| t.to_string());
            for t in ts {
                v.extend(by_type.get(&t.to_string()).into_iter().flatten().cloned());
                v.push(missing(t));
            }
            v
        };
        let ps = uids(schema.principals_for_action(a).map(|i| i.collect()));
        let rs = uids(schema.resources_for_action(a).map(|i| i.collect()));
        for p in &ps {
            for r in &rs {
                for c in &ctxs {
                    if let Ok(req) =
                        Request::new(p.clone(), a.clone(), r.clone(), c.clone(), Some(schema))
                    {
                        requests.push(req);
                        if requests.len() >= max_requests {
                            break 'outer;
                        }
                    }
                }
            }
        }
    }
    requests
}

/// The common types and the first value of each enumerated entity type of a
/// schema, by qualified name.
struct Named {
    common: BTreeMap<String, serde_json::Value>,
    entities: BTreeSet<String>,
    enums: BTreeMap<String, String>,
}

fn extension(name: &str) -> Option<serde_json::Value> {
    let (f, a) = match name {
        "decimal" => ("decimal", "1.0"),
        "ipaddr" => ("ip", "10.0.0.1"),
        "datetime" => ("datetime", "2024-01-01"),
        "duration" => ("duration", "1h"),
        _ => return None,
    };
    Some(serde_json::json!({"__extn": {"fn": f, "arg": a}}))
}

/// A value of a JSON-schema type (`ty`), for a generated context: the required
/// attributes of a record, `b` for booleans, an empty set, the first value of an
/// enumerated entity type, and a UID that is not an entity for another entity
/// type. `None` if the type is not understood.
fn value_of(
    ty: &serde_json::Value,
    nm: &Named,
    ns: &str,
    b: bool,
    depth: usize,
) -> Option<serde_json::Value> {
    use serde_json::{Value, json};
    if depth > 16 {
        return None;
    }
    let t = ty["type"].as_str()?;
    // Cedar's resolution: a common type, then an entity type, of the namespace
    // or as written; then a built-in type.
    let named = |n: &str| -> Option<Value> {
        let q = if ns.is_empty() || n.contains("::") {
            n.to_string()
        } else {
            format!("{ns}::{n}")
        };
        if let Some(c) = nm.common.get(&q).or_else(|| nm.common.get(n)) {
            return value_of(c, nm, ns, b, depth + 1);
        }
        let ety = [q.clone(), n.to_string()]
            .into_iter()
            .find(|e| nm.entities.contains(e));
        match ety {
            Some(e) => {
                let id = nm.enums.get(&e).cloned().unwrap_or_else(|| MISSING.into());
                Some(json!({"__entity": {"type": e, "id": id}}))
            }
            None => match n.strip_prefix("__cedar::").unwrap_or(n) {
                "Boolean" | "Bool" => Some(Value::Bool(b)),
                "Long" => Some(json!(1)),
                "String" => Some(json!("a")),
                _ => extension(n),
            },
        }
    };
    match t {
        "Boolean" => Some(Value::Bool(b)),
        "Long" => Some(json!(1)),
        "String" => Some(json!("a")),
        "Set" => Some(json!([])),
        "Entity" => named(ty["name"].as_str()?),
        "EntityOrCommon" => named(ty["name"].as_str()?),
        "Extension" => extension(ty["name"].as_str()?),
        "Record" => {
            let mut m = serde_json::Map::new();
            for (k, v) in ty["attributes"].as_object()? {
                if v["required"].as_bool().unwrap_or(true) {
                    m.insert(k.clone(), value_of(v, nm, ns, b, depth + 1)?);
                }
            }
            Some(Value::Object(m))
        }
        n => named(n),
    }
}

/// Two contexts per action of a Cedar schema, built from its context type
/// (`value_of`, with booleans `true`, then `false`), keyed as `EntityUid`
/// prints the action.
pub fn schema_contexts(schema: &str) -> BTreeMap<String, Vec<serde_json::Value>> {
    let mut out: BTreeMap<String, Vec<serde_json::Value>> = BTreeMap::new();
    let Ok((frag, _)) = cedar_policy::SchemaFragment::from_cedarschema_str(schema) else {
        return out;
    };
    let Ok(j) = frag.to_json_value() else {
        return out;
    };
    let mut nm = Named {
        common: BTreeMap::new(),
        entities: BTreeSet::new(),
        enums: BTreeMap::new(),
    };
    for (ns, body) in j.as_object().into_iter().flatten() {
        let q = |n: &String| {
            if ns.is_empty() {
                n.clone()
            } else {
                format!("{ns}::{n}")
            }
        };
        for (n, ty) in body["commonTypes"].as_object().into_iter().flatten() {
            nm.common.insert(q(n), ty.clone());
        }
        for (n, et) in body["entityTypes"].as_object().into_iter().flatten() {
            nm.entities.insert(q(n));
            if let Some(v) = et["enum"]
                .as_array()
                .and_then(|a| a.first())
                .and_then(|v| v.as_str())
            {
                nm.enums.insert(q(n), v.to_string());
            }
        }
    }
    for (ns, body) in j.as_object().into_iter().flatten() {
        for (a, def) in body["actions"].as_object().into_iter().flatten() {
            let ctx = &def["appliesTo"]["context"];
            if ctx.is_null() {
                continue;
            }
            let key = if ns.is_empty() {
                format!("Action::{a:?}")
            } else {
                format!("{ns}::Action::{a:?}")
            };
            for b in [true, false] {
                if let Some(v) = value_of(ctx, &nm, ns, b, 0) {
                    out.entry(key.clone()).or_default().push(v);
                }
            }
        }
    }
    out
}

/// The `corpus/` directory of cedar-benchmarking (in
/// [cedar-spec](https://github.com/cedar-policy/cedar-spec)): `$CEDAR_BENCHMARKING_CORPUS`, if it
/// has a `tasks.json`. Its files are read in place, not copied into this repository.
pub fn benchmarking_dir() -> Option<PathBuf> {
    let d = PathBuf::from(std::env::var_os("CEDAR_BENCHMARKING_CORPUS")?);
    d.join("tasks.json").exists().then_some(d)
}

/// The `tasks.json` directory and the name prefix of the task source that `case` (`cbm/<task>`)
/// belongs to: `benchmarking_dir` and `cbm/`.
pub fn task_source(case: &str) -> Option<(PathBuf, &'static str)> {
    if case.starts_with("cbm/") {
        Some((
            benchmarking_dir().expect("no cedar-benchmarking corpus"),
            "cbm/",
        ))
    } else {
        None
    }
}

/// The bytes of the policy, schema and entities files of a `tasks.json` task (the entities
/// file is `None` if the task has none), or `None` if the task has no policy or schema file
/// or a file cannot be read.
type CaseFiles = (Vec<u8>, Vec<u8>, Option<Vec<u8>>);

fn task_files(dir: &Path, t: &serde_json::Value) -> Option<CaseFiles> {
    let rd = |k: &str| t[k].as_str().and_then(|f| std::fs::read(dir.join(f)).ok());
    let entities = match t["entities_file"].as_str() {
        None => None,
        Some(_) => Some(rd("entities_file")?),
    };
    Some((rd("policy_file")?, rd("cedar_schema_file")?, entities))
}

/// The cedar-benchmarking tasks (`benchmarking_dir`) with a Cedar schema, as `cbm/<task>`
/// cases (`load_tasks`): the entities file of the task and
/// requests generated from the schema, not cedar-benchmarking's own requests (those come
/// from `cedar-policy-generators`). A task whose policy, schema and entities files have the
/// same bytes as those of a `benches/` fixture or an earlier `cbm/` task is
/// returned as `Err((name, "same files as <case>"))`. `seen` are the files of the cases
/// already listed.
fn benchmarking_cases(
    max_requests: usize,
    mut seen: Vec<(String, CaseFiles)>,
) -> Vec<Result<Fixture, (String, String)>> {
    let Some(dir) = benchmarking_dir() else {
        return Vec::new();
    };
    let list: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(dir.join("tasks.json")).unwrap()).unwrap();
    let mut dup: HashMap<String, String> = HashMap::new();
    for t in list.as_array().into_iter().flatten() {
        let name = format!("cbm/{}", t["name"].as_str().unwrap());
        let Some(files) = task_files(&dir, t) else {
            continue;
        };
        if let Some((n, _)) = seen.iter().find(|(_, f)| *f == files) {
            dup.insert(name, n.clone());
        } else {
            seen.push((name, files));
        }
    }
    load_tasks(&dir, "cbm/", max_requests)
        .into_iter()
        .map(|r| match r {
            Ok(f) => match dup.get(&f.name) {
                Some(n) => Err((f.name, format!("same files as {n}"))),
                None => match store_layouts_agree(&f) {
                    Ok(()) => Ok(f),
                    Err(e) => Err((f.name, e)),
                },
            },
            e => e,
        })
        .collect()
}

/// Whether `UncheckedStore::from_json` and `from_protobuf` of the entities of `f`, and
/// `cedarx::cedar::store_direct`, build the same store as `cedarx::cedar::store` (which encodes
/// the entities as protobuf), up to the order of set elements (`UncheckedStore::canonical`).
/// If an entity has a set of extension values, `store_direct` lists the elements in the order of
/// `EvalResult` (the string of the value, so `"103.0.0.1/32"` before `"17.0.0.1/32"`) and the JSON
/// and protobuf writers in the order of the values, so the arenas differ in bytes. `bench.rs` and
/// `tests/differential.rs` accept that difference and check the decisions on both stores.
fn store_layouts_agree(f: &Fixture) -> Result<(), String> {
    let store = cedarx::cedar::store(&f.entities).map_err(|e| e.to_string())?;
    let mut json = Vec::new();
    f.entities
        .write_to_json(&mut json)
        .map_err(|e| e.to_string())?;
    let json = String::from_utf8(json).map_err(|e| e.to_string())?;
    let from_json = cedarx::UncheckedStore::from_json(&json).map_err(|e| e.to_string())?;
    let pb = f.entities.encode().map_err(|e| e.to_string())?;
    let from_pb = cedarx::UncheckedStore::from_protobuf(&pb).map_err(|e| e.to_string())?;
    let direct = cedarx::cedar::store_direct(&f.entities).map_err(|e| e.to_string())?;
    if from_json.canonical() == store.canonical()
        && from_pb.canonical() == store.canonical()
        && direct.canonical() == store.canonical()
    {
        Ok(())
    } else {
        Err("entity store from JSON/protobuf differs from cedar::store".to_string())
    }
}

/// The `cbm/` cases of `cases`: `benchmarking_cases` against the `fixture_dirs`.
pub fn load_benchmarking(max_requests: usize) -> Vec<Result<Fixture, (String, String)>> {
    benchmarking_cases(max_requests, listed_files())
}

/// The files of the cases `fixture_dirs` lists, by case name.
fn listed_files() -> Vec<(String, CaseFiles)> {
    let mut out = Vec::new();
    for d in fixture_dirs() {
        let (pf, sf, ef) = case_files(&d);
        if let (Ok(p), Ok(s)) = (std::fs::read(pf), std::fs::read(sf)) {
            out.push((case_name(&d), (p, s, std::fs::read(ef).ok())));
        }
    }
    out
}

/// The tasks of a `tasks.json` directory (cedar-benchmarking's `corpus/`) that
/// have a Cedar schema, as fixtures named `<prefix><task name>`: the policy file,
/// the schema, the entities file if the task has one (with the schema's action
/// entities either way),
/// and generated requests; the templates of the policy file get links
/// (`with_links`). A task whose files do not parse, or whose links cannot be
/// generated, is returned as `Err((name, reason))`.
pub fn load_tasks(
    tasks: &Path,
    prefix: &str,
    max_requests: usize,
) -> Vec<Result<Fixture, (String, String)>> {
    let Ok(text) = std::fs::read_to_string(tasks.join("tasks.json")) else {
        return Vec::new();
    };
    let list: serde_json::Value = serde_json::from_str(&text).unwrap();
    let mut out = Vec::new();
    for t in list.as_array().into_iter().flatten() {
        let name = format!("{prefix}{}", t["name"].as_str().unwrap());
        let Some(sf) = t["cedar_schema_file"].as_str() else {
            continue;
        };
        let file = |k: &str| -> Result<Option<String>, String> {
            match t[k].as_str() {
                None => Ok(None),
                Some(f) => std::fs::read_to_string(tasks.join(f))
                    .map(Some)
                    .map_err(|e| format!("{f}: {e}")),
            }
        };
        let r = (|| -> Result<Fixture, String> {
            let stext =
                std::fs::read_to_string(tasks.join(sf)).map_err(|e| format!("{sf}: {e}"))?;
            let (schema, _) =
                Schema::from_cedarschema_str(&stext).map_err(|e| format!("schema: {e}"))?;
            let ptext = file("policy_file")?.unwrap_or_default();
            let policies = PolicySet::from_str(&ptext).map_err(|e| format!("policies: {e}"))?;
            let entities = match file("entities_file")? {
                Some(j) => Entities::from_json_str(&j, Some(&schema))
                    .map_err(|e| format!("entities: {e}"))?,
                // No entities file: only the action entities and their hierarchy,
                // which the schema defines.
                None => Entities::from_json_str("[]", Some(&schema))
                    .map_err(|e| format!("entities: {e}"))?,
            };
            let policies = with_links(&schema, &entities, policies)?;
            let requests = generate(&schema, &entities, &schema_contexts(&stext), max_requests);
            Ok(Fixture {
                name: name.clone(),
                schema,
                policies,
                entities,
                requests,
                schema_text: stext,
                policies_text: ptext,
            })
        })();
        out.push(r.map_err(|e| (name, e)));
    }
    out
}

/// The Lean executable `name`: `$var`, else the one `lake build <name>` writes in `spec/`.
pub fn lean_exe(var: &str, name: &str) -> PathBuf {
    match std::env::var_os(var) {
        Some(p) => PathBuf::from(p),
        None => repo_root().join("spec/.lake/build/bin").join(name),
    }
}

/// `lean_exe(var, name)`, asserted to exist.
pub fn require_lean_exe(var: &str, name: &str) -> PathBuf {
    let p = lean_exe(var, name);
    assert!(
        p.exists(),
        "{} not found: run `lake build {name}` in spec/",
        p.display()
    );
    p
}

/// The Lean link checker, `cedarx-template-check` (or `$CEDARX_TEMPLATE_CHECK`).
pub fn template_checker() -> PathBuf {
    lean_exe("CEDARX_TEMPLATE_CHECK", "cedarx-template-check")
}

/// The most links `with_links` makes per template.
pub const MAX_LINKS: usize = 64;

/// The most entities of one type among the candidates of `with_links`.
const PER_TYPE: usize = 2;

/// The most candidate uids of `with_links`: a template with two slots is
/// checked on every pair.
const MAX_CANDIDATES: usize = 40;

/// The eid of the uid per type that is not an entity, the one the requests use
/// (`generate`), so that links to it are satisfied by some requests.
const MISSING: &str = "__not_an_entity__";

/// A template, the slot environment of a candidate link of it, and whether the link check accepts it.
pub type LinkCandidate = (PolicyId, HashMap<SlotId, EntityUid>, bool);

/// The candidate links of the templates of `policies`, as the Lean link check
/// (`linkValid`, `cedarx-template-check --templates`) prints them: for each
/// template, in the order of their ids, each slot environment over the
/// candidate uids, with whether the check accepts it. The candidates are, for
/// each entity type of the schema in the order of their names, its first
/// `PER_TYPE` entities (by uid, those whose eid prints without escapes), then a
/// uid that is not an entity (eid `MISSING`), at most `MAX_CANDIDATES` in all,
/// then the uids of `extra`. Empty for a set without templates.
pub fn link_candidates(
    schema: &Schema,
    entities: &Entities,
    policies: &PolicySet,
    extra: &[EntityUid],
) -> Result<Vec<LinkCandidate>, String> {
    let mut tpls: Vec<cedar_policy::Template> = policies.templates().cloned().collect();
    if tpls.is_empty() {
        return Ok(Vec::new());
    }
    tpls.sort_by_key(|t| t.id().to_string());
    let plain = |s: &str| {
        !s.is_empty()
            && s.chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-' || c == '.')
    };
    let mut by_type: BTreeMap<String, BTreeSet<EntityUid>> = BTreeMap::new();
    for e in entities.iter() {
        let u = e.uid();
        if plain(u.id().unescaped()) {
            by_type
                .entry(u.type_name().to_string())
                .or_default()
                .insert(u);
        }
    }
    let mut types: Vec<&cedar_policy::EntityTypeName> = schema.entity_types().collect();
    types.sort_by_cached_key(|t| t.to_string());
    let mut cands: Vec<EntityUid> = Vec::new();
    for t in types {
        cands.extend(
            by_type
                .get(&t.to_string())
                .into_iter()
                .flatten()
                .take(PER_TYPE)
                .cloned(),
        );
        cands.push(EntityUid::from_type_name_and_id(
            t.clone(),
            EntityId::new(MISSING),
        ));
    }
    cands.truncate(MAX_CANDIDATES);
    cands.extend(extra.iter().cloned());

    // The check reads the templates under the ids `t<i>`: an id may hold spaces.
    let mut check = PolicySet::new();
    for (i, t) in tpls.iter().enumerate() {
        check
            .add_template(t.new_id(PolicyId::new(format!("t{i}"))))
            .map_err(|e| e.to_string())?;
    }
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cedarx-links-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let vr = dir.join("vr.pb");
    let ps = dir.join("ps.pb");
    let empty = PolicySet::new();
    let vbytes = cedarx::cedar::validation_request(schema, &empty).map_err(|e| e.to_string())?;
    std::fs::write(&vr, vbytes).map_err(|e| e.to_string())?;
    std::fs::write(&ps, check.encode().map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    let exe = template_checker();
    let out = std::process::Command::new(&exe)
        .arg("--templates")
        .arg(&vr)
        .arg(&ps)
        .args(cands.iter().map(|u| u.to_string()))
        .output();
    let _ = std::fs::remove_dir_all(&dir);
    let out = out.map_err(|e| format!("running {}: {e}", exe.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() || !stdout.lines().any(|l| l.starts_with("summary ")) {
        return Err(format!(
            "{}: {}",
            exe.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let mut res = Vec::new();
    for l in stdout.lines().filter(|l| l.starts_with("link ")) {
        let mut it = l.split_whitespace().skip(1);
        let i: usize = it
            .next()
            .and_then(|t| t.strip_prefix('t')?.parse().ok())
            .ok_or(l)?;
        let mut vals = HashMap::new();
        let mut accepted = false;
        for tok in it {
            let (k, v) = tok.split_once('=').ok_or(l)?;
            match k {
                "?principal" | "?resource" => {
                    let slot = if k == "?principal" {
                        SlotId::principal()
                    } else {
                        SlotId::resource()
                    };
                    vals.insert(slot, v.parse::<EntityUid>().map_err(|e| e.to_string())?);
                }
                "accepted" => accepted = v == "true",
                _ => {}
            }
        }
        res.push((tpls[i].id().clone(), vals, accepted));
    }
    Ok(res)
}

/// `policies` with links of its templates: for each template, in the order of
/// their ids, the candidate links (`link_candidates`) that the Lean link check
/// accepts, in the order it prints them, at most `MAX_LINKS`, linked with
/// `PolicySet::link` and named `<template id>#<k>`. A set without templates is
/// returned as is.
pub fn with_links(
    schema: &Schema,
    entities: &Entities,
    policies: PolicySet,
) -> Result<PolicySet, String> {
    let cands = link_candidates(schema, entities, &policies, &[])?;
    let mut out = policies;
    let mut count: HashMap<PolicyId, usize> = HashMap::new();
    for (tid, vals, accepted) in cands {
        let c = count.entry(tid.clone()).or_default();
        if !accepted || *c >= MAX_LINKS {
            continue;
        }
        out.link(tid.clone(), PolicyId::new(format!("{tid}#{c}")), vals)
            .map_err(|e| format!("link of {tid}: {e}"))?;
        *c += 1;
    }
    Ok(out)
}

/// The fixtures of the Lean VM benchmark (`spec/Bench/Main.lean`): `benches/*` with one request
/// each (`request.json`).
pub const SINGLE: [&str; 6] = [
    "scope_eq",
    "hierarchy_in",
    "abac_when",
    "acl_scan",
    "large_context",
    "large_hierarchy",
];

/// A fixture with one request, `request.json` (`{principal, action, resource, context}`).
pub fn load_single(dir: &Path) -> Fixture {
    let (name, schema_text, schema, policies_text, policies, entities) = read_case(dir);
    let q: serde_json::Value = serde_json::from_str(&read(&dir.join("request.json"))).unwrap();
    let a: EntityUid = q["action"].as_str().unwrap().parse().unwrap();
    let ctx = Context::from_json_value(q["context"].clone(), Some((&schema, &a))).unwrap();
    let req = Request::new(
        q["principal"].as_str().unwrap().parse().unwrap(),
        a,
        q["resource"].as_str().unwrap().parse().unwrap(),
        ctx,
        Some(&schema),
    )
    .unwrap();
    Fixture {
        name,
        schema,
        policies,
        entities,
        requests: vec![req],
        schema_text,
        policies_text,
    }
}

/// The fixture `benches/<name>`: `load_single` if it has a `request.json`, else `load`.
pub fn load_named(name: &str, max_requests: usize) -> Fixture {
    let mut dir = repo_root().join("benches").join(name);
    if !dir.exists()
        && let Some(d) = fixture_dirs().into_iter().find(|d| case_name(d) == name)
    {
        dir = d;
    }
    if dir.join("request.json").exists() {
        load_single(&dir)
    } else {
        load(&dir, max_requests)
    }
}

/// The `fixture_dirs`, then the cedar-benchmarking tasks if present (`benchmarking_dir`, named `cbm/<task>`, `benchmarking_cases`), each with
/// at most `max_requests` requests.
pub fn cases(max_requests: usize) -> Vec<Result<Fixture, (String, String)>> {
    let mut cases: Vec<Result<Fixture, (String, String)>> = fixture_dirs()
        .iter()
        .map(|d| Ok(load(d, max_requests)))
        .collect();
    cases.extend(load_benchmarking(max_requests));
    cases
}

/// The number of cases the differential tests of `cedarc` expect from `bench_cases` with the
/// cedar-examples (`$CEDAR_EXAMPLES`) and the cedar-benchmarking corpus
/// (`$CEDAR_BENCHMARKING_CORPUS`) present: the 6 `SINGLE` fixtures, the 23 `fixture_dirs` (16 of
/// `benches/` and 7 of cedar-examples) and the 26 `cbm/` tasks that load (28 tasks, less 2
/// without a schema, which `load_tasks` skips).
pub const EXPECTED_BENCH_CASES: usize = 55;

/// The cases of the benchmarks (`examples/`), in order: the `SINGLE` fixtures, then `cases`.
pub fn bench_cases(max_requests: usize) -> Vec<Result<Fixture, (String, String)>> {
    let benches = repo_root().join("benches");
    let mut out: Vec<Result<Fixture, (String, String)>> = SINGLE
        .iter()
        .map(|n| Ok(load_single(&benches.join(n))))
        .collect();
    out.extend(cases(max_requests));
    out
}

/// `bench_cases` for the differential tests, which fail on a case that does not load: without
/// the `cbm/` tasks that are skipped on purpose (`benchmarking_cases`: the same files as another
/// case, or a store that `store_layouts_agree` rejects), printed to stderr. Any other
/// `Err` stays in the list.
pub fn tested_cases(max_requests: usize) -> Vec<Result<Fixture, (String, String)>> {
    bench_cases(max_requests)
        .into_iter()
        .filter(|r| match r {
            Err((n, e))
                if n.starts_with("cbm/")
                    && (e.starts_with("same files as ")
                        || e.starts_with("entity store from JSON/protobuf differs")) =>
            {
                eprintln!("skipped {n}: {e}");
                false
            }
            _ => true,
        })
        .collect()
}

impl Fixture {
    /// The compiled policy sets of kind full and of kind decision that `cedarc` compiles.
    pub fn artifacts(&self) -> Result<(Vec<u8>, Vec<u8>), crate::Error> {
        use crate::compile_bytes;
        use cedarx::kind;
        let full = compile_bytes::<kind::FullProgram>(&self.schema, &self.policies)?;
        Ok((
            full,
            compile_bytes::<kind::DecisionProgram>(&self.schema, &self.policies)?,
        ))
    }

    /// The store and the loaded requests, with the `cedar` conversions.
    pub fn packed(&self) -> (cedarx::UncheckedStore, Vec<cedarx::LoadedRequest>) {
        use cedarx::{LoadedRequest, cedar};
        let store = cedar::store(&self.entities).unwrap();
        let packed = self
            .requests
            .iter()
            .map(|r| LoadedRequest::new(&cedar::request(r).unwrap()).unwrap())
            .collect();
        (store, packed)
    }
}

/// An `AuthorizationRequest` (`request = 1; policies = 2; entities = 3`) of encoded messages.
pub fn authorization_request(req: &[u8], policies: &[u8], entities: &[u8]) -> Vec<u8> {
    let mut m = Vec::new();
    pb_field(&mut m, 1, req);
    pb_field(&mut m, 2, policies);
    pb_field(&mut m, 3, entities);
    m
}

/// Append a length-delimited protobuf field (wire type 2): its key, its length, its bytes.
pub fn pb_field(out: &mut Vec<u8>, num: u64, bytes: &[u8]) {
    let mut put = |mut x: u64| {
        while x >= 0x80 {
            out.push((x as u8) | 0x80);
            x >>= 7;
        }
        out.push(x as u8);
    };
    put((num << 3) | 2);
    put(bytes.len() as u64);
    out.extend_from_slice(bytes);
}

/// xorshift64*.
pub struct Rng(pub u64);

impl Rng {
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())].clone()
    }
    pub fn coin(&mut self) -> bool {
        self.next() & 1 == 1
    }
    pub fn subset<T: Clone>(&mut self, xs: &[T]) -> Vec<T> {
        xs.iter().filter(|_| self.coin()).cloned().collect()
    }
}

/// Mean ns per call of `f(i)`, `i` cycling through `0..n`, over about `budget`: the number of
/// calls is calibrated on `budget / 20`, then timed over 20 times as many.
pub fn time(budget: std::time::Duration, n: usize, mut f: impl FnMut(usize)) -> f64 {
    use std::time::Instant;
    let mut iters = 1u64;
    loop {
        let t = Instant::now();
        for k in 0..iters {
            f(k as usize % n);
        }
        if t.elapsed() > budget / 20 {
            break;
        }
        iters *= 2;
    }
    let iters = iters * 20;
    let t = Instant::now();
    for k in 0..iters {
        f(k as usize % n);
    }
    t.elapsed().as_nanos() as f64 / iters as f64
}

/// A compiled schema decoded from the bytes `cedarc --schema` wrote, to share.
pub fn shared(cesc: &[u8]) -> std::sync::Arc<cedarx::CompiledSchema> {
    cedarx::CompiledSchema::from_bytes(cesc)
        .unwrap()
        .into_shared()
}
