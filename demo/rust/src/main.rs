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

//! Demo driver for cedarc and cedarx.
//!
//!     demo encode <example-dir> <out-dir>
//!     demo dump   <policy.cepa>                 a full or a decision artifact
//!     demo run    <full.cepa> <example-dir> [iterations]
//!     demo tui    <simple-dir> <large-dir> <work-dir> <cedarc>   the interactive demo
//!
//! `encode` writes what the two compilers and the Lean VM read:
//! `<out>/input.pb`, the protobuf `ValidationRequest` (schema and policies) that
//! `cedarc` compiles, and `<out>/requests/<name>.pb`, one protobuf
//! `AuthorizationRequest` (request, policies, entities) per request of
//! `<example>/requests.json`, for `cedarx-spec`.
//!
//! `dump` decodes and verifies an artifact with the Rust loader and prints its
//! policies with their programs, then the environments. Mnemonics are those of `PInstr`
//! (`spec/CedarxSpec/Exec/VM.lean`).
//!
//! `run` loads the artifact into the Rust VM, runs every request of
//! `<example>/requests.json` against `<example>/entities.json`, and compares the
//! decision with cedar-policy's authorizer and with the request's `expect`.

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::str::FromStr;
use std::time::Instant;

use cedar_policy::proto::traits::Protobuf;
use cedarx::{Decision, Op, PackedRequest, UncheckedPolicySet, UncheckedStore, Vm, cedar, kind};

pub(crate) type Res<T> = Result<T, String>;

mod race;
mod tui;

#[global_allocator]
static ALLOC: race::Counting = race::Counting;

pub(crate) struct Example {
    pub(crate) schema: cedar_policy::Schema,
    pub(crate) policies: cedar_policy::PolicySet,
    pub(crate) entities: cedar_policy::Entities,
    pub(crate) requests: Vec<(String, cedar_policy::Request, Option<String>)>,
}

pub(crate) fn read(p: &Path) -> Res<String> {
    std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))
}

pub(crate) fn load(dir: &Path) -> Res<Example> {
    let (schema, _) =
        cedar_policy::Schema::from_cedarschema_str(&read(&dir.join("schema.cedarschema"))?)
            .map_err(|e| format!("schema: {e}"))?;
    let parsed = cedar_policy::PolicySet::from_str(&read(&dir.join("policy.cedar"))?)
        .map_err(|e| format!("policies: {e}"))?;
    // Name each policy and template by its `@id` annotation, if any, instead of `policyN`.
    let mut policies =
        cedar_policy::PolicySet::from_policies(parsed.policies().map(
            |p| match p.annotation("id") {
                Some(id) => p.new_id(cedar_policy::PolicyId::new(id)),
                None => p.clone(),
            },
        ))
        .map_err(|e| format!("policies: {e}"))?;
    for t in parsed.templates() {
        let t = match t.annotation("id") {
            Some(id) => t.new_id(cedar_policy::PolicyId::new(id)),
            None => t.clone(),
        };
        policies
            .add_template(t)
            .map_err(|e| format!("templates: {e}"))?;
    }
    let entities =
        cedar_policy::Entities::from_json_str(&read(&dir.join("entities.json"))?, Some(&schema))
            .map_err(|e| format!("entities: {e}"))?;
    let qs: serde_json::Value = serde_json::from_str(&read(&dir.join("requests.json"))?)
        .map_err(|e| format!("requests.json: {e}"))?;
    let mut requests = Vec::new();
    for q in qs.as_array().ok_or("requests.json: expected an array")? {
        let name = q["name"]
            .as_str()
            .ok_or("request without a name")?
            .to_string();
        let uid = |k: &str| -> Res<cedar_policy::EntityUid> {
            q[k].as_str()
                .ok_or(format!("{name}: no {k}"))?
                .parse()
                .map_err(|e| format!("{name}: {k}: {e}"))
        };
        let action = uid("action")?;
        let ctx =
            cedar_policy::Context::from_json_value(q["context"].clone(), Some((&schema, &action)))
                .map_err(|e| format!("{name}: context: {e}"))?;
        let req = cedar_policy::Request::new(
            uid("principal")?,
            action,
            uid("resource")?,
            ctx,
            Some(&schema),
        )
        .map_err(|e| format!("{name}: {e}"))?;
        requests.push((name, req, q["expect"].as_str().map(str::to_string)));
    }
    Ok(Example {
        schema,
        policies,
        entities,
        requests,
    })
}

/// A length-delimited protobuf field.
fn field(out: &mut Vec<u8>, num: u64, bytes: &[u8]) {
    let mut varint = |mut n: u64| {
        while n >= 0x80 {
            out.push((n as u8) | 0x80);
            n >>= 7;
        }
        out.push(n as u8);
    };
    varint((num << 3) | 2);
    varint(bytes.len() as u64);
    out.extend_from_slice(bytes);
}

fn write(p: &Path, bytes: &[u8]) -> Res<()> {
    std::fs::write(p, bytes).map_err(|e| format!("{}: {e}", p.display()))
}

fn encode(dir: &Path, out: &Path) -> Res<()> {
    let ex = load(dir)?;
    std::fs::create_dir_all(out.join("requests")).map_err(|e| format!("{}: {e}", out.display()))?;
    let input = cedar::validation_request(&ex.schema, &ex.policies).map_err(|e| e.to_string())?;
    write(&out.join("input.pb"), &input)?;
    let templates = ex.policies.templates().count();
    println!(
        "wrote {} ({} bytes): schema + {} policies + {} template{}",
        out.join("input.pb").display(),
        input.len(),
        ex.policies.policies().count(),
        templates,
        if templates == 1 { "" } else { "s" }
    );
    let pols = ex.policies.encode().map_err(|e| e.to_string())?;
    let ents = ex.entities.encode().map_err(|e| e.to_string())?;
    for (k, (name, req, _)) in ex.requests.iter().enumerate() {
        // AuthorizationRequest { request = 1; policies = 2; entities = 3 }
        let mut m = Vec::new();
        field(&mut m, 1, &req.encode().map_err(|e| e.to_string())?);
        field(&mut m, 2, &pols);
        field(&mut m, 3, &ents);
        write(
            &out.join("requests").join(format!("{:02}-{name}.pb", k + 1)),
            &m,
        )?;
    }
    println!(
        "wrote {} requests to {}",
        ex.requests.len(),
        out.join("requests").display()
    );
    Ok(())
}

pub(crate) use cedarx::disasm::{comment, mnemonic};

pub(crate) fn load_set<K: kind::Kind>(p: &Path) -> Res<(Vec<u8>, UncheckedPolicySet<K>)> {
    let b = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
    let set =
        UncheckedPolicySet::<K>::from_bytes(&b).map_err(|e| format!("{}: {e}", p.display()))?;
    Ok((b, set))
}

/// Print an artifact of either kind.
fn dump(p: &Path) -> Res<()> {
    match load_set::<kind::FullProgram>(p) {
        Ok((b, set)) => dump_set(
            p,
            &b,
            &set,
            "full program (result slot i: the status of policy i)",
            true,
        ),
        Err(_) => {
            let (b, set) = load_set::<kind::DecisionProgram>(p)?;
            dump_set(
                p,
                &b,
                &set,
                "decision program (result slot 0: 1 for allow)",
                false,
            )
        }
    }
}

fn dump_set<K: kind::Kind>(
    p: &Path,
    b: &[u8],
    set: &UncheckedPolicySet<K>,
    name: &str,
    full: bool,
) -> Res<()> {
    let md = set.metadata();
    println!(
        "{}: {} bytes, magic {:?}, format version {}",
        p.display(),
        b.len(),
        String::from_utf8_lossy(&b[..4]),
        md.version
    );
    let hash: String = md.input_hash.iter().map(|x| format!("{x:02x}")).collect();
    println!("input hash {hash}, payload {:?}", md.payload);
    if let Some(id) = md.schema_id {
        let id: String = id.iter().map(|x| format!("{x:02x}")).collect();
        println!("schema id {id}");
    }
    println!(
        "{} policies, compiled once for every environment of the schema to one program:",
        set.policies().len()
    );
    for (i, pi) in set.policies().iter().enumerate() {
        println!("  [{i}] {:?} {}", pi.effect, pi.id);
    }
    let prog = set.program();
    println!();
    println!(
        "  {name}: {} instructions, {} literal bytes, max stack {}",
        prog.ops().len(),
        prog.lits.len(),
        prog.max_stack()
    );
    // In a full program, slot i holds the status of policy i.
    let slots = if full { Some(set.policies()) } else { None };
    for (pc, op) in prog.ops().iter().enumerate() {
        // a blank line before each handler: one per policy as compiled
        let sep = if matches!(op, Op::TryBeg(..)) {
            "\n"
        } else {
            ""
        };
        print!("{sep}");
        let m = mnemonic(op, &prog.lits);
        println!("     {pc:>3}  {m:<40} ; {}", comment(op, slots));
    }
    Ok(())
}

pub(crate) fn per_call_ns(iters: u32, mut f: impl FnMut()) -> f64 {
    for _ in 0..iters / 10 + 1 {
        f();
    }
    let t = Instant::now();
    for _ in 0..iters {
        f();
    }
    t.elapsed().as_nanos() as f64 / iters as f64
}

fn run(p: &Path, dir: &Path, iters: u32) -> Res<bool> {
    let (_, set) = load_set::<kind::FullProgram>(p)?;
    let ex = load(dir)?;
    let store: UncheckedStore = cedar::store(&ex.entities).map_err(|e| e.to_string())?;
    let mut vm = Vm::new();
    let authorizer = cedar_policy::Authorizer::new();
    let dec = |d: Decision| {
        if d == Decision::Allow {
            "allow"
        } else {
            "deny"
        }
    };
    let mut ok = true;
    println!(
        "Rust VM on {} ({} entities), {iters} iterations per timing",
        p.display(),
        store.len()
    );
    println!(
        "{:<30} {:<7} {:<7} {:<7} {:<34} {:>9} {:>9}",
        "request", "expect", "rust", "cedar", "determining policies", "rust ns", "cedar ns"
    );
    for (name, creq, expect) in &ex.requests {
        let req = cedar::request(creq).map_err(|e| e.to_string())?;
        let packed = PackedRequest::new(&req).map_err(|e| e.to_string())?;
        let resp = set
            .is_authorized(&mut vm, &store, &packed)
            .map_err(|e| format!("{name}: {e}"))?;
        let cresp = authorizer.is_authorized(creq, &ex.policies, &ex.entities);
        let rust = dec(resp.decision);
        let ced = if cresp.decision() == cedar_policy::Decision::Allow {
            "allow"
        } else {
            "deny"
        };
        let det: Vec<&str> = resp
            .determining
            .iter()
            .map(|&i| set.policy(i).id.as_str())
            .collect();
        let mut cdet: Vec<String> = cresp
            .diagnostics()
            .reason()
            .map(|id| id.to_string())
            .collect();
        cdet.sort();
        let mut sdet: Vec<String> = det.iter().map(|s| s.to_string()).collect();
        sdet.sort();
        let agree = rust == ced && sdet == cdet && expect.as_deref().is_none_or(|x| x == rust);
        ok &= agree;
        let rust_ns = per_call_ns(iters, || {
            std::hint::black_box(set.is_authorized(&mut vm, &store, &packed).unwrap());
        });
        let ced_ns = per_call_ns(iters, || {
            std::hint::black_box(authorizer.is_authorized(creq, &ex.policies, &ex.entities));
        });
        println!(
            "{:<30} {:<7} {:<7} {:<7} {:<34} {:>9.0} {:>9.0}{}",
            name,
            expect.as_deref().unwrap_or("-"),
            rust,
            ced,
            if det.is_empty() {
                "-".to_string()
            } else {
                det.join(",")
            },
            rust_ns,
            ced_ns,
            if agree { "" } else { "  MISMATCH" }
        );
    }
    println!(
        "rust ns: UncheckedPolicySet::is_authorized on a packed request; cedar ns: cedar_policy::Authorizer::is_authorized"
    );
    Ok(ok)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let a: Vec<&str> = args.iter().map(String::as_str).collect();
    let r = match a.as_slice() {
        ["encode", dir, out] => encode(Path::new(dir), Path::new(out)).map(|_| true),
        ["dump", p] => dump(Path::new(p)).map(|_| true),
        ["tui", simple, large, work, cedarc] => tui::main(
            Path::new(simple),
            Path::new(large),
            Path::new(work),
            Path::new(cedarc),
        )
        .map(|_| true),
        ["run", p, dir] => run(Path::new(p), Path::new(dir), 10_000),
        ["run", p, dir, n] => match n.parse() {
            Ok(n) if n > 0 => run(Path::new(p), &PathBuf::from(dir), n),
            _ => Err(format!("bad iteration count {n}")),
        },
        _ => Err(
            "usage: demo encode <example-dir> <out-dir> | demo dump <policy.cepa> | \
                  demo run <full.cepa> <example-dir> [iterations]"
                .into(),
        ),
    };
    match r {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(2),
        Err(e) => {
            eprintln!("demo: {e}");
            ExitCode::FAILURE
        }
    }
}
