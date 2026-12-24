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

//! `cedarx`, the command-line tool (feature `cli`): authorizes one request on a compiled policy set, a
//! compiled schema and entities.
//!
//! ```text
//! cedarx --policies <file.cepa> --schema <file.cesc> --entities <entities.json>
//!        --principal <uid> --action <uid> --resource <uid> [--context <json>]
//! ```
//!
//! The options come in any order, each once. A uid is in Cedar syntax (`User::"alice"`) and the
//! context is a JSON object in Cedar's context format, both parsed by cedar-policy without a
//! schema; the entities are read by `Store::from_json`. The request and the entities are checked
//! against the compiled schema before the program runs.
//!
//! The compiled policy set may hold the full or the decision program. The tool prints `ALLOW` or `DENY`;
//! for the full program, it then prints the determining policies and the policies that raised an
//! error. The exit code is 0 for `ALLOW`, 2 for `DENY` (as in the Cedar CLI), and 1 on an error,
//! with the message on standard error.

use std::process::ExitCode;
use std::str::FromStr;

use cedarx::{CompiledSchema, Decision, PolicySet, Store, kind};

const USAGE: &str = "usage: cedarx --policies <file.cepa> --schema <file.cesc> --entities <entities.json> --principal <uid> --action <uid> --resource <uid> [--context <json>]";

/// The options of the command line.
#[derive(Default)]
struct Args {
    policies: Option<String>,
    schema: Option<String>,
    entities: Option<String>,
    principal: Option<String>,
    action: Option<String>,
    resource: Option<String>,
    context: Option<String>,
}

/// Parses the options of `args`, in any order, each at most once. Returns the usage error on
/// anything else.
fn parse(args: Vec<String>) -> Result<Args, String> {
    let mut a = Args::default();
    let mut it = args.into_iter();
    while let Some(flag) = it.next() {
        let slot = match flag.as_str() {
            "--policies" => &mut a.policies,
            "--schema" => &mut a.schema,
            "--entities" => &mut a.entities,
            "--principal" => &mut a.principal,
            "--action" => &mut a.action,
            "--resource" => &mut a.resource,
            "--context" => &mut a.context,
            _ => return Err(USAGE.to_string()),
        };
        if slot.is_some() {
            return Err(USAGE.to_string());
        }
        *slot = Some(it.next().ok_or_else(|| USAGE.to_string())?);
    }
    Ok(a)
}

fn read(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("cannot read {path}: {e}"))
}

/// Returns the value of the option `flag`, or an error that names it.
fn required(v: Option<String>, flag: &str) -> Result<String, String> {
    v.ok_or_else(|| format!("missing {flag}"))
}

/// Parses the uid `s` of the option `flag` in Cedar syntax.
fn uid(s: &str, flag: &str) -> Result<cedar_policy::EntityUid, String> {
    cedar_policy::EntityUid::from_str(s).map_err(|e| format!("{flag} {s}: {e}"))
}

/// Authorizes the request of `args` and prints the response. Returns the decision.
fn run(args: Args) -> Result<Decision, String> {
    let policies = required(args.policies, "--policies <file.cepa>")?;
    let schema = required(args.schema, "--schema <file.cesc>")?;
    let entities = required(args.entities, "--entities <entities.json>")?;
    let principal = uid(
        &required(args.principal, "--principal <uid>")?,
        "--principal",
    )?;
    let action = uid(&required(args.action, "--action <uid>")?, "--action")?;
    let resource = uid(&required(args.resource, "--resource <uid>")?, "--resource")?;
    let context = match &args.context {
        Some(c) => {
            cedar_policy::Context::from_json_str(c, None).map_err(|e| format!("--context: {e}"))?
        }
        None => cedar_policy::Context::empty(),
    };
    let request = cedar_policy::Request::new(principal, action, resource, context, None)
        .map_err(|e| format!("the request: {e}"))?;
    let request = cedarx::cedar::request(&request).map_err(|e| format!("the request: {e}"))?;

    let schema = CompiledSchema::from_bytes(&read(&schema)?)
        .map_err(|e| format!("{schema}: {e}"))?
        .into_shared();
    let artifact = read(&policies)?;
    let json = String::from_utf8(read(&entities)?).map_err(|e| format!("{entities}: {e}"))?;
    let store = Store::from_json(&schema, &json).map_err(|e| format!("{entities}: {e}"))?;

    match PolicySet::<kind::FullProgram>::from_bytes(&schema, &artifact) {
        Ok(set) => {
            let response = set
                .is_authorized(&store, &request)
                .map_err(|e| e.to_string())?;
            println!("{}", decision_text(response.decision));
            let ids: Vec<&str> = response.determining_ids(&set).collect();
            println!("determining policies: {}", list(&ids));
            for (id, e) in response.erroring_ids(&set) {
                println!("error in policy {id}: {e}");
            }
            Ok(response.decision)
        }
        Err(full_err) => {
            // A compiled policy set of the other kind: run its decision program.
            let set = PolicySet::<kind::DecisionProgram>::from_bytes(&schema, &artifact)
                .map_err(|_| format!("{policies}: {full_err}"))?;
            let decision = set.decide(&store, &request).map_err(|e| e.to_string())?;
            println!("{}", decision_text(decision));
            Ok(decision)
        }
    }
}

fn decision_text(d: Decision) -> &'static str {
    match d {
        Decision::Allow => "ALLOW",
        Decision::Deny => "DENY",
    }
}

fn list(ids: &[&str]) -> String {
    if ids.is_empty() {
        "none".to_string()
    } else {
        ids.join(", ")
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if matches!(args.as_slice(), [a] if a == "-h" || a == "--help") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    let result = parse(args).and_then(run);
    match result {
        Ok(Decision::Allow) => ExitCode::SUCCESS,
        Ok(Decision::Deny) => ExitCode::from(2),
        Err(e) if e == USAGE => {
            eprintln!("{USAGE}");
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("cedarx: {e}");
            ExitCode::from(1)
        }
    }
}
