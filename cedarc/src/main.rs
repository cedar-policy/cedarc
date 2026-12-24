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

//! `cedarc`, the command-line tool. The grammar, the formats and the trust assumptions are in
//! `cedarc/README.md`.
//!
//! The Lean `cedarc` (`spec/Cli/Cedarc.lean`) has the same grammar, usage text, messages and
//! exit codes, and reads only the `pb` format; `cedarx-integration/tests/cli_diff.rs` compares
//! the two on protobuf inputs. The checks below are made in the same order in both tools, so
//! that an invocation with several errors gets the same message from both.
//!
//! Before a compiled policy set is written, `cedarc::check_limits` applies the limits that the Lean
//! tool checks with `Cli.Decode.decodeArtifact` (`Cli/Decode.lean:26-28`) and the checks of
//! cedarx's loader; a failure is reported as the compiled policy set exceeding the limits, as in
//! the Lean tool. Exit code 0 on success (and for `--help` and `--version`), 1 on a usage, read,
//! parse or compile error or a compiled policy set the loader rejects (message on stderr).

use std::process::ExitCode;

use cedarc::{
    Format, Kind, Metadata, RelinkError, check_limits, compile_policy_set_encoded, compile_schema,
    from_ast, from_ast_schema, input_hash, parse_policies, parse_schema, relink_links,
    relink_links_json, relink_with_links, schema_id, schema_of_cesc,
};
use cedarc_kernel::relink::split_policy_set;

#[cfg(not(target_arch = "wasm32"))]
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

/// The usage text, equal to `usage` in `spec/Cli/Cedarc.lean`.
const USAGE: &str = "\
usage: cedarc --schema <file> --policies <file> [--out-schema <file.cesc>] [--full | --decision] [--payload <string>] [--links <links.json>] [--schema-format cedar|json|pb] [--policies-format cedar|json|pb] <output.cepa>
       cedarc --trusted-cesc <file.cesc> --policies <file> [--full | --decision] [--payload <string>] [--links <links.json>] [--policies-format cedar|json|pb] <output.cepa>
       cedarc --schema <file> [--schema-format cedar|json|pb] <output.cesc>
       cedarc relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb|links.json> <output.cepa>
       cedarc -h | --help | -V | --version
The format of a file is taken from its extension (.cedar or .cedarschema, .json, .pb), unless --schema-format or --policies-format gives it. --trusted-cesc takes a .cesc written by cedarc and does not check where it comes from (see cedarc/README.md). The schema must have a request environment: an action that applies to a principal type and a resource type.";

fn read(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("cannot read {path}: {e}"))
}

fn write(path: &str, b: &[u8]) -> Result<(), String> {
    std::fs::write(path, b).map_err(|e| format!("cannot write {path}: {e}"))
}

/// Splits `args` into the ids of the `--remove <id>` options and the other arguments, each in
/// order. A `--remove <id>` may be anywhere (`removes`, `Cli/Cedarc.lean`).
fn removes(args: &[String]) -> (Vec<&str>, Vec<&str>) {
    let (mut rm, mut files) = (Vec::new(), Vec::new());
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--remove" && i + 1 < args.len() {
            rm.push(args[i + 1].as_str());
            i += 2;
        } else {
            files.push(args[i].as_str());
            i += 1;
        }
    }
    (rm, files)
}

/// Runs `cedarc relink` on the arguments after `relink` (`relink`, `Cli/Cedarc.lean`).
fn run_relink(args: &[String]) -> Result<(), String> {
    let (rm, files) = removes(args);
    let [inp, cesc, lpb, out] = files[..] else {
        return Err(USAGE.to_string());
    };
    if files.iter().any(|f| f.starts_with("--")) {
        return Err(USAGE.to_string());
    }
    let art = read(inp)?;
    let compiled_schema = read(cesc)?;
    let lbytes = read(lpb)?;
    let links = if lpb.ends_with(".json") {
        relink_links_json(&lbytes)
    } else {
        relink_links(&lbytes)
    };
    let b = links
        .and_then(|a| relink_with_links(&art, &compiled_schema, a, &rm))
        .map_err(|e| match e {
            RelinkError::Parse(e) => format!("cannot parse {lpb}: {e}"),
            RelinkError::Static(id) => format!("{lpb}: {id} is a static policy"),
            RelinkError::Relink(e) => e,
        })?;
    // The relinked compiled policy set has the kind of the input compiled policy set, which
    // `relink` split.
    let kind = match split_policy_set(&art) {
        Ok(sp) if matches!(sp.kind, Kind::Full) => Kind::Full,
        _ => Kind::Decision,
    };
    check_limits(&b, &kind)?;
    write(out, &b)
}

/// Returns the format of `path`: `over` if given, else the format of the extension, `.cedar`
/// (or `cedar_ext`), `.json` or `.pb`. `flag` is the option that overrides it, for the message.
fn format_of(
    path: &str,
    over: Option<&str>,
    cedar_ext: &str,
    flag: &str,
) -> Result<Format, String> {
    if let Some(f) = over {
        return f
            .parse()
            .map_err(|_| format!("unknown format {f} for {flag} (cedar, json or pb)"));
    }
    let ext = std::path::Path::new(path)
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("");
    match ext {
        "json" => Ok(Format::Json),
        "pb" => Ok(Format::Protobuf),
        e if e == cedar_ext => Ok(Format::Cedar),
        _ => Err(format!(
            "cannot tell the format of {path} from its extension (.{cedar_ext}, .json or .pb): use {flag}"
        )),
    }
}

/// The options of the compile forms, and the output file.
#[derive(Default)]
struct Flags<'a> {
    full: bool,
    decision: bool,
    payload: Option<&'a str>,
    policies: Option<&'a str>,
    schema: Option<&'a str>,
    trusted_cesc: Option<&'a str>,
    out_schema: Option<&'a str>,
    links: Option<&'a str>,
    policies_format: Option<&'a str>,
    schema_format: Option<&'a str>,
    out: Option<&'a str>,
}

/// Parses the options of `args`, in any order, each at most once, and at most one output file.
/// Returns the usage error on anything else.
fn flags(args: &[String]) -> Result<Flags<'_>, String> {
    let mut f = Flags::default();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let slot = match a.as_str() {
            "--full" | "--decision" => {
                let seen = if a == "--full" {
                    &mut f.full
                } else {
                    &mut f.decision
                };
                if std::mem::replace(seen, true) {
                    return Err(USAGE.to_string());
                }
                continue;
            }
            "--payload" => &mut f.payload,
            "--policies" => &mut f.policies,
            "--schema" => &mut f.schema,
            "--trusted-cesc" => &mut f.trusted_cesc,
            "--out-schema" => &mut f.out_schema,
            "--links" => &mut f.links,
            "--policies-format" => &mut f.policies_format,
            "--schema-format" => &mut f.schema_format,
            a if a.starts_with("--") => return Err(USAGE.to_string()),
            _ => &mut f.out,
        };
        if slot.is_some() {
            return Err(USAGE.to_string());
        }
        let v = if a.starts_with("--") {
            it.next().ok_or_else(|| USAGE.to_string())?
        } else {
            a
        };
        *slot = Some(v.as_str());
    }
    Ok(f)
}

/// Reads and parses the schema of `--schema <path>`, in the format given by `format_of`.
fn read_schema(path: &str, over: Option<&str>) -> Result<cedar_policy::Schema, String> {
    let fmt = format_of(path, over, "cedarschema", "--schema-format")?;
    parse_schema(&read(path)?, fmt).map_err(|e| format!("cannot parse {path}: {e}"))
}

/// Runs `cedarc --schema <file> <output.cesc>`: compiles the schema alone. The output is the
/// output file or `--out-schema`, exactly one of them.
fn run_schema(f: Flags) -> Result<(), String> {
    let out = match (f.out, f.out_schema) {
        (Some(o), None) | (None, Some(o)) => o,
        (None, None) => return Err("missing the output file".to_string()),
        (Some(_), Some(_)) => return Err(USAGE.to_string()),
    };
    let sp = f.schema.ok_or_else(|| USAGE.to_string())?;
    let s = read_schema(sp, f.schema_format)?;
    write(out, &cedarc::compile_schema_from(&s)?)
}

/// Runs `cedarc --policies <file> (--schema <file> | --trusted-cesc <file.cesc>) ...
/// <output.cepa>`: compiles the policy set, and with `--out-schema` the schema too. Both files
/// are written only if both compilations succeed.
fn run_compile(f: Flags) -> Result<(), String> {
    let pp = f.policies.ok_or_else(|| USAGE.to_string())?;
    let (k, check) = match (f.full, f.decision) {
        (_, false) => (Kind::Full, Kind::Full),
        (false, true) => (Kind::Decision, Kind::Decision),
        (true, true) => return Err("--full and --decision are exclusive".to_string()),
    };
    match (f.schema, f.trusted_cesc) {
        (Some(_), Some(_)) => return Err("--schema and --trusted-cesc are exclusive".to_string()),
        (None, None) => {
            return Err("missing --schema <file> or --trusted-cesc <file.cesc>".to_string());
        }
        (None, Some(_)) if f.schema_format.is_some() => {
            return Err("--schema-format does not apply to --trusted-cesc".to_string());
        }
        (None, Some(_)) if f.out_schema.is_some() => {
            return Err("--out-schema needs --schema <file>".to_string());
        }
        _ => {}
    }
    let out = f.out.ok_or("missing the output file")?;
    let s = match f.schema {
        Some(sp) => Some(read_schema(sp, f.schema_format)?),
        None => None,
    };
    let cs = match f.trusted_cesc {
        Some(cp) => Some(schema_of_cesc(&read(cp)?).map_err(|e| format!("{cp}: {e}"))?),
        None => None,
    };
    let pfmt = format_of(pp, f.policies_format, "cedar", "--policies-format")?;
    if f.links.is_some() && pfmt != Format::Cedar {
        return Err(format!(
            "--links is only read with Cedar text policies; a {pfmt} policy set carries its links"
        ));
    }
    let pbytes = read(pp)?;
    let lbytes = f.links.map(read).transpose()?;
    let ps = parse_policies(&pbytes, pfmt, lbytes.as_deref()).map_err(|e| {
        let e = e.to_string();
        match (f.links, e.strip_prefix("links: ")) {
            (Some(lp), Some(e)) => format!("cannot parse {lp}: {e}"),
            _ => format!("cannot parse {pp}: {e}"),
        }
    })?;
    let (input, id) = match (s, cs) {
        (Some(s), _) => {
            let input = from_ast(&ps, &s)?;
            let id = schema_id(&input.schema);
            (input, id)
        }
        (None, Some((schema, id))) => (from_ast_schema(&ps, schema)?, id),
        (None, None) => return Err(USAGE.to_string()),
    };
    let md = Metadata {
        hash: input_hash(&pbytes, lbytes.as_deref()),
        schema_id: id,
        payload: f.payload.unwrap_or("").as_bytes().to_vec(),
        sections: Vec::new(),
    };
    let b = compile_policy_set_encoded(&input, k, &md)?;
    check_limits(&b, &check)?;
    let cesc = match f.out_schema {
        Some(o) => Some((o, compile_schema(&input.schema)?)),
        None => None,
    };
    write(out, &b)?;
    match cesc {
        Some((o, c)) => write(o, &c),
        None => Ok(()),
    }
}

/// Runs `cedarc` on `args`, the arguments after the program name (`main`, `Cli/Cedarc.lean`).
/// Without `--policies`, the schema alone is compiled.
fn run(args: &[String]) -> Result<(), String> {
    match args {
        [] => Err(USAGE.to_string()),
        [m, rest @ ..] if m == "relink" => run_relink(rest),
        _ => {
            let f = flags(args)?;
            if f.policies.is_some() {
                return run_compile(f);
            }
            let needs_policies = [
                ("--full", f.full),
                ("--decision", f.decision),
                ("--payload", f.payload.is_some()),
                ("--links", f.links.is_some()),
                ("--policies-format", f.policies_format.is_some()),
                ("--trusted-cesc", f.trusted_cesc.is_some()),
            ];
            if let Some((flag, _)) = needs_policies.iter().find(|(_, set)| *set) {
                return Err(format!("{flag} needs --policies <file>"));
            }
            if f.schema.is_none() {
                return Err(USAGE.to_string());
            }
            run_schema(f)
        }
    }
}

fn main() -> ExitCode {
    let mut args = Vec::new();
    for a in std::env::args_os().skip(1) {
        match a.into_string() {
            Ok(a) => args.push(a),
            Err(a) => {
                eprintln!("cedarc: argument {} is not UTF-8", a.to_string_lossy());
                return ExitCode::from(1);
            }
        }
    }
    match args.as_slice() {
        [a] if matches!(a.as_str(), "-h" | "--help" | "help") => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        [a] if matches!(a.as_str(), "-V" | "--version") => {
            println!("cedarc {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        _ => {}
    }
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) if e == USAGE => {
            eprintln!("{USAGE}");
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("cedarc: {e}");
            ExitCode::from(1)
        }
    }
}
