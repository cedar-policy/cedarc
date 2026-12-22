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
//! The forms on a `ValidationRequest` and `--relink` are the four modes, the usage line, the
//! messages and the exit codes of the Lean `cedarc` (`spec/Cli/Cedarc.lean`, compared by
//! `tests/cli_diff.rs`). The forms on a policy set and a schema in any of Cedar's formats
//! (`cedarc compile`, `cedarc schema`) have no Lean counterpart.
//!
//! Before an artifact is written, `cedarc::check_limits` applies the limits that the Lean tool
//! checks with `Cli.Decode.decodeArtifact` (`Cli/Decode.lean:26-28`) and the checks of
//! cedarx's loader; a failure is reported as the artifact exceeding the limits, as in the Lean
//! tool. Exit code 0 on success (and for `--help` and `--version`), 1 on a usage, read, parse or
//! compile error or an artifact the loader rejects (message on stderr).

use std::process::ExitCode;

use cedarc::{
    Format, Kind, Metadata, RelinkError, check_limits, compile_artifact, compile_schema, convert,
    decode_pb, from_ast, from_ast_schema, input_hash, metadata, parse_policies, parse_schema,
    relink_links, relink_links_json, relink_with_links, schema_id, schema_of_cesc,
};
use cedarc_kernel::relink::split_artifact;

#[cfg(not(target_arch = "wasm32"))]
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

const USAGE: &str = "usage: cedarc (--full | --decision) [--payload <string>] <input.pb> <output.cepa> | cedarc --schema <input.pb> <output.cesc> | cedarc --relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb> <output.cepa>";

/// The lines printed after `USAGE` (`USAGE` is the Lean tool's line, which the differential
/// tests compare): one per form that has no Lean counterpart.
const USAGE_RUST: [&str; 5] = [
    "       cedarc compile (--full | --decision) --policies <file> (--schema <file> | --trusted-cesc <file.cesc>) [--payload <string>] [--links <links.json>] [--policies-format cedar|json|pb] [--schema-format cedar|json|pb] <output.cepa>",
    "       cedarc schema --schema <file> [--schema-format cedar|json|pb] <output.cesc>",
    "       cedarc --relink also reads a links.json in place of links.pb",
    "       cedarc -h | --help | -V | --version",
    "       the format of a file is taken from its extension (.cedar or .cedarschema, .json, .pb); --trusted-cesc takes a .cesc that cedarc --schema wrote and is not checked (see cedarc/README.md)",
];

fn read(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("cannot read {path}: {e}"))
}

fn write(path: &str, b: &[u8]) -> Result<(), String> {
    std::fs::write(path, b).map_err(|e| format!("cannot write {path}: {e}"))
}

/// The `--remove` ids and the other arguments, each in order: a `--remove <id>` may be
/// anywhere (`removes`, `Cli/Cedarc.lean`).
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

/// `cedarc --relink` (`relink`, `Cli/Cedarc.lean`).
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
    // The relinked artifact has the kind of the input artifact, which `relink` split.
    let kind = match split_artifact(&art) {
        Ok(sp) if matches!(sp.kind, Kind::Full) => Kind::Full,
        _ => Kind::Decision,
    };
    check_limits(&b, &kind)?;
    write(out, &b)
}

/// `cedarc --schema` (`Cli/Cedarc.lean`): the policies are read but not converted.
fn run_schema(inp: &str, out: &str) -> Result<(), String> {
    let bytes = read(inp)?;
    let (s, _) = decode_pb(&bytes).map_err(|e| format!("cannot parse {inp}: {e}"))?;
    let schema = convert::schema(s.as_ref())?;
    let b = compile_schema(&schema)?;
    write(out, &b)
}

/// `cedarc --full|--decision` (`Cli/Cedarc.lean`).
fn run_compile(k: Kind, payload: &str, inp: &str, out: &str) -> Result<(), String> {
    let bytes = read(inp)?;
    let (s, p) = decode_pb(&bytes).map_err(|e| format!("cannot parse {inp}: {e}"))?;
    let input = from_ast(&p, &s)?;
    let md = metadata(&bytes, &input.schema, payload.as_bytes().to_vec());
    let check = if matches!(k, Kind::Full) {
        Kind::Full
    } else {
        Kind::Decision
    };
    let b = compile_artifact(&input, k, &md)?;
    check_limits(&b, &check)?;
    write(out, &b)
}

/// The format of `path`: `over` if given, else by the extension, `.cedar` (or `cedar_ext`),
/// `.json` or `.pb`. `flag` is the override flag, for the message.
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

/// The flags of `cedarc compile` and `cedarc schema`, and the output file.
#[derive(Default)]
struct Flags<'a> {
    full: bool,
    decision: bool,
    payload: Option<&'a str>,
    policies: Option<&'a str>,
    schema: Option<&'a str>,
    trusted_cesc: Option<&'a str>,
    links: Option<&'a str>,
    policies_format: Option<&'a str>,
    schema_format: Option<&'a str>,
    out: Option<&'a str>,
}

/// The flags of `args`, in any order, each at most once, and one output file; the usage
/// error on anything else.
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

/// The schema of `--schema <path>`, in the format of `format_of`.
fn read_schema(path: &str, over: Option<&str>) -> Result<cedar_policy::Schema, String> {
    let fmt = format_of(path, over, "cedarschema", "--schema-format")?;
    parse_schema(&read(path)?, fmt).map_err(|e| format!("cannot parse {path}: {e}"))
}

/// `cedarc schema --schema <file> [--schema-format <f>] <output.cesc>`.
fn run_schema_formats(f: Flags) -> Result<(), String> {
    if f.full
        || f.decision
        || f.payload.is_some()
        || f.policies.is_some()
        || f.trusted_cesc.is_some()
        || f.links.is_some()
        || f.policies_format.is_some()
    {
        return Err(USAGE.to_string());
    }
    let sp = f.schema.ok_or("cedarc schema: missing --schema <file>")?;
    let out = f.out.ok_or("cedarc schema: missing the output file")?;
    let s = read_schema(sp, f.schema_format)?;
    write(out, &cedarc::compile_schema_from(&s)?)
}

/// `cedarc compile (--full | --decision) --policies <file> ... <output.cepa>`: as
/// `run_compile`, with the input hash of `cedarc::input_hash`.
fn run_compile_formats(f: Flags) -> Result<(), String> {
    let (k, check) = match (f.full, f.decision) {
        (true, false) => (Kind::Full, Kind::Full),
        (false, true) => (Kind::Decision, Kind::Decision),
        (false, false) => return Err("cedarc compile: missing --full or --decision".to_string()),
        (true, true) => return Err(USAGE.to_string()),
    };
    let pp = f
        .policies
        .ok_or("cedarc compile: missing --policies <file>")?;
    if f.schema.is_none() && f.trusted_cesc.is_none() {
        return Err(
            "cedarc compile: missing --schema <file> (or --trusted-cesc <file.cesc>)".to_string(),
        );
    }
    if f.schema.is_some() && f.trusted_cesc.is_some() {
        return Err("cedarc compile: --schema and --trusted-cesc are exclusive".to_string());
    }
    if f.trusted_cesc.is_some() && f.schema_format.is_some() {
        return Err("cedarc compile: --schema-format does not apply to --trusted-cesc".to_string());
    }
    let out = f.out.ok_or("cedarc compile: missing the output file")?;
    let s = match f.schema {
        Some(sp) => Some(read_schema(sp, f.schema_format)?),
        None => None,
    };
    let cs = match f.trusted_cesc {
        Some(cp) => Some(schema_of_cesc(&read(cp)?).map_err(|e| format!("{cp}: {e}"))?),
        None => None,
    };
    let pfmt = format_of(pp, f.policies_format, "cedar", "--policies-format")?;
    let pbytes = read(pp)?;
    let lbytes = f.links.map(read).transpose()?;
    if f.links.is_some() && pfmt != Format::Cedar {
        return Err(format!(
            "--links is only read with Cedar text policies; a {pfmt} policy set carries its links"
        ));
    }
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
    let b = compile_artifact(&input, k, &md)?;
    check_limits(&b, &check)?;
    write(out, &b)
}

/// The dispatch of `main` (`Cli/Cedarc.lean`, and the two subcommands).
fn run(args: &[String]) -> Result<(), String> {
    match args {
        [m, rest @ ..] if m == "--relink" => run_relink(rest),
        [m, inp, out] if m == "--schema" => run_schema(inp, out),
        [m, rest @ ..] if m == "compile" => run_compile_formats(flags(rest)?),
        [m, rest @ ..] if m == "schema" => run_schema_formats(flags(rest)?),
        [flag, rest @ ..] => {
            let k = match flag.as_str() {
                "--full" => Kind::Full,
                "--decision" => Kind::Decision,
                _ => return Err(USAGE.to_string()),
            };
            // The `ValidationRequest` form: no flag other than a leading `--payload`.
            let old = |inp: &str| !inp.starts_with("--");
            match rest {
                [p, payload, inp, out] if p == "--payload" && old(inp) && old(out) => {
                    run_compile(k, payload, inp, out)
                }
                [inp, out] if old(inp) && old(out) => run_compile(k, "", inp, out),
                _ => Err(USAGE.to_string()),
            }
        }
        [] => Err(USAGE.to_string()),
    }
}

fn print_usage(to_stderr: bool) {
    let lines = std::iter::once(USAGE).chain(USAGE_RUST);
    for l in lines {
        if to_stderr {
            eprintln!("{l}");
        } else {
            println!("{l}");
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
            print_usage(false);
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
            print_usage(true);
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("cedarc: {e}");
            ExitCode::from(1)
        }
    }
}
