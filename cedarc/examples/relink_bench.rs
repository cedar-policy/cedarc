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

//! Time a relink against a compile of the relinked set, in one process: the Rust counterpart
//! of `cedarc-relink-bench` (`spec/Cli/RelinkBench.lean`), with the same arguments and output.
//! Internal: `cedarx/examples/relink.rs` runs it (`cedarx/scripts/bench_relink.py`).
//!
//!     cargo run --release --example relink_bench -- <ms> <input.pb> <art.cepa> <schema.cesc> <links.pb> [--remove <id>]...
//!
//! `<input.pb>` is the `ValidationRequest` of the relinked set, `<art.cepa>` the artifact to
//! relink, `<schema.cesc>` its compiled schema and `<links.pb>` the links to add, as
//! `cedarc --relink` takes them. It times `cedarc::relink` and `cedarc::compile_artifact_h`
//! of `<input.pb>` (with the metadata `cedarc` writes for it; the input conversion is not
//! timed), each repeated for at least `<ms>` milliseconds, and prints
//!
//!     relink <ns> compile <ns> equal <true|false>
//!
//! with the mean time of one call in nanoseconds. `equal` compares the two outputs after
//! copying the input hash (bytes 8 to 40) from the relinked one. Exit code 1 if they differ
//! or on an error.

use std::hint::black_box;
use std::process::ExitCode;
use std::time::Instant;

use cedarc::{compile_artifact_h, decode_pb, from_ast, metadata, relink};
use cedarc_kernel::bytecode::{Kind, Metadata};
use cedarc_kernel::relink::split_artifact;

// The allocator of the `cedarc` tool (`src/main.rs`).
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

/// Call `f` until `ms` milliseconds have passed; the mean nanoseconds per call.
fn time_loop<T>(ms: u64, mut f: impl FnMut() -> T) -> u128 {
    let start = Instant::now();
    let mut calls = 0u128;
    loop {
        black_box(f());
        calls += 1;
        if start.elapsed().as_millis() >= ms as u128 {
            break;
        }
    }
    start.elapsed().as_nanos() / calls
}

#[allow(clippy::result_large_err)]
fn run(args: &[String]) -> Result<bool, String> {
    let [ms, inp, art, cesc, lpb, rest @ ..] = args else {
        return Err("usage: relink_bench <ms> <input.pb> <art.cepa> <schema.cesc> <links.pb> [--remove <id>]...".into());
    };
    let ms: u64 = ms
        .parse()
        .map_err(|_| format!("not a number of milliseconds: {ms}"))?;
    let mut rm = Vec::new();
    let mut r = rest;
    while let [flag, id, tail @ ..] = r {
        if flag != "--remove" {
            return Err("expected --remove <id> options".into());
        }
        rm.push(id.as_str());
        r = tail;
    }
    if !r.is_empty() {
        return Err("expected --remove <id> options".into());
    }
    let read = |p: &str| std::fs::read(p).map_err(|e| format!("cannot read {p}: {e}"));
    let ibytes = read(inp)?;
    let abytes = read(art)?;
    let sbytes = read(cesc)?;
    let lbytes = read(lpb)?;
    let (s, p) = decode_pb(&ibytes).map_err(|e| format!("cannot parse {inp}: {e}"))?;
    let input = from_ast(&p, &s)?;
    let full = matches!(
        split_artifact(&abytes)
            .map_err(|_| format!("cannot split {art}"))?
            .kind,
        Kind::Full
    );
    // The metadata is computed once, as in `cedarc-relink-bench`; a call gets a copy.
    let md = metadata(&ibytes, &input.schema, Vec::new());
    let md_copy = || Metadata {
        hash: md.hash.clone(),
        schema_id: md.schema_id.clone(),
        payload: md.payload.clone(),
        sections: Vec::new(),
    };
    let kind = || if full { Kind::Full } else { Kind::Decision };
    let do_relink = || relink(&abytes, &sbytes, &lbytes, &rm);
    let do_compile = || compile_artifact_h(&input.tinput, &input.schema, kind(), md_copy());
    let r = do_relink().map_err(|_| "relink failed".to_string())?;
    let c = do_compile().map_err(|_| "compile failed".to_string())?;
    // The relink keeps the input hash of `art`; the compile hashes `<input.pb>`.
    let equal = r.len() == c.len() && r.len() >= 40 && c[..8] == r[..8] && c[40..] == r[40..];
    let tr = time_loop(ms, do_relink);
    let tc = time_loop(ms, do_compile);
    println!("relink {tr} compile {tc} equal {equal}");
    Ok(equal)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("relink_bench: {e}");
            ExitCode::from(1)
        }
    }
}
