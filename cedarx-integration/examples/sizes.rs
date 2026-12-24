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

//! Sizes of a policy set in three encodings, on the cases of the benchmark
//! (`examples/bench.rs`): the policy text (`UncheckedPolicySet::to_string`, as the
//! benchmark parses it), cedar-policy's protobuf (`UncheckedPolicySet::encode`), and
//! the two compiled policy sets `cedarc` writes (`--full`, `--decision`), split into
//! their parts (`encodePolicySet`, `spec/CedarxSpec/Exec/Wire.lean`): the
//! header (the magic, the metadata without its sections, the policy table and
//! the kind byte), the sections of the metadata (on a set with templates, the
//! links section with the templates, the link rows and, in the decision
//! compiled policy set, the forbids program; and section 2), and the program's literal
//! arena and instructions. The two compiled policy sets of a set with templates have
//! different sections, so each has its own header and sections. `artifact_bytes`
//! is the size of the compiled policy set of kind full and `dec_artifact_bytes` that of the compiled policy set of kind decision.
//! The schema in three encodings too: its text (`schema.cedarschema`), cedar-policy's
//! protobuf (`Schema::encode`) and the compiled schema `cedarc --schema` writes
//! (`.cesc`, `spec/CedarcSpec/Exec/SchemaCheck.lean`).
//! Nothing is timed but `cedarc` (`compile_ms`: `--full` and `--decision`).
//!
//!     cargo run --release --example sizes [OUT.json]
//!
//! Writes one JSON object with the rows and the skipped cases to OUT.json
//! (default `../docs/figures/size-rows.json`); `scripts/size_chart.py` draws it.

use cedarx_integration::{compile_bytes, compile_schema_bytes, fixture};

use std::path::{Path, PathBuf};
use std::time::Instant;

use cedar_policy::proto::traits::Protobuf;
use cedarx::kind;

fn u32_at(b: &[u8], p: usize) -> usize {
    u32::from_le_bytes(b[p..p + 4].try_into().unwrap()) as usize
}

/// The size of the program at `p`, with its arena and instruction counts.
struct Prog {
    /// `nres`, `arenaLen` and the arena.
    arena: usize,
    /// `ninstrs` and the instructions.
    instrs: usize,
    ninstrs: usize,
    end: usize,
}

/// The number of policies, the bytes of the sections of the metadata, and the
/// position of the program: after the metadata, the policy table and the kind byte.
fn prog_start(b: &[u8]) -> (usize, usize, usize) {
    // "CEPA" [u32 version] [32 bytes hash] [32 bytes schema id] str payload
    // [u32 nsections] nsections × ([u32 id] [u32 len][len bytes])
    // [u32 npolicies] npolicies × (str id, u8 effect) u8 kind
    // the hash and the schema id
    let m = 8 + 2 * cedarx_kernel::cepa::HASH_LEN;
    let mut m = m + 4 + u32_at(b, m);
    let ns = u32_at(b, m);
    m += 4;
    let s0 = m;
    for _ in 0..ns {
        m += 8 + u32_at(b, m + 4);
    }
    let sections = m - s0;
    let np = u32_at(b, m);
    let mut p = m + 4;
    for _ in 0..np {
        p += 4 + u32_at(b, p) + 1;
    }
    (np, sections, p + 1)
}

fn prog(b: &Vec<u8>, p: usize) -> Prog {
    // [u32 nres] then what `decode_program` reads.
    let (pr, end) = cedarx_kernel::decode_program(b, p + 4).ok().unwrap();
    let arena = 8 + pr.lits.len();
    Prog {
        arena,
        instrs: end - p - arena,
        ninstrs: pr.ops.len(),
        end,
    }
}

fn main() {
    let out = std::env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs/figures/size-rows.json")
        });
    let mut cases = Vec::new();
    let mut skipped: Vec<(String, String)> = Vec::new();
    for r in fixture::bench_cases(1) {
        match r {
            Ok(f) => cases.push(f),
            Err(e) => skipped.push(e),
        }
    }
    let mut rows = Vec::new();
    for c in &cases {
        let t = Instant::now();
        let bytes = match compile_bytes::<kind::FullProgram>(&c.schema, &c.policies).and_then(|f| {
            Ok((
                f,
                compile_bytes::<kind::DecisionProgram>(&c.schema, &c.policies)?,
            ))
        }) {
            Ok(b) => b,
            Err(e) => {
                let first = e.to_string().lines().next().unwrap_or("").to_string();
                skipped.push((c.name.clone(), first));
                continue;
            }
        };
        let compile_ms = t.elapsed().as_secs_f64() * 1e3;
        let (bytes, dbytes) = bytes;
        let text = c.policies.to_string().len();
        let proto = <cedar_policy::PolicySet as Protobuf>::encode(&c.policies)
            .unwrap()
            .len();
        let schema_text = c.schema_text.len();
        let schema_proto = <cedar_policy::Schema as Protobuf>::encode(&c.schema)
            .unwrap()
            .len();
        let cesc = match compile_schema_bytes(&c.schema) {
            Ok(b) => b.len(),
            Err(e) => {
                let first = e.to_string().lines().next().unwrap_or("").to_string();
                skipped.push((c.name.clone(), first));
                continue;
            }
        };
        let (np, sec, p) = prog_start(&bytes);
        let header = p - sec;
        let full = prog(&bytes, p);
        assert_eq!(full.end, bytes.len(), "{}: trailing bytes", c.name);
        let (dnp, dsec, dp) = prog_start(&dbytes);
        assert_eq!(dnp, np, "{}: decision policy table", c.name);
        let dheader = dp - dsec;
        let dec = prog(&dbytes, dp);
        assert_eq!(dec.end, dbytes.len(), "{}: trailing bytes", c.name);
        println!(
            "{:<40} {:>4} pols  text {:>7}  proto {:>7}  artifacts {:>7} {:>7} (full {}+{}+{}+{}, decision {}+{}+{}+{})  schema {}/{}/{}",
            c.name,
            np,
            text,
            proto,
            bytes.len(),
            dbytes.len(),
            header,
            sec,
            full.arena,
            full.instrs,
            dheader,
            dsec,
            dec.arena,
            dec.instrs,
            schema_text,
            schema_proto,
            cesc
        );
        rows.push(format!(
            "{{\"case\":{:?},\"policies\":{np},\"text_bytes\":{text},\"proto_bytes\":{proto},\
             \"artifact_bytes\":{},\"dec_artifact_bytes\":{},\"table_bytes\":{header},\"sections_bytes\":{sec},\
             \"dec_table_bytes\":{dheader},\"dec_sections_bytes\":{dsec},\"full_arena_bytes\":{},\
             \"full_instr_bytes\":{},\"full_instrs\":{},\"dec_arena_bytes\":{},\
             \"dec_instr_bytes\":{},\"dec_instrs\":{},\"compile_ms\":{compile_ms:.1},\
             \"schema_text_bytes\":{schema_text},\"schema_proto_bytes\":{schema_proto},\"cesc_bytes\":{cesc}}}",
            c.name,
            bytes.len(),
            dbytes.len(),
            full.arena,
            full.instrs,
            full.ninstrs,
            dec.arena,
            dec.instrs,
            dec.ninstrs
        ));
    }
    let skipped: Vec<String> = skipped
        .iter()
        .map(|(n, r)| format!("[{n:?},{r:?}]"))
        .collect();
    let json = format!(
        "{{\"rows\":[\n{}\n],\"skipped\":[{}]}}\n",
        rows.join(",\n"),
        skipped.join(",")
    );
    std::fs::write(&out, json).unwrap();
    println!("wrote {}", out.display());
}
