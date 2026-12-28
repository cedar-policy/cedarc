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

//! `cedarc` compiles a Cedar policy set and its schema to a compiled policy set that `cedarx` loads
//! and runs. This crate is the library behind the `cedarc` command line. It reads the policies and
//! the schema (from cedar-policy's types, or from Cedar's text, JSON and protobuf formats),
//! converts them to the types of the kernel crate `cedarc-kernel` (`kernel/`), which holds the
//! compiler passes, hashes the input, and formats the kernel's errors as messages.
//!
//! In this documentation, the *compiled policy set* is the `.cepa` file written by
//! `cedarc --policies`, and the *compiled schema* is the `.cesc` file written by
//! `cedarc --schema <file> <output.cesc>` or `--out-schema`.
//!
//! A schema is *non-vacuous* if it has at least one request environment: some action of the
//! schema applies to some principal type and some resource type. No request conforms to a schema
//! that is not non-vacuous, and every compilation function of this crate rejects such a schema
//! with the error "schema has no request environment: no action applies to a principal type and
//! a resource type", even for an empty policy set.
//!
//! [`compile`] compiles a policy set for a schema. [`compile_schema_from`] compiles a schema to a
//! compiled schema (a `.cesc` file), and [`relink`] adds links to and removes links from a
//! compiled policy set with templates, without compiling the policies again.
//!
//! The kernel is proved to compute the same bytes as the Lean compiler of `spec/CedarcSpec/Exec`.
//! The code of this crate is not proved: it is tested against the Lean `cedarc`
//! (`spec/Cli/Cedarc.lean`). `GUARANTEES.md` §3 lists which theorems cover which entry point.

#![deny(rustdoc::broken_intra_doc_links, rustdoc::private_intra_doc_links)]

pub mod convert;
pub mod dump;
pub mod error;
pub mod input;

pub use cedarc_kernel::bytecode::{Kind, Metadata};
pub use error::CompileError;
pub use input::{
    Format, Input, decode_pb, from_ast, from_ast_schema, from_pb, parse_links, parse_policies,
    parse_schema,
};

use cedar_policy::proto::models;
use cedar_policy_core::ast;
use cedarc_kernel::authorizer;
use cedarc_kernel::bytecode::PCompiledPolicySet;
use cedarc_kernel::err::SetTErr;
use cedarc_kernel::ir::Code;
use cedarc_kernel::prog::compile_prog;
use cedarc_kernel::relink::{compile_relink_1, compile_relink_2};
use cedarc_kernel::schema_check::{MAX_DEPTH, compile_schema_encoded, encode_tables, tables_of};
use cedarc_kernel::schema_decode::decode_schema;
use cedarc_kernel::schema_decompile::decompile_schema;
use cedarc_kernel::schema_tables::Node;
use cedarc_kernel::tinput::{TInput, TemplateLinkedPolicy};
use cedarc_kernel::types::{Effect, Name, Schema, Uid};
use cedarc_kernel::wire::encode_policy_set;
use prost::Message;
use sha2::{Digest, Sha256};
use std::rc::Rc;

/// Compiles the policy set `ps` for `schema` to a compiled policy set of kind `kind`, and returns
/// its bytes.
///
/// The policies are typed against `schema` and compiled, and the compiled policy set is checked
/// with [`check_limits`]. Its metadata holds `input_hash`, the id of `schema` ([`schema_id`]) and
/// no payload. The caller computes `input_hash`, a 32-byte hash of its input, for example
/// [`input_hash`] of the protobuf encoding of `ps`.
///
/// The compiler rejects the policy set with [`CompileError::Compile`] if `schema` has no request
/// environment (see the crate documentation).
///
/// The conversion of `ps` and `schema` ([`from_ast`]) is tested, not proved. The compilation after
/// it is [`compile_policy_set_encoded`].
pub fn compile(
    ps: &cedar_policy::PolicySet,
    schema: &cedar_policy::Schema,
    kind: Kind,
    input_hash: [u8; 32],
) -> Result<Vec<u8>, CompileError> {
    let input = from_ast(ps, schema)?;
    let md = Metadata {
        hash: input_hash.to_vec(),
        schema_id: schema_id(&input.schema),
        payload: Vec::new(),
        sections: Vec::new(),
    };
    let full = matches!(kind, Kind::Full);
    let b = compile_policy_set_encoded(&input, kind, &md)?;
    check_limits(&b, if full { &Kind::Full } else { &Kind::Decision })?;
    Ok(b)
}

/// Compiles `schema` and returns the bytes of the compiled schema, the contents of the `.cesc`
/// file that `cedarc --schema <file> <output.cesc>` writes.
///
/// A schema that is not well formed, or that has no request environment (see the crate
/// documentation), is an error.
pub fn compile_schema_from(schema: &cedar_policy::Schema) -> Result<Vec<u8>, CompileError> {
    compile_schema(&convert::schema(schema.as_ref()).map_err(CompileError::Schema)?)
}

/// `check_limits` checks that the given `bytes` represent a compiled policy set of `kind` full or
/// decision, and checks that the decoder of `cedarx` supports it. This means checking that the
/// bytes can be decoded into a policy set, the programs are within the limits of the format and
/// verify, the decoded program is of the expected kind, the links are well formed and the strings
/// (the payload, the ids and the uids of the links) are UTF-8.
///
/// [`compile_policy_set_encoded`] and [`relink`] can return a compiled policy set that fails this
/// check: the encoder fails only on what the format cannot express and on a compiled policy set of
/// more than 2^30 bytes, and it can write a program beyond the limits that every runtime accepts
/// (`docs/BYTECODE_DESIGN.md` §4.5). [`compile`] and the `cedarc` command line call `check_limits`
/// before they return or write a compiled policy set.
///
/// The Lean `cedarc` makes the same check with `Cli.Decode.decodeArtifact`
/// (`spec/Cli/Decode.lean`), which does not verify the programs. Neither check is proved.
pub fn check_limits(bytes: &[u8], kind: &Kind) -> Result<(), CompileError> {
    let limits = |m: String| {
        CompileError::Limits(format!("the compiled policy set exceeds the limits: {m}"))
    };
    let not_utf8 = || limits("string is not UTF-8".to_string());
    let t =
        cedarx_kernel::decode_policy_set(&bytes.to_vec()).map_err(|e| limits(format!("{e:?}")))?;
    let (code, name) = match kind {
        Kind::Full => (cedarx_kernel::KIND_FULL, "full"),
        Kind::Decision => (cedarx_kernel::KIND_DECISION, "decision"),
    };
    if t.kind != code {
        let other = if t.kind == cedarx_kernel::KIND_FULL {
            "full"
        } else {
            "decision"
        };
        return Err(limits(format!(
            "a {other} program, expected a {name} program"
        )));
    }
    if std::str::from_utf8(&t.payload).is_err()
        || t.ids.iter().any(|id| std::str::from_utf8(id).is_err())
    {
        return Err(not_utf8());
    }
    for tpl in &t.links.templates {
        if std::str::from_utf8(&tpl.id).is_err() {
            return Err(not_utf8());
        }
    }
    for l in &t.links.links {
        let tpl = &t.links.templates[l.tpl as usize];
        for (test, o) in [(tpl.ptest, l.principal), (tpl.rtest, l.resource)] {
            if test != cedarx_kernel::TEST_NONE && !link_uid_utf8(&l.uids, o) {
                return Err(not_utf8());
            }
        }
    }
    Ok(())
}

/// Checks whether the type and the id of the UID at offset `o` of the UIDs of a link are UTF-8 (the
/// layout of the arena: tag, `[u32 tlen][type][u32 elen][eid]`).
fn link_uid_utf8(uids: &[u8], o: usize) -> bool {
    // `decode_policy_set` accepted the compiled policy set and wrote `uids` in this layout, so the
    // reads are in bounds; a read out of range gives `false`.
    let word = |o: usize| {
        let b = uids.get(o..o.checked_add(4)?)?;
        Some(u32::from_le_bytes(b.try_into().ok()?) as usize)
    };
    let parts = || {
        let tl = word(o + 1)?;
        let el = word(o + 5 + tl)?;
        let ty = uids.get(o + 5..o + 5 + tl)?;
        let eid = uids.get(o + 9 + tl..o + 9 + tl + el)?;
        Some(std::str::from_utf8(ty).is_ok() && std::str::from_utf8(eid).is_ok())
    };
    parts().unwrap_or(false)
}

/// Assembles and encodes the compiler IR `c` of a policy set without templates, and returns the
/// bytes of the compiled policy set. `c` is the full or the decision program, with `nres` result
/// slots, `policies` holds the id and effect of each policy, and the metadata is [`metadata`] of
/// the input bytes `pb` and `schema`, without payload.
///
/// This function runs only the last passes of the compiler. The differential tests of
/// `cedarx-integration` use it to encode the IR printed by `cedarc-dump --ir`, and compare the
/// bytes with those of the Lean `cedarc`.
///
/// In the Lean spec, it is `compileProg` followed by `Wire.encodePolicySet`
/// (`spec/CedarcSpec/Exec/Authorizer.lean`).
pub fn encode_from_code(
    pb: &[u8],
    schema: &Schema,
    kind: Kind,
    nres: usize,
    c: &Code,
    policies: Vec<(Vec<u8>, Effect)>,
) -> Result<Vec<u8>, CompileError> {
    let ets = &schema.ets;
    let prog = compile_prog(ets, nres, c).map_err(|e| CompileError::Compile(error::compile(&e)))?;
    let cps = PCompiledPolicySet {
        kind,
        prog,
        policies,
        templates: Vec::new(),
        links: Vec::new(),
        forbids: None,
        links_digest: Vec::new(),
    };
    encode_policy_set(&metadata(pb, schema, Vec::new()), &cps)
        .map_err(|e| CompileError::Compile(error::wire(&e)))
}

/// Computes the id of `schema`: the SHA-256 of the tables of the compiled schema. This is the id
/// written in the header of the compiled schema, and in the metadata of the compiled policy sets
/// compiled for `schema`. It is 32 zeros when the tables cannot be computed (then the schema cannot
/// be compiled either).
///
/// In the Lean spec, it is the SHA-256 of `Schema.tablesOf schema` (`spec/Cli/Cedarc.lean`), and
/// the zeros are the default of `Wire.Metadata`.
pub fn schema_id(schema: &Schema) -> Vec<u8> {
    match tables_of(schema) {
        Ok(t) => Sha256::digest(&t).to_vec(),
        Err(_) => vec![0; 32],
    }
}

/// Builds the metadata of a compiled policy set for the input bytes `bytes`: their SHA-256 as
/// input hash, the [`schema_id`] of `schema`, the payload `payload` and no sections.
///
/// With `bytes` the contents of the policies file, this is the metadata the Lean `cedarc`
/// writes (`spec/Cli/Cedarc.lean`).
pub fn metadata(bytes: &[u8], schema: &Schema, payload: Vec<u8>) -> Metadata {
    Metadata {
        hash: Sha256::digest(bytes).to_vec(),
        schema_id: schema_id(schema),
        payload,
        sections: Vec::new(),
    }
}

/// Decodes the compiled schema `cesc` (a `.cesc` file written by `cedarc`) back to a
/// schema, and returns it with its id. The schema can then be used to compile policies
/// ([`from_ast_schema`]) without the source of the schema.
///
/// **Assumption.** `cesc` is assumed to come from `cedarc`: the tables are those of a
/// well-formed schema. `cedarc` does not check it, and the typing pass uses the tables to
/// omit run-time checks, so tables that are not those of a schema can change decisions
/// (for example, with an entity hierarchy that is not transitive, `in` can be typed `false`
/// where Cedar says `true`). Checking where a `.cesc` comes from and that it is not corrupted,
/// for example with a signature, is the responsibility of whoever runs `cedarc` or `cedarx`. A schema given as
/// a Cedar schema (`schema_id`, `from_ast`) does not rely on this.
///
/// The one check made is that the id in the header is the SHA-256 of the tables. With a well-formed
/// `.cesc` the schema is the one the tables were compiled from, so the compiled policy sets are
/// those of the Cedar-schema path, with the same id.
///
/// In the Lean spec, the assumption is `FromCompileSchema`
/// (`spec/CedarcSpec/Exec/Provenance.lean`), the check is `IdIsTablesHash`, and the compilation
/// from a compiled schema is `compilePolicySetEncodedHC`
/// (`spec/CedarcSpec/Exec/SchemaDecompile.lean`).
pub fn schema_of_cesc(cesc: &[u8]) -> Result<(Schema, Vec<u8>), CompileError> {
    let bad = CompileError::Schema;
    let (id, cs) = decode_schema(&cesc.to_vec())
        .map_err(|e| bad(format!("compiled schema: {}", error::read(&e))))?;
    let t = encode_tables(Vec::new(), &cs).map_err(|e| bad(error::schema(&e)))?;
    if Sha256::digest(&t).to_vec() != id {
        return Err(bad(
            "compiled schema: the schema id is not the SHA-256 of the tables".to_string(),
        ));
    }
    if too_deep(&cs.nodes) {
        return Err(bad("compiled schema: type nested too deeply".to_string()));
    }
    let schema = decompile_schema(&cs).map_err(|e| bad(error::decompile(&e)))?;
    Ok((schema, id))
}

/// Checks whether a node of `nodes` has a type nested deeper than `MAX_DEPTH`, the bound
/// that the schema compiler enforces. `decompile_schema` recurses once per level, so a file with a
/// long chain of set nodes and the right hash would overflow the stack. A child at an index
/// that is not below its parent is skipped here, and `decompile_schema` rejects it.
fn too_deep(nodes: &[Node]) -> bool {
    let mut depth: Vec<usize> = Vec::with_capacity(nodes.len());
    for (i, n) in nodes.iter().enumerate() {
        let below = |j: usize| if j < i { depth[j] } else { 0 };
        let d = 1 + match n {
            Node::Set(j) => below(*j),
            Node::Record(fs) => fs.iter().map(|f| below(f.2)).max().unwrap_or(0),
            _ => 0,
        };
        if d > MAX_DEPTH {
            return true;
        }
        depth.push(d);
    }
    false
}

/// Computes the input hash that `cedarc` writes in the metadata of a compiled policy set. Without a
/// links file, it is the SHA-256 of the policies file `policies`. With a links file `links`, it is
/// the SHA-256 of `u64 len(policies) ‖ policies ‖ u64 len(links) ‖ links`, with the lengths
/// little-endian. The schema is not hashed: the schema id ties the compiled policy set to its
/// schema.
pub fn input_hash(policies: &[u8], links: Option<&[u8]>) -> Vec<u8> {
    match links {
        None => Sha256::digest(policies).to_vec(),
        Some(l) => {
            let mut h = Sha256::new();
            h.update((policies.len() as u64).to_le_bytes());
            h.update(policies);
            h.update((l.len() as u64).to_le_bytes());
            h.update(l);
            h.finalize().to_vec()
        }
    }
}

/// Compiles the policy set and schema in `input` to a compiled policy set of kind `kind` with
/// metadata `md`, and returns its bytes. An error is returned as [`CompileError::Compile`], with
/// the message of the Lean `cedarc`. A schema with no request environment is an error (see the
/// crate documentation).
///
/// For a policy set with templates, the compiled policy set holds a links digest: the SHA-256 of
/// the links and of the ids of their templates.
///
/// In the Lean spec, it is `compilePolicySetEncodedH input.tinput input.schema kind md H` with `H`
/// SHA-256 (`spec/CedarcSpec/Exec/Authorizer.lean`), which the Lean
/// `cedarc --policies` writes (`spec/Cli/Cedarc.lean`). `rust_cedarc_policy_set_encoded`
/// (`cedarc/verif/CedarcProofs/RustCompilerSoundness.lean`) proves that, if this function returns
/// bytes, they are the bytes of `compilePolicySetEncodedH`. `cedarc_cedarx_end_to_end` and its
/// variants (`verif/Verif/CompilerRuntimeComposition.lean`) prove that the cedarx kernel, run on
/// these bytes and on those of [`compile_schema`], returns Cedar's response.
pub fn compile_policy_set_encoded(
    input: &Input,
    kind: Kind,
    md: &Metadata,
) -> Result<Vec<u8>, CompileError> {
    let md = Metadata {
        hash: md.hash.clone(),
        schema_id: md.schema_id.clone(),
        payload: md.payload.clone(),
        sections: md.sections.clone(),
    };
    compile_policy_set_encoded_h(&input.tinput, &input.schema, kind, md)
        .map_err(|e| CompileError::Compile(error::set_t(&e, &input.tinput, &input.schema)))
}

/// Compiles `schema` (in the kernel's types) and returns the bytes of the compiled schema, with
/// [`schema_id`] in its header. An error is returned as [`CompileError::Schema`], with the message
/// of the Lean `cedarc`. A schema with no request environment is an error (see the crate
/// documentation).
///
/// The bytes are what the Lean `cedarc --schema` writes (`spec/Cli/Cedarc.lean`):
/// `tablesOf schema >>= fun t => compileSchemaEncoded (H t) schema`, with `H` SHA-256.
/// `rust_cedarc_schema` (`cedarc/verif/CedarcProofs/RustCompilerSoundness.lean`) proves that, if
/// this function returns bytes, they are those bytes.
pub fn compile_schema(schema: &Schema) -> Result<Vec<u8>, CompileError> {
    let bad = |e| CompileError::Schema(error::schema(&e));
    let t = tables_of(schema).map_err(bad)?;
    let id = Sha256::digest(&t).to_vec();
    compile_schema_encoded(&id, schema).map_err(bad)
}

/// [`compile_policy_set_encoded`] with the kernel's error code. The kernel compiles in two stages.
/// With templates, the first stage returns the bytes the links digest is computed from, and the
/// second stage writes their SHA-256 into the compiled policy set.
#[allow(clippy::result_large_err)]
fn compile_policy_set_encoded_h(
    inp: &TInput,
    schema: &Schema,
    kind: Kind,
    md: Metadata,
) -> Result<Vec<u8>, SetTErr> {
    let (cps, md, di) = authorizer::compile_policy_set_encoded_h_1(inp, schema, kind, md)?;
    let d = Sha256::digest(&di).to_vec();
    authorizer::compile_policy_set_encoded_h_2(cps, &md, &d)
}

/// The errors of [`relink`], [`relink_links`] and [`relink_links_json`]. The command line adds the
/// name of the links file to the messages of `Parse` and `Static`. The three cases are those of
/// the Lean `cedarc relink` (`spec/Cli/Cedarc.lean`).
#[derive(Debug)]
pub enum RelinkError {
    /// The links cannot be parsed: the message of the protobuf or JSON parser.
    Parse(String),
    /// The links include a static policy of this id, which cannot be added by relinking.
    Static(String),
    /// The relink failed: the message of the kernel's error.
    Relink(String),
}

impl std::fmt::Display for RelinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RelinkError::Parse(e) => write!(f, "cannot parse the links: {e}"),
            RelinkError::Static(id) => write!(f, "{id} is a static policy"),
            RelinkError::Relink(e) => f.write_str(e),
        }
    }
}

impl std::error::Error for RelinkError {}

/// Converts a protobuf entity UID to the kernel's `Uid`. A UID without a type gets the type with
/// an empty name.
///
/// The Lean `cedarc` reads `Proto.EntityUID` the same way: a missing type is the default `Name`.
fn proto_uid(u: &models::EntityUid) -> Uid {
    let ty = match &u.ty {
        Some(n) => Name {
            id: Rc::new(n.id.as_bytes().to_vec()),
            path: Rc::new(n.path.iter().map(|c| c.as_bytes().to_vec()).collect()),
        },
        None => Name {
            id: Rc::new(Vec::new()),
            path: Rc::new(Vec::new()),
        },
    };
    Uid {
        ty,
        eid: Rc::new(u.eid.as_bytes().to_vec()),
    }
}

/// Converts a protobuf policy to a link of the kernel's input. The id of the link is the link id
/// of a template link, or the empty string if it has none. A policy that is not a template link
/// (a static policy) gets the id of its template, which is how the kernel represents static
/// policies. The slots are bound in the order `?principal`, then `?resource`.
///
/// In the Lean spec, it is `Proto.Policy.toTemplateLinkedPolicy` (`CedarProto/Policy.lean` of
/// cedar-spec). The empty id of a link without an id is the default value that Lean's `panic!`
/// returns there.
fn proto_link(p: &models::Policy) -> TemplateLinkedPolicy {
    let template_id = p.template_id.as_bytes().to_vec();
    let id = if p.is_template_link {
        p.link_id.clone().unwrap_or_default().into_bytes()
    } else {
        template_id.clone()
    };
    let mut slot_env = Vec::new();
    if let Some(u) = &p.principal_euid {
        slot_env.push((b"?principal".to_vec(), proto_uid(u)));
    }
    if let Some(u) = &p.resource_euid {
        slot_env.push((b"?resource".to_vec(), proto_uid(u)));
    }
    TemplateLinkedPolicy {
        id,
        template_id,
        slot_env,
    }
}

/// Parses the protobuf `PolicySet` `pb` and returns its links, in the order of the message, to be
/// added by [`relink_with_links`]. The templates of `pb` are ignored. A static policy in `pb` is
/// an error ([`RelinkError::Static`]).
///
/// The Lean `cedarc relink` reads the links file the same way (`spec/Cli/Cedarc.lean`).
pub fn relink_links(pb: &[u8]) -> Result<Vec<TemplateLinkedPolicy>, RelinkError> {
    let ps = models::PolicySet::decode(pb).map_err(|e| RelinkError::Parse(e.to_string()))?;
    let links: Vec<TemplateLinkedPolicy> = ps.links.iter().map(proto_link).collect();
    if let Some(l) = links.iter().find(|l| l.id == l.template_id) {
        return Err(RelinkError::Static(
            String::from_utf8_lossy(&l.id).into_owned(),
        ));
    }
    Ok(links)
}

/// Parses the JSON links file `b` and returns its links, in the order of the file, to be added by
/// [`relink_with_links`]. The file is a list of template links in the format of cedar-policy's
/// JSON policy sets ([`parse_links`]). A link whose id is the id of its template is an error
/// ([`RelinkError::Static`]), as in [`relink_links`].
///
/// The Lean `cedarc` has no JSON links file.
pub fn relink_links_json(b: &[u8]) -> Result<Vec<TemplateLinkedPolicy>, RelinkError> {
    let ls = parse_links(b).map_err(|e| RelinkError::Parse(e.to_string()))?;
    let mut links = Vec::new();
    for l in ls {
        let mut slot_env = Vec::new();
        for slot in [ast::SlotId::principal(), ast::SlotId::resource()] {
            if let Some(u) = l.values.get(&slot) {
                slot_env.push((slot.to_string().into_bytes(), convert::uid(u)));
            }
        }
        links.push(TemplateLinkedPolicy {
            id: l.new_id.as_ref().as_bytes().to_vec(),
            template_id: l.template_id.as_ref().as_bytes().to_vec(),
            slot_env,
        });
    }
    if let Some(l) = links.iter().find(|l| l.id == l.template_id) {
        return Err(RelinkError::Static(
            String::from_utf8_lossy(&l.id).into_owned(),
        ));
    }
    Ok(links)
}

/// Relinks the compiled policy set `art`: removes the links whose ids are in `removes`, adds the
/// links of the protobuf `PolicySet` `links_pb`, and returns the bytes of the new compiled policy
/// set. `cesc` is the compiled schema of the schema `art` was compiled for. This is
/// [`relink_with_links`] of [`relink_links`]`(links_pb)`.
///
/// The bytes are what the Lean `cedarc relink` writes (`spec/Cli/Cedarc.lean`).
pub fn relink(
    art: &[u8],
    cesc: &[u8],
    links_pb: &[u8],
    removes: &[&str],
) -> Result<Vec<u8>, RelinkError> {
    relink_with_links(art, cesc, relink_links(links_pb)?, removes)
}

/// Relinks the compiled policy set `art`: removes the links whose ids are in `removes`, adds the
/// links `a` after the others, and returns the bytes of the new compiled policy set. `cesc` is the
/// compiled schema of the schema `art` was compiled for. The policies are not compiled again: the
/// programs and the metadata are copied, and only the links and the links digest are written again.
///
/// It fails if `art` is not a compiled policy set with templates written by `cedarc`, if `cesc` is
/// for another schema, if an id of `removes` is not a link of `art`, if an id of `a` is used twice
/// or is already the id of a static policy, a template or a kept link, and if a link of `a` names
/// no template of `art`, does not bind the slots of its template, or binds UIDs whose types the
/// template does not accept. The result is not checked with [`check_limits`].
///
/// In the Lean spec, it is `compileRelink` with `H` SHA-256 (`spec/CedarcSpec/Exec/Relink.lean`).
/// `rust_cedarc_relink` (`cedarc/verif/CedarcProofs/RustCompilerSoundness.lean`) proves that, if
/// this function returns bytes, they are the bytes of `compileRelink`. `compileRelink_eq`
/// (`spec/CedarcSpec/Thm/Relink.lean`) relates the relink to a compile: if `art` was compiled from
/// an input with templates, with metadata `md` without sections, and `cesc` from the same schema,
/// the relink returns the bytes that [`compile_policy_set_encoded`] returns on the input with the
/// links removed and added, and the same `md`. It assumes that every removed id is a link of `art`
/// and that every added id is fresh.
pub fn relink_with_links(
    art: &[u8],
    cesc: &[u8],
    a: Vec<TemplateLinkedPolicy>,
    removes: &[&str],
) -> Result<Vec<u8>, RelinkError> {
    let rm: Vec<Vec<u8>> = removes.iter().map(|r| r.as_bytes().to_vec()).collect();
    let fail = |e| RelinkError::Relink(error::relink(&e));
    let (sp, rows, di) = compile_relink_1(&art.to_vec(), &cesc.to_vec(), &a, &rm).map_err(fail)?;
    let d = Sha256::digest(&di).to_vec();
    compile_relink_2(sp, rows, &d).map_err(fail)
}
