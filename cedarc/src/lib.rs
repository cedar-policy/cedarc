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

//! The trusted glue of `cedarc`: reading the input (protobuf `ValidationRequest`, Cedar's
//! text, JSON and protobuf formats, or cedar-policy's AST, through `cedar-policy-core`) into
//! the kernel's types, the hash, and the error messages. The compiler passes are in the kernel crate (`kernel/`).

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
use cedar_policy::proto::traits::Protobuf;
use cedar_policy_core::ast;
use cedarc_kernel::authorizer;
use cedarc_kernel::bytecode::PCompiledPolicySet;
use cedarc_kernel::err::SetTErr;
use cedarc_kernel::ir::Code;
use cedarc_kernel::prog::compile_prog;
use cedarc_kernel::relink::{compile_relink_1, compile_relink_2};
use cedarc_kernel::schema_check::{MAX_DEPTH, compile_schema_artifact, encode_tables, tables_of};
use cedarc_kernel::schema_decode::decode_schema;
use cedarc_kernel::schema_decompile::decompile_schema;
use cedarc_kernel::schema_tables::Node;
use cedarc_kernel::tinput::{TInput, TemplateLinkedPolicy};
use cedarc_kernel::types::{Effect, Name, Schema, Uid};
use cedarc_kernel::wire::encode_policy_set;
use prost::Message;
use sha2::{Digest, Sha256};
use std::rc::Rc;

/// The artifact of `ps` for `schema`, as `cedarc compile --policies <ps.pb> --schema <schema>`
/// writes it for the protobuf encoding of `ps`: typed against `schema`, compiled for `kind`, and
/// checked with [`check_limits`]. The metadata has the SHA-256 of the protobuf encoding of `ps`
/// as input hash, the id of `schema` as schema id and no payload.
pub fn compile(
    ps: &cedar_policy::PolicySet,
    schema: &cedar_policy::Schema,
    kind: Kind,
) -> Result<Vec<u8>, CompileError> {
    let input = from_ast(ps, schema)?;
    let pb = ps
        .encode()
        .map_err(|e| CompileError::Input(format!("policies: {e}")))?;
    let md = Metadata {
        hash: input_hash(&pb, None),
        schema_id: schema_id(&input.schema),
        payload: Vec::new(),
        sections: Vec::new(),
    };
    let full = matches!(kind, Kind::Full);
    let b = compile_artifact(&input, kind, &md)?;
    check_limits(&b, if full { &Kind::Full } else { &Kind::Decision })?;
    Ok(b)
}

/// The compiled schema (the bytes of a `.cesc`) of `schema`, as `cedarc schema` writes it.
pub fn compile_schema_from(schema: &cedar_policy::Schema) -> Result<Vec<u8>, CompileError> {
    compile_schema(&convert::schema(schema.as_ref()).map_err(CompileError::Schema)?)
}

/// Whether `bytes` is an artifact of `kind` that the loader of `cedarx` accepts: it decodes,
/// its programs verify, its strings are UTF-8 and the program is of that kind. `cedarc` calls
/// it on what it writes, and the `cedarc` command line reports a failure as the artifact
/// exceeding the limits.
pub fn check_limits(bytes: &[u8], kind: &Kind) -> Result<(), CompileError> {
    let limits = |m: String| CompileError::Limits(format!("the artifact exceeds the limits: {m}"));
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

/// Whether the type and the id of the UID at offset `o` of the UIDs of a link are UTF-8 (the
/// layout of the arena: tag, `[u32 tlen][type][u32 elen][eid]`).
fn link_uid_utf8(uids: &[u8], o: usize) -> bool {
    // `decode_policy_set` accepted the artifact and wrote `uids` in this layout, so the reads are
    // in bounds; a read out of range gives `false`.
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

/// The artifact of a policy set without templates from its structured code `c` (what
/// `fullProg` or `decisionProg` gives `compileProg`, `CedarcSpec/Exec/Authorizer.lean:94-116`):
/// `compileProg ets nres c`, then `Wire.encodePolicySet` with the metadata of
/// `Cli/Cedarc.lean` (`metadata(pb, schema, [])`). `policies` are the id and effect
/// of each policy.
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

/// The schema id of `schema` (`Cli/Cedarc.lean`): the SHA-256 of
/// `Schema.tablesOf schema`, what `--schema` writes in the header of the compiled schema;
/// 32 zeros (the default of `Wire.Metadata`) when `tablesOf` fails.
pub fn schema_id(schema: &Schema) -> Vec<u8> {
    match tables_of(schema) {
        Ok(t) => Sha256::digest(&t).to_vec(),
        Err(_) => vec![0; 32],
    }
}

/// The metadata of `Cli/Cedarc.lean`: the SHA-256 of the input bytes `bytes`, the
/// schema id of `schema`, the payload `payload` and no sections.
pub fn metadata(bytes: &[u8], schema: &Schema, payload: Vec<u8>) -> Metadata {
    Metadata {
        hash: Sha256::digest(bytes).to_vec(),
        schema_id: schema_id(schema),
        payload,
        sections: Vec::new(),
    }
}

/// The schema, and its id, of a compiled schema `cesc` (a `.cesc` that `cedarc --schema` wrote),
/// for typing policies from it (`typePoliciesC`, `compileArtifactHC`,
/// `spec/CedarcSpec/Exec/SchemaDecompile.lean`).
///
/// **Assumption.** `cesc` is assumed to come from `compileSchema`
/// (`FromCompileSchema`, `spec/CedarcSpec/Exec/Provenance.lean`): the tables are those of a
/// well-formed schema. `cedarc` does not check it, and the typing pass uses the tables to
/// omit run-time checks, so tables that are not those of a schema can change decisions
/// (for example, with an entity hierarchy that is not transitive, `in` can be typed `false`
/// where Cedar says `true`). Checking where a `.cesc` comes from, for example with a
/// signature, is the responsibility of whoever runs `cedarc` or `cedarx`. A schema given as
/// a Cedar schema (`schema_id`, `from_ast`) does not rely on this.
///
/// The one check made is that the id in the header is the SHA-256 of the tables
/// (`IdIsTablesHash`). It catches a corrupted file, not one made by someone who writes the
/// hash of the tables they made. With a well-formed `.cesc` the schema is the one the tables
/// were compiled from, so the artifacts are those of the Cedar-schema path, with the same id.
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

/// Whether a node of `nodes` has a type nested deeper than `MAX_DEPTH`, the bound
/// `compileSchema` enforces. `decompile_schema` recurses once per level, so a file with a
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

/// The input hash of `cedarc --policies` (the hash of the artifact's metadata): the SHA-256
/// of the policies file `policies` as given; with a links file `links`, the SHA-256 of
/// `u64 len(policies) ‖ policies ‖ u64 len(links) ‖ links`, lengths little-endian. The
/// schema is not hashed: the schema id ties the artifact to its schema.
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

/// What the Lean `cedarc --full|--decision` writes for `input` (`Cli/Cedarc.lean`):
/// `compileArtifactH` with `H` SHA-256 (`compile_artifact_h`), with the metadata `md` and the
/// Lean message of an error.
pub fn compile_artifact(input: &Input, kind: Kind, md: &Metadata) -> Result<Vec<u8>, CompileError> {
    let md = Metadata {
        hash: md.hash.clone(),
        schema_id: md.schema_id.clone(),
        payload: md.payload.clone(),
        sections: md.sections.clone(),
    };
    compile_artifact_h(&input.tinput, &input.schema, kind, md)
        .map_err(|e| CompileError::Compile(error::set_t(&e, &input.tinput, &input.schema)))
}

/// What the Lean `cedarc --schema` writes for `schema` (`Cli/Cedarc.lean`):
/// `tablesOf schema >>= fun t => compileSchemaArtifact (H t) schema` with `H` SHA-256, and the
/// Lean message of an error.
pub fn compile_schema(schema: &Schema) -> Result<Vec<u8>, CompileError> {
    let bad = |e| CompileError::Schema(error::schema(&e));
    let t = tables_of(schema).map_err(bad)?;
    let id = Sha256::digest(&t).to_vec();
    compile_schema_artifact(&id, schema).map_err(bad)
}

/// `compileArtifactH inp schema kind md H` (`CedarcSpec/Exec/Authorizer.lean:283`) with `H`
/// SHA-256: the kernel's first stage returns the input of `H`, its SHA-256 is the links
/// digest the second stage writes. The error is the kernel's (`error::set_t` formats it).
#[allow(clippy::result_large_err)]
pub fn compile_artifact_h(
    inp: &TInput,
    schema: &Schema,
    kind: Kind,
    md: Metadata,
) -> Result<Vec<u8>, SetTErr> {
    let (cps, md, di) = authorizer::compile_artifact_h_1(inp, schema, kind, md)?;
    let d = Sha256::digest(&di).to_vec();
    authorizer::compile_artifact_h_2(cps, &md, &d)
}

/// Why `relink` failed, in the three cases of the Lean `cedarc --relink`
/// (`Cli/Cedarc.lean`); the command-line tool adds the file name to the first two.
#[derive(Debug)]
pub enum RelinkError {
    /// The links are not a protobuf `PolicySet` (`cannot parse {lpb}: {e}`): prost's message.
    Parse(String),
    /// The link of this id is a static policy (`{lpb}: {id} is a static policy`).
    Static(String),
    /// `compileRelink` failed: its message.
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

/// `Proto.EntityUID` read as Lean reads it: a missing type is the default name.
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

/// `Proto.Policy.toTemplateLinkedPolicy` (`CedarProto/Policy.lean:56`): the id is the link
/// id of a template link (empty if it has none, the default Lean's `panic!` returns), else
/// the template id; the slot environment binds `?principal`, then `?resource`.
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

/// The links of the protobuf `PolicySet` `pb`, in message order, as `Cli/Cedarc.lean`
/// reads them: its templates are ignored, and a link whose id is its template's id (a
/// static policy) is an error.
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

/// The links of the links file `b` (`input::parse_links`, the shape of the template links of
/// cedar-policy's JSON policy-set format), in file order, read as `relink_links` reads a
/// protobuf `PolicySet`: the slot environment binds `?principal`, then `?resource`, and a link
/// whose id is its template's id is an error.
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

/// What the Lean `cedarc --relink` writes (`Cli/Cedarc.lean`) for the artifact `art`,
/// the compiled schema `cesc`, the links message `links_pb` and the removed ids `removes`:
/// `relink_with_links` of `relink_links(links_pb)`.
pub fn relink(
    art: &[u8],
    cesc: &[u8],
    links_pb: &[u8],
    removes: &[&str],
) -> Result<Vec<u8>, RelinkError> {
    relink_with_links(art, cesc, relink_links(links_pb)?, removes)
}

/// `compileRelink` with `H` SHA-256 on the artifact `art`, the compiled schema `cesc`, the
/// links `a` and the removed ids `removes`. The kernel's first stage returns the input of
/// `H`, its SHA-256 is the links digest the second stage writes. The limits check of the Lean
/// tool (`Cli.Decode.decodeArtifact`) is not done here.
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
