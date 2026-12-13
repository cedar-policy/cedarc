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

//! The inputs of `cedarc`: the protobuf `ValidationRequest` (schema = 1, policies = 2,
//! as `cedarx/src/cedar.rs` writes it and `ValidationRequestT` reads it,
//! `spec/CedarxProto/TInput.lean`), cedar-policy's `Schema` and `PolicySet`, and a schema
//! and a policy set in one of Cedar's formats (`parse_schema`, `parse_policies`). All are
//! read with cedar-policy, so all go through `convert.rs`.

use std::collections::HashMap;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy_core::{ast, est};
use cedarc_kernel::tinput::{TInput, tinput_of_lists};
use cedarc_kernel::types::Schema;

use crate::error::CompileError;
use crate::{convert, error};

/// The kernel input: the schema, and the policy set split as `TInput.ofProto`
/// (`spec/CedarxProto/TInput.lean:64`, the kernel's `tinput_of_lists`): the static policies
/// (the links whose id is their template's id), linked, in the order of the links; the
/// templates that no static policy uses and the other links, in input order.
pub struct Input {
    pub schema: Schema,
    pub tinput: TInput,
}

/// The kernel input of cedar-policy's schema and policy set: the templates and links of the
/// set, in the order of the protobuf `PolicySet` cedar-policy writes, split by the kernel.
pub fn from_ast(
    ps: &cedar_policy::PolicySet,
    s: &cedar_policy::Schema,
) -> Result<Input, CompileError> {
    let schema = convert::schema(s.as_ref()).map_err(CompileError::Schema)?;
    from_ast_schema(ps, schema)
}

/// `from_ast` with the kernel's schema given, as `schema_of_cesc` returns it.
pub fn from_ast_schema(
    ps: &cedar_policy::PolicySet,
    schema: Schema,
) -> Result<Input, CompileError> {
    let ps: &ast::PolicySet = ps.as_ref();
    let mut ts = Vec::new();
    for t in ps.all_templates() {
        ts.push(convert::template(t).map_err(CompileError::Input)?);
    }
    let mut ls = Vec::new();
    for p in ps.policies() {
        ls.push(convert::link(p));
    }
    let tinput = tinput_of_lists(&ts, &ls).map_err(|e| CompileError::Input(error::link(&e)))?;
    Ok(Input { schema, tinput })
}

fn varint(b: &[u8], pos: &mut usize) -> Result<u64, String> {
    let mut v: u64 = 0;
    let mut shift = 0;
    loop {
        let Some(&byte) = b.get(*pos) else {
            return Err(format!("truncated varint at byte {pos}"));
        };
        *pos += 1;
        if shift >= 64 {
            return Err(format!("varint too long at byte {pos}"));
        }
        v |= u64::from(byte & 0x7f) << shift;
        if byte < 0x80 {
            return Ok(v);
        }
        shift += 7;
    }
}

/// The bytes of fields 1 and 2 of a `ValidationRequest`. A field that occurs more than
/// once is the concatenation of its occurrences, which protobuf decodes as their merge.
fn split(b: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let (mut schema, mut policies) = (Vec::new(), Vec::new());
    let mut pos = 0;
    while pos < b.len() {
        let tag = varint(b, &mut pos)?;
        match tag & 7 {
            0 => {
                varint(b, &mut pos)?;
            }
            1 | 5 => pos += if tag & 7 == 1 { 8 } else { 4 },
            2 => {
                let n = varint(b, &mut pos)? as usize;
                let Some(field) = pos.checked_add(n).and_then(|end| b.get(pos..end)) else {
                    return Err(format!("truncated field at byte {pos}"));
                };
                match tag >> 3 {
                    1 => schema.extend_from_slice(field),
                    2 => policies.extend_from_slice(field),
                    _ => {}
                }
                pos += n;
            }
            w => return Err(format!("wire type {w} at byte {pos}")),
        }
    }
    if pos > b.len() {
        return Err("truncated field at the end".to_string());
    }
    Ok((schema, policies))
}

/// The schema and the policy set of a protobuf `ValidationRequest`, decoded by cedar-policy.
pub fn decode_pb(
    b: &[u8],
) -> Result<(cedar_policy::Schema, cedar_policy::PolicySet), CompileError> {
    let (s, p) = split(b).map_err(CompileError::Input)?;
    let schema = cedar_policy::Schema::decode_unchecked(&s[..])
        .map_err(|e| CompileError::Input(format!("schema: {e}")))?;
    let ps = cedar_policy::PolicySet::decode_unchecked(&p[..])
        .map_err(|e| CompileError::Input(format!("policies: {e}")))?;
    Ok((schema, ps))
}

/// The kernel input of a protobuf `ValidationRequest`.
pub fn from_pb(b: &[u8]) -> Result<Input, CompileError> {
    let (schema, ps) = decode_pb(b)?;
    from_ast(&ps, &schema)
}

/// The formats of `parse_policies` and `parse_schema`, as `--policies-format` and
/// `--schema-format` name them: Cedar text (`.cedar`, `.cedarschema`), cedar-policy's JSON
/// format, cedar-policy's protobuf messages (`PolicySet`, `Schema`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Format {
    Cedar,
    Json,
    Protobuf,
}

impl Format {
    /// The name the command line uses: `cedar`, `json` or `pb`.
    pub fn as_str(self) -> &'static str {
        match self {
            Format::Cedar => "cedar",
            Format::Json => "json",
            Format::Protobuf => "pb",
        }
    }
}

impl std::fmt::Display for Format {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::str::FromStr for Format {
    type Err = CompileError;

    fn from_str(s: &str) -> Result<Format, CompileError> {
        match s {
            "cedar" => Ok(Format::Cedar),
            "json" => Ok(Format::Json),
            "pb" => Ok(Format::Protobuf),
            f => Err(CompileError::Input(format!(
                "unknown format {f} (cedar, json or pb)"
            ))),
        }
    }
}

fn text(b: &[u8]) -> Result<&str, CompileError> {
    std::str::from_utf8(b).map_err(|e| CompileError::Input(format!("not UTF-8: {e}")))
}

/// The template links of `b`, a JSON array in the shape of the `templateLinks` of
/// cedar-policy's JSON policy-set format (`templateId`, `newId`, `values`), read with
/// cedar-policy-core's `est::TemplateLink`.
pub fn parse_links(b: &[u8]) -> Result<Vec<est::TemplateLink>, CompileError> {
    serde_json::from_slice(b).map_err(|e| CompileError::Input(e.to_string()))
}

/// The policy set of `b` in `format`: Cedar text, cedar-policy's JSON policy-set format, or a
/// protobuf `PolicySet`. `links` (the bytes of a links file, `parse_links`) are linked in
/// order with `PolicySet::link`; they are only accepted with Cedar text, since the other two
/// formats carry their links.
pub fn parse_policies(
    b: &[u8],
    format: Format,
    links: Option<&[u8]>,
) -> Result<cedar_policy::PolicySet, CompileError> {
    let input = |e: &dyn std::fmt::Display| CompileError::Input(e.to_string());
    let mut ps = match format {
        Format::Cedar => text(b)?
            .parse::<cedar_policy::PolicySet>()
            .map_err(|e| input(&e))?,
        Format::Json => cedar_policy::PolicySet::from_json_str(text(b)?).map_err(|e| input(&e))?,
        Format::Protobuf => cedar_policy::PolicySet::decode_unchecked(b).map_err(|e| input(&e))?,
    };
    if let Some(l) = links {
        if format != Format::Cedar {
            return Err(CompileError::Input(format!(
                "links are only read with Cedar text policies, a {format} policy set carries its links"
            )));
        }
        let links = parse_links(l).map_err(|e| CompileError::Input(format!("links: {e}")))?;
        for est::TemplateLink {
            template_id,
            new_id,
            values,
        } in links
        {
            let vals: HashMap<cedar_policy::SlotId, cedar_policy::EntityUid> = values
                .into_iter()
                .map(|(k, v)| (k.into(), v.into()))
                .collect();
            let (t, n) = (template_id.to_string(), new_id.to_string());
            ps.link(
                cedar_policy::PolicyId::new(&t),
                cedar_policy::PolicyId::new(&n),
                vals,
            )
            .map_err(|e| CompileError::Input(format!("links: {n}: {e}")))?;
        }
    }
    Ok(ps)
}

/// The schema of `b` in `format`: Cedar schema text, cedar-policy's JSON schema format, or a
/// protobuf `Schema`.
pub fn parse_schema(b: &[u8], format: Format) -> Result<cedar_policy::Schema, CompileError> {
    let schema = |e: &dyn std::fmt::Display| CompileError::Schema(e.to_string());
    match format {
        Format::Cedar => cedar_policy::Schema::from_cedarschema_str(text(b)?)
            .map(|(s, _)| s)
            .map_err(|e| schema(&e)),
        Format::Json => cedar_policy::Schema::from_json_str(text(b)?).map_err(|e| schema(&e)),
        Format::Protobuf => cedar_policy::Schema::decode_unchecked(b).map_err(|e| schema(&e)),
    }
}
