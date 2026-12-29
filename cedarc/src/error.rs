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

//! Formatting of the kernel's error codes as messages. The messages are those of the Lean
//! compiler (`spec/CedarcSpec/Exec/Policy.lean`,
//! `Cedar/Validation/EnvironmentValidator.lean`, `spec/CedarcSpec/Exec/Compiler.lean`,
//! `spec/CedarxSpec/Exec/Wire.lean`, `spec/CedarcSpec/Exec/{TInput,Authorizer}.lean`,
//! `Cedar/Spec/Template.lean`, `spec/CedarcSpec/Exec/{Read,SchemaDecode,Relink}.lean`).
//!
//! Two parts of the Lean messages are not reproduced: `checkRoot` ends the message of a
//! policy that does not typecheck with `repr` of Cedar's `TypeError`, which the kernel does
//! not compute; and the `repr` of the undeclared name of `checkNames`, and of the uid of
//! `addedRow` (`Relink.lean`), is written here in the form Lean's derived `Repr` gives
//! on one line, which is not checked against Lean (Lean breaks the line past 120 columns,
//! and quotes control characters in strings differently from Rust's `{:?}`).

use cedarc_kernel::authorizer::envs_live;
use cedarc_kernel::err::{
    CompileErr, DecompileErr, Err, LinkErr, PolicySetErr, ReadErr, RelinkErr, SchemaErr, SetTErr,
    WfErr, WireErr,
};
use cedarc_kernel::tinput::TInput;
use cedarc_kernel::types::{Env, Name, Policy, Schema, Uid};
use cedarc_kernel::validate::environments;

/// The message of the rejection of a schema with no request environment.
///
/// In the Lean spec, it is `Cedarc.Schema.noEnvironmentError` (`SchemaCheck.lean`).
const NO_ENVIRONMENT: &str =
    "schema has no request environment: no action applies to a principal type and a resource type";

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// Formats the name `n` in Cedar syntax (`A::B::C`).
///
/// The text is that of `ToString Name` in the Lean spec (`Cedar/Spec/Value.lean`).
pub fn name(n: &Name) -> String {
    let mut s = String::new();
    for p in n.path.iter() {
        s.push_str(&text(p));
        s.push_str("::");
    }
    s.push_str(&text(&n.id));
    s
}

/// Formats the UID `u` in Cedar syntax (`Type::"id"`).
///
/// The text is that of `ToString EntityUID` in the Lean spec (`Cedar/Spec/Value.lean`).
pub fn uid(u: &Uid) -> String {
    format!("{}::\"{}\"", name(&u.ty), text(&u.eid))
}

fn repr_str(b: &[u8]) -> String {
    format!("{:?}", text(b))
}

fn repr_name(n: &Name) -> String {
    let path: Vec<String> = n.path.iter().map(|p| repr_str(p)).collect();
    format!(
        "{{ id := {}, path := [{}] }}",
        repr_str(&n.id),
        path.join(", ")
    )
}

fn repr_uid(u: &Uid) -> String {
    format!(
        "{{ ty := {}, eid := {} }}",
        repr_name(&u.ty),
        repr_str(&u.eid)
    )
}

/// Formats the error `e` of the check that a schema is well formed: the text after
/// `type error: `.
///
/// In the Lean spec, the check is `Schema.validateWellFormed`.
pub fn wf(e: &WfErr) -> String {
    match e {
        WfErr::UndefinedEntityType(n) => {
            format!("entity type {} is not defined in the schema", name(n))
        }
        WfErr::RecordNotWellFormed => "record type is not a well-formed map".to_string(),
        WfErr::BoolNotLifted => "bool type is not lifted".to_string(),
        WfErr::AncestorsNotWellFormed => "ancestors set is not well-formed".to_string(),
        WfErr::UndefinedAncestor(n) => format!("ancestor entity type {} does not exist", name(n)),
        WfErr::EnumNotWellFormed => "enum entity is not well-formed".to_string(),
        WfErr::EnumEmpty => "enum entity is empty".to_string(),
        WfErr::EntitySchemaNotWellFormed => "entity schema is not a well-formed map".to_string(),
        WfErr::PrincipalsNotWellFormed => "appliesToPrincipal set is not well-formed".to_string(),
        WfErr::ResourcesNotWellFormed => "appliesToResource set is not well-formed".to_string(),
        WfErr::NonActionAncestor(u) => format!("non-action ancestor {}", uid(u)),
        WfErr::Cyclic(u) => format!("action hierarchy is cyclic at {}", uid(u)),
        WfErr::NotTransitive(u1, u2) => {
            format!(
                "action hierarchy is not transitive from {} to {}",
                uid(u1),
                uid(u2)
            )
        }
        WfErr::ActionSchemaNotWellFormed => "action schema is not a well-formed map".to_string(),
        WfErr::ActionTypeInEntitySchema(n) => {
            format!(
                "action entity type {} should not be in the entity schema",
                name(n)
            )
        }
        WfErr::PrincipalNotApplied(a, p) => {
            format!("action {} does not apply to principal {}", uid(a), name(p))
        }
        WfErr::ResourceNotApplied(a, r) => {
            format!("action {} does not apply to resource {}", uid(a), name(r))
        }
        WfErr::ContextMismatch(a) => {
            format!("action {} context type does not match schema", uid(a))
        }
        WfErr::UndefinedAction(a) => format!("action {} does not exist in schema", uid(a)),
    }
}

/// The message of the typing error `e` of a policy, where `id` gives the id of the policy
/// of an index and `envs` are the environments the environment indices are positions in.
fn typing(e: &Err, id: &dyn Fn(usize) -> String, envs: &[Env]) -> String {
    let under = |i: usize| match envs.get(i) {
        Some(env) => format!(
            "({}, {}, {})",
            name(&env.reqty.principal),
            uid(&env.reqty.action),
            name(&env.reqty.resource)
        ),
        None => format!("(environment {i})"),
    };
    match e {
        Err::SchemaNotWellFormed(w) => format!("schema is not well formed: type error: {}", wf(w)),
        Err::UndeclaredName(p, n) => format!(
            "policy {} names an undeclared entity type or action: Cedar.Validation.TypeError.unknownEntity {}",
            id(*p),
            repr_name(n)
        ),
        Err::NoEnvironment => NO_ENVIRONMENT.to_string(),
        Err::NotBoolean(p, i) => format!("policy {} is not boolean under {}", id(*p), under(*i)),
        Err::TypeError(p, i) => format!("policy {} does not typecheck under {}", id(*p), under(*i)),
    }
}

/// Formats the typing error `e` of the policies `ps` for `schema`.
///
/// The message is that of `typePolicies ps schema` in the Lean spec on the same input.
pub fn type_policies(e: &Err, ps: &[Policy], schema: &Schema) -> String {
    let id = |p: usize| ps.get(p).map(|p| text(&p.id)).unwrap_or_default();
    typing(e, &id, &environments(schema))
}

/// Formats the error `e` of the expression compiler. `Overflow` and `NoNode` have no Lean
/// counterpart: Lean's `Nat` does not overflow, and `NoNode` is not reached.
///
/// The other messages are those of `Compiler.lean` in the Lean spec.
pub fn compile(e: &CompileErr) -> String {
    match e {
        CompileErr::InvalidDecimal => "invalid decimal literal",
        CompileErr::InvalidDatetime => "invalid datetime literal",
        CompileErr::InvalidDuration => "invalid duration literal",
        CompileErr::InvalidIp => "invalid ip literal",
        CompileErr::CtorNeedsLiteral => "extension constructor requires a literal string argument",
        CompileErr::Overflow => "a count above usize::MAX",
        CompileErr::NoNode => "no node of leftPath at an index of cands",
    }
    .to_string()
}

/// Formats the error `e` of the encoder of the compiled policy set.
///
/// The messages are those of `Wire.lean` in the Lean spec.
pub fn wire(e: &WireErr) -> String {
    match e {
        WireErr::NotU32(n) => format!("value {n} does not fit in u32"),
        WireErr::JmpactContext => "jmpact on the context".to_string(),
        WireErr::SectionTooLarge(n) => format!("a section of {n} bytes does not fit in u32"),
        WireErr::HashSize(h, s) => {
            format!("a hash of {h} bytes and a schema id of {s}, expected 32")
        }
        WireErr::CriticalSection => "a section of the metadata has the critical bit".to_string(),
        WireErr::TplRange(id, t) => format!("link {}: template index {t} out of range", text(id)),
        WireErr::DigestSize(n) => format!("a links digest of {n} bytes, expected 32"),
        WireErr::NoForbids => "a decision set with templates and no forbids program".to_string(),
        WireErr::SetTooLarge(n) => format!(
            "a compiled policy set of {n} bytes, above the limit of {} bytes",
            cedarc_kernel::wire::POLICY_SET_MAX
        ),
    }
}

/// Formats the error `e` of the decompilation of a compiled schema.
///
/// The message is that of `decompileError` (`SchemaDecompile.lean`) in the Lean spec.
pub fn decompile(e: &DecompileErr) -> String {
    match e {
        DecompileErr::Malformed => {
            "compiled schema: an index or a node is not that of a schema".to_string()
        }
    }
}

/// Formats the error `e` of the schema compiler.
///
/// The messages are those of `tablesOf` and `compileSchemaEncoded` (`SchemaCheck.lean`)
/// in the Lean spec.
pub fn schema(e: &SchemaErr) -> String {
    match e {
        SchemaErr::NotWellFormed(w) => format!("schema is not well formed: type error: {}", wf(w)),
        SchemaErr::NoEnvironment => NO_ENVIRONMENT.to_string(),
        SchemaErr::TooDeep => "schema: type nested too deeply".to_string(),
        SchemaErr::UnsortedKeys => "schema: record type with unsorted keys".to_string(),
        SchemaErr::ActionAncestors => {
            "schema: the ancestors of an action are not a well-formed set".to_string()
        }
        SchemaErr::NotU32(n) => format!("value {n} does not fit in u32"),
        SchemaErr::IdSize(n) => format!("a schema id of {n} bytes, expected 32"),
        SchemaErr::TooLarge(n) => format!(
            "a compiled schema of {n} bytes, above the limit of {} bytes",
            cedarc_kernel::schema_check::SCHEMA_MAX
        ),
    }
}

/// Formats the error `e` of the compilation of the policies `ps` for `schema`.
///
/// The messages are those of `compilePolicySet` and `compilePolicySetEncoded` in the Lean spec.
pub fn set(e: &PolicySetErr, ps: &[Policy], schema: &Schema) -> String {
    match e {
        PolicySetErr::Typing(e) => type_policies(e, ps, schema),
        PolicySetErr::Compile(e) => compile(e),
        PolicySetErr::Wire(e) => wire(e),
    }
}

/// Formats the error `e` of the linking of a template.
///
/// The messages are those of `linkWith` (`TInput.lean`, `Template.link?`) in the Lean spec.
pub fn link(e: &LinkErr) -> String {
    match e {
        LinkErr::TemplateNotFound(id) => format!("templateId {} not found", text(id)),
        LinkErr::MissingSlot(s) => format!("missing binding for slot {}", text(s)),
    }
}

/// Formats the error `e` of the compilation of the input `inp` for `schema`. A typing error in
/// the block of a template names the id of the template and a request environment in which the
/// template is typed.
///
/// The messages are those of `compileSetT` and `compilePolicySetEncodedH`
/// (`Authorizer.lean`) in the Lean spec, where the environment is one of `envsLive`.
pub fn set_t(e: &SetTErr, inp: &TInput, schema: &Schema) -> String {
    let tid = |i: usize| inp.templates.get(i).map(|t| text(&t.0)).unwrap_or_default();
    let lid = |i: usize| inp.links.get(i).map(|l| text(&l.id)).unwrap_or_default();
    match e {
        SetTErr::Typing(e) => type_policies(e, &inp.statics, schema),
        SetTErr::Compile(e) => compile(e),
        SetTErr::NoSlot(i) => format!("template {} has no slot", tid(*i)),
        SetTErr::TooManyCandidates(i, n) => format!(
            "template {} has two slots and the schema has {n} slot candidates, above the limit of 65535",
            tid(*i)
        ),
        SetTErr::NoValidLink(i) => format!("template {} has no valid link", tid(*i)),
        SetTErr::Link(e) => link(e),
        SetTErr::LinkNotValid(i) => format!("link {} is not valid", lid(*i)),
        SetTErr::TemplateNotFound(id) => format!("templateId {} not found", text(id)),
        SetTErr::MissingSlot(i, s) => {
            format!("link {}: missing binding for slot {}", lid(*i), text(s))
        }
        SetTErr::TemplateTyping(e) => {
            let p = match e {
                Err::NotBoolean(p, _) | Err::TypeError(p, _) | Err::UndeclaredName(p, _) => *p,
                Err::SchemaNotWellFormed(_) | Err::NoEnvironment => 0,
            };
            let envs = match inp.templates.get(p) {
                Some(t) => envs_live(&t.1, schema),
                None => Vec::new(),
            };
            typing(e, &tid, &envs)
        }
        SetTErr::Wire(e) => wire(e),
        SetTErr::InputTooLarge => {
            "the size of the policies, templates and schema is above the limit of 1073741824".into()
        }
        SetTErr::TooManyEnvironments => {
            "the number of request environments of the schema is above the limit of 1048576".into()
        }
        SetTErr::SectionOrder => "the section ids of the metadata are not increasing from 1".into(),
        SetTErr::SectionLinkTypes => {
            "a section of the metadata has the id 2 of the link types section".into()
        }
    }
}

/// Formats the error `e` of the readers of compiled policy sets and compiled schemas.
///
/// The messages are those of `Read.lean`, `SchemaDecode.lean` and
/// `Relink.lean` in the Lean spec.
pub fn read(e: &ReadErr) -> String {
    match e {
        ReadErr::Truncated(p) => format!("truncated at byte {p}"),
        ReadErr::TruncatedU32(p) => format!("truncated at byte {p}: a u32 expected"),
        ReadErr::TruncatedBytes(p, n) => format!("truncated at byte {p}: {n} bytes expected"),
        ReadErr::NotUtf8(p) => format!("string at byte {p} is not UTF-8"),
        ReadErr::Trailing(n, p) => format!("{n} trailing bytes at byte {p}"),
        ReadErr::NotName(s, p) => {
            format!("entity type {} at byte {p} is not an encoded name", text(s))
        }
        ReadErr::EidsCode(t) => format!("eids code {t}"),
        ReadErr::RequiredBit(t) => format!("required bit {t}"),
        ReadErr::NodeCode(c) => format!("node code {c}"),
        ReadErr::TagsCode(t) => format!("tags code {t}"),
        ReadErr::BadMagic => "not a compiled schema: bad magic".to_string(),
        ReadErr::Version(v) => format!(
            "compiled schema version {v}, expected {}",
            cedarc_kernel::schema_check::VERSION
        ),
        ReadErr::ActionOrder => "the action order is not that of the actions".to_string(),
        ReadErr::EffectCode(e) => format!("effect code {e}"),
        ReadErr::SlotTestCode(t) => format!("slot test code {t}"),
        ReadErr::KindCode(k) => format!("program kind {k}"),
        ReadErr::SectionOrder(id, p) => {
            format!("section {id} at byte {p}: ids start at 1 and increase")
        }
        ReadErr::CriticalSection(id, p) => format!("unknown critical section {id} at byte {p}"),
        ReadErr::NoSlot(id) => format!("template {} with no slot", text(id)),
        ReadErr::TemplateIndex(id, i, n) => {
            format!("link {}: template index {i} of {n}", text(id))
        }
        ReadErr::NoTemplate => "links section with no template".to_string(),
        ReadErr::TooManyLinks(nl, np) => format!("{nl} links and {np} policies in the header"),
        ReadErr::NotCepa => "not a CEPA compiled policy set (bad magic)".to_string(),
        ReadErr::CepaVersion(v) => format!(
            "format version {v}, expected {}",
            cedarc_kernel::wire::VERSION
        ),
        ReadErr::NoLinksSection => {
            "no templates: the compiled policy set has no links section".to_string()
        }
        ReadErr::HeaderLinks => {
            "the last entries of the header are not the links' ids and template effects".to_string()
        }
        ReadErr::SigOrder(p) => {
            format!("link types: the signature at byte {p} is not above the one before")
        }
        ReadErr::LinkTypesCount(nt, n) => format!("link types: {nt} entries for {n} templates"),
    }
}

/// Formats the error `e` of a relink.
///
/// The messages are those of `compileRelink` (`Relink.lean`) in the Lean spec.
pub fn relink(e: &RelinkErr) -> String {
    match e {
        RelinkErr::Read(e) => read(e),
        RelinkErr::Wire(e) => wire(e),
        RelinkErr::NoLinkTypes => {
            "no linkTypes section: the compiled policy set cannot be relinked".to_string()
        }
        RelinkErr::OtherSchema => "the compiled schema is for another schema".to_string(),
        RelinkErr::NotInPolicySet(r) => {
            format!("link {} is not in the compiled policy set", text(r))
        }
        RelinkErr::AddedTwice(a) => format!("link {} is added twice", text(a)),
        RelinkErr::IsStatic(a) => format!("link {} is a static policy", text(a)),
        RelinkErr::IsTemplate(a) => format!("link {} is a template", text(a)),
        RelinkErr::IsLink(a) => format!("link {} is a link", text(a)),
        RelinkErr::TemplateNotFound(t) => format!("templateId {} not found", text(t)),
        RelinkErr::NoLinkTypesFor(t) => format!("templateId {}: no link types", text(t)),
        RelinkErr::MissingSlot(a, s) => {
            format!("link {}: missing binding for slot {}", text(a), text(s))
        }
        RelinkErr::InvalidUid(a, u) => {
            format!("link {}: {} is not a valid uid", text(a), repr_uid(u))
        }
        RelinkErr::LinkNotValid(a) => format!("link {} is not valid", text(a)),
    }
}

/// The errors of the `cedarc` library. The message of each variant is the text printed by the
/// command line after `cedarc: `.
#[derive(Debug)]
#[non_exhaustive]
pub enum CompileError {
    /// The policies, the links or the `ValidationRequest` could not be read or converted.
    Input(String),
    /// The schema could not be read, converted or compiled, or a compiled schema is not valid.
    Schema(String),
    /// The compiler rejected the policy set.
    Compile(String),
    /// The compiled policy set exceeds the limits of the loader, or is not a program of the
    /// requested kind ([`crate::check_limits`]).
    Limits(String),
    /// A relink failed.
    Relink(crate::RelinkError),
}

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CompileError::Input(m)
            | CompileError::Schema(m)
            | CompileError::Compile(m)
            | CompileError::Limits(m) => f.write_str(m),
            CompileError::Relink(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for CompileError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            CompileError::Relink(e) => Some(e),
            _ => None,
        }
    }
}

impl From<CompileError> for String {
    fn from(e: CompileError) -> String {
        e.to_string()
    }
}
