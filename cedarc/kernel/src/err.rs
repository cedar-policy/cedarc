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

//! The kernel's error codes. The glue (`../../src/error.rs`) formats the messages the
//! Lean compiler writes; an index is the position of a policy in the input list, or of
//! an environment in `Schema.environments`.

use crate::types::*;
use alloc::vec::Vec;

/// Why the typing pass rejected the input (`typePolicies`, `Policy.lean`).
pub enum Err {
    /// `Schema.validateWellFormed` failed.
    SchemaNotWellFormed(WfErr),
    /// `checkEntities` failed on policy `p` with the undeclared entity type.
    UndeclaredName(usize, Name),
    /// The schema has no request environment (`noEnvironmentError`).
    NoEnvironment,
    /// Policy `p` is typed, but not as a boolean, in environment `e` (`checkRoot`).
    NotBoolean(usize, usize),
    /// Policy `p` does not typecheck in environment `e` (`checkRoot`).
    TypeError(usize, usize),
}

/// Why `Schema.validateWellFormed` failed: one variant per `.typeError` message of
/// `Cedar/Validation/EnvironmentValidator.lean`, with the names the message prints.
pub enum WfErr {
    /// `entity type {ety} is not defined in the schema`.
    UndefinedEntityType(Name),
    /// `record type is not a well-formed map`.
    RecordNotWellFormed,
    /// `bool type is not lifted`.
    BoolNotLifted,
    /// `ancestors set is not well-formed`.
    AncestorsNotWellFormed,
    /// `ancestor entity type {ety} does not exist`.
    UndefinedAncestor(Name),
    /// `enum entity is not well-formed`.
    EnumNotWellFormed,
    /// `enum entity is empty`.
    EnumEmpty,
    /// `entity schema is not a well-formed map`.
    EntitySchemaNotWellFormed,
    /// `appliesToPrincipal set is not well-formed`.
    PrincipalsNotWellFormed,
    /// `appliesToResource set is not well-formed`.
    ResourcesNotWellFormed,
    /// `non-action ancestor {uid}`.
    NonActionAncestor(Uid),
    /// `action hierarchy is cyclic at {uid}`.
    Cyclic(Uid),
    /// `action hierarchy is not transitive from {uid₁} to {uid₂}`.
    NotTransitive(Uid, Uid),
    /// `action schema is not a well-formed map`.
    ActionSchemaNotWellFormed,
    /// `action entity type {ety} should not be in the entity schema`.
    ActionTypeInEntitySchema(Name),
    /// `action {action} does not apply to principal {principal}`.
    PrincipalNotApplied(Uid, Name),
    /// `action {action} does not apply to resource {resource}`.
    ResourceNotApplied(Uid, Name),
    /// `action {action} context type does not match schema`.
    ContextMismatch(Uid),
    /// `action {action} does not exist in schema`.
    UndefinedAction(Uid),
}

/// Why the expression compiler failed (`CompileM`, `Compiler.lean`): one variant per
/// message of `Compiler.lean`, and `Overflow` for a `Nat` that does not fit in a `usize`.
pub enum CompileErr {
    /// `invalid decimal literal`.
    InvalidDecimal,
    /// `invalid datetime literal`.
    InvalidDatetime,
    /// `invalid duration literal`.
    InvalidDuration,
    /// `invalid ip literal`.
    InvalidIp,
    /// `extension constructor requires a literal string argument`.
    CtorNeedsLiteral,
    /// A count, depth or index above `usize::MAX`.
    Overflow,
    /// An index of `cands m` with no node of `leftPath m` (not reached, as
    /// `cands` returns indices below the length of `leftPath m`).
    NoNode,
}

/// Why `compileSchema` (`SchemaCheck.lean`), `compileSchemaEncoded` or `tablesOf`
/// failed: one variant per message of `SchemaCheck.lean`.
pub enum SchemaErr {
    /// `schema is not well formed: {·}`.
    NotWellFormed(WfErr),
    /// The schema has no request environment (`noEnvironmentError`).
    NoEnvironment,
    /// `schema: type nested too deeply`.
    TooDeep,
    /// `schema: record type with unsorted keys`.
    UnsortedKeys,
    /// `schema: the ancestors of an action are not a well-formed set`.
    ActionAncestors,
    /// `value {n} does not fit in u32`.
    NotU32(usize),
    /// `a schema id of {n} bytes, expected {idSize}`.
    IdSize(usize),
    /// `a compiled schema of {n} bytes, above the limit of 4294967295 bytes`
    /// (`checkSchemaSize`): the size of the compiled schema.
    TooLarge(usize),
}

/// Why `decompileSchema` (`SchemaDecompile.lean`) failed: the one message
/// `decompileError`, for an index out of range, a child that is not below its parent, or a
/// node of another kind than its use requires.
pub enum DecompileErr {
    Malformed,
}

/// Why the encoder of the compiled policy set failed (`Except String` of `CedarxSpec/Exec/Wire.lean`): one
/// variant per message of `Wire.lean`.
pub enum WireErr {
    /// `value {n} does not fit in u32`.
    NotU32(usize),
    /// `jmpact on the context`.
    JmpactContext,
    /// `a section of {n} bytes does not fit in u32`.
    SectionTooLarge(usize),
    /// `a hash of {h} bytes and a schema id of {s}, expected 32`.
    HashSize(usize, usize),
    /// `a section of the metadata has the critical bit`.
    CriticalSection,
    /// `link {id}: template index {t} out of range`: the link id and the index.
    TplRange(Vec<u8>, usize),
    /// `a links digest of {n} bytes, expected 32`.
    DigestSize(usize),
    /// `a decision set with templates and no forbids program`.
    NoForbids,
    /// `a compiled policy set of {n} bytes, above the limit of 1073741824 bytes`
    /// (`checkPolicySetSize`): the size of the compiled policy set.
    SetTooLarge(usize),
}

/// Why compiling a policy set failed (`Except String` of `compilePolicySet` and
/// `compilePolicySetEncoded`, `CedarcSpec/Exec/Authorizer.lean`): the typing pass, the code
/// construction and assembler, or the encoder.
pub enum PolicySetErr {
    Typing(Err),
    Compile(CompileErr),
    Wire(WireErr),
}

/// Why compiling a policy set with templates failed (`compileSetT` and `compilePolicySetEncodedT`,
/// `CedarcSpec/Exec/Authorizer.lean`). A template index is its position in
/// `inp.templates`, a link index its position in `inp.links`.
pub enum SetTErr {
    /// `typePolicies` on the static policies.
    Typing(Err),
    /// The code construction or the assembler, of the static policies, a template block or
    /// the forbids program.
    Compile(CompileErr),
    /// `template {id} has no slot`.
    NoSlot(usize),
    /// `template {id} has two slots and the schema has {n} slot candidates, above the limit of
    /// 65535`: the template index and the number of slot candidates.
    TooManyCandidates(usize, usize),
    /// `template {id} has no valid link`.
    NoValidLink(usize),
    /// `TInput.linked` failed.
    Link(LinkErr),
    /// `link {id} is not valid`.
    LinkNotValid(usize),
    /// `templateId {id} not found` (the link check and `linkRow`).
    TemplateNotFound(Vec<u8>),
    /// `link {id}: missing binding for slot {s}` (`linkRow`): the link index and the slot.
    MissingSlot(usize, Vec<u8>),
    /// `mergedIn` of the block of a template: the policy index of the `Err` is the template
    /// index, the environment index is a position in `envsLive`.
    TemplateTyping(Err),
    /// The encoder (`compilePolicySetEncodedT` only).
    Wire(WireErr),
    /// `the size of the policies, templates and schema is above the limit of 1073741824`
    /// (`compilePolicySetEncodedH`).
    InputTooLarge,
    /// `the number of request environments of the schema is above the limit of 1048576`
    /// (`compilePolicySetEncodedH`).
    TooManyEnvironments,
    /// `the section ids of the metadata are not increasing from 1` (`compilePolicySetEncodedH`).
    SectionOrder,
    /// `a section of the metadata has the id 2 of the link types section`
    /// (`compilePolicySetEncodedH`).
    SectionLinkTypes,
}

/// Why linking a template failed (`linkWith`, `TInput.lean`).
pub enum LinkErr {
    /// `templateId {id} not found` (`TInput.lean`).
    TemplateNotFound(Vec<u8>),
    /// `missing binding for slot {id}` (`Cedar/Spec/Template.lean`).
    MissingSlot(Vec<u8>),
}

/// Why reading a compiled schema or a compiled policy set (`Read.lean`, `SchemaDecode.lean`,
/// `Relink.lean`) failed: one variant per message, with the values the message prints.
pub enum ReadErr {
    /// `truncated at byte {p}` (`Read.lean`).
    Truncated(usize),
    /// `truncated at byte {p}: a u32 expected`.
    TruncatedU32(usize),
    /// `truncated at byte {p}: {n} bytes expected`.
    TruncatedBytes(usize, usize),
    /// `string at byte {p} is not UTF-8`.
    NotUtf8(usize),
    /// `{b.size - p} trailing bytes at byte {p}`.
    Trailing(usize, usize),
    /// `entity type {s} at byte {p} is not an encoded name` (`SchemaDecode.lean`).
    NotName(Vec<u8>, usize),
    /// `eids code {t}`.
    EidsCode(u8),
    /// `required bit {t}`.
    RequiredBit(u8),
    /// `node code {c}`.
    NodeCode(u8),
    /// `tags code {t}`.
    TagsCode(u8),
    /// `not a compiled schema: bad magic`.
    BadMagic,
    /// `compiled schema version {v}, expected {version}`.
    Version(usize),
    /// `the action order is not that of the actions`.
    ActionOrder,
    /// `effect code {e}` (`Relink.lean`).
    EffectCode(u8),
    /// `slot test code {t}`.
    SlotTestCode(u8),
    /// `program kind {k}`.
    KindCode(u8),
    /// `section {id} at byte {p}: ids start at 1 and increase`.
    SectionOrder(usize, usize),
    /// `unknown critical section {id} at byte {p}`.
    CriticalSection(usize, usize),
    /// `template {id} with no slot`.
    NoSlot(Vec<u8>),
    /// `link {id}: template index {i} of {ts.length}`.
    TemplateIndex(Vec<u8>, usize, usize),
    /// `links section with no template`.
    NoTemplate,
    /// `{nl} links and {np} policies in the header`.
    TooManyLinks(usize, usize),
    /// `not a CEPA compiled policy set (bad magic)`.
    NotCepa,
    /// `format version {v}, expected {Wire.version}`.
    CepaVersion(usize),
    /// `no templates: the compiled policy set has no links section`.
    NoLinksSection,
    /// `the last entries of the header are not the links' ids and template effects`.
    HeaderLinks,
    /// `link types: the signature at byte {p} is not above the one before`.
    SigOrder(usize),
    /// `link types: {nt} entries for {ts.length} templates`.
    LinkTypesCount(usize, usize),
}

/// Why `compileRelink` (`Relink.lean`) failed: reading the compiled policy set, the link types or
/// the compiled schema, writing it again, or one variant per message of `Relink.lean`,
/// with the values the message prints. An id is a link id unless the variant says otherwise.
pub enum RelinkErr {
    /// `splitPolicySet`, `decodeLinkTypes` or `Schema.decodeSchema`.
    Read(ReadErr),
    /// The writers, `Wire.linksDigestInputRows`, and `link {id}: template index {t} out of
    /// range`, which is the message of `WireErr::TplRange`.
    Wire(WireErr),
    /// `no linkTypes section: the compiled policy set cannot be relinked`.
    NoLinkTypes,
    /// `the compiled schema is for another schema`.
    OtherSchema,
    /// `link {r} is not in the compiled policy set`: the removed id.
    NotInPolicySet(Vec<u8>),
    /// `link {a} is added twice`.
    AddedTwice(Vec<u8>),
    /// `link {a} is a static policy`.
    IsStatic(Vec<u8>),
    /// `link {a} is a template`.
    IsTemplate(Vec<u8>),
    /// `link {a} is a link`.
    IsLink(Vec<u8>),
    /// `templateId {id} not found`: the template id.
    TemplateNotFound(Vec<u8>),
    /// `templateId {id}: no link types`: the template id.
    NoLinkTypesFor(Vec<u8>),
    /// `link {id}: missing binding for slot {s}`.
    MissingSlot(Vec<u8>, Vec<u8>),
    /// `link {id}: {reprStr u} is not a valid uid`.
    InvalidUid(Vec<u8>, Uid),
    /// `link {id} is not valid`.
    LinkNotValid(Vec<u8>),
}
