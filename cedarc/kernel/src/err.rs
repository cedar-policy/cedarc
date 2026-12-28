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

/// Why the typing pass rejected the input (`typePolicies`, `Policy.lean:111`).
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
/// `Cedar/Validation/EnvironmentValidator.lean:45-216`, with the names the message prints.
pub enum WfErr {
    /// `entity type {ety} is not defined in the schema` (45).
    UndefinedEntityType(Name),
    /// `record type is not a well-formed map` (67).
    RecordNotWellFormed,
    /// `bool type is not lifted` (88).
    BoolNotLifted,
    /// `ancestors set is not well-formed` (113, 148).
    AncestorsNotWellFormed,
    /// `ancestor entity type {ety} does not exist` (113).
    UndefinedAncestor(Name),
    /// `enum entity is not well-formed` (132).
    EnumNotWellFormed,
    /// `enum entity is empty` (132).
    EnumEmpty,
    /// `entity schema is not a well-formed map` (141).
    EntitySchemaNotWellFormed,
    /// `appliesToPrincipal set is not well-formed` (148).
    PrincipalsNotWellFormed,
    /// `appliesToResource set is not well-formed` (148).
    ResourcesNotWellFormed,
    /// `non-action ancestor {uid}` (148).
    NonActionAncestor(Uid),
    /// `action hierarchy is cyclic at {uid}` (167).
    Cyclic(Uid),
    /// `action hierarchy is not transitive from {uid₁} to {uid₂}` (173).
    NotTransitive(Uid, Uid),
    /// `action schema is not a well-formed map` (182).
    ActionSchemaNotWellFormed,
    /// `action entity type {ety} should not be in the entity schema` (182).
    ActionTypeInEntitySchema(Name),
    /// `action {action} does not apply to principal {principal}` (195).
    PrincipalNotApplied(Uid, Name),
    /// `action {action} does not apply to resource {resource}` (195).
    ResourceNotApplied(Uid, Name),
    /// `action {action} context type does not match schema` (195).
    ContextMismatch(Uid),
    /// `action {action} does not exist in schema` (195).
    UndefinedAction(Uid),
}

/// Why the expression compiler failed (`CompileM`, `Compiler.lean:56`): one variant per
/// message of `Compiler.lean`, and `Overflow` for a `Nat` that does not fit in a `usize`.
pub enum CompileErr {
    /// `invalid decimal literal` (109).
    InvalidDecimal,
    /// `invalid datetime literal` (114).
    InvalidDatetime,
    /// `invalid duration literal` (119).
    InvalidDuration,
    /// `invalid ip literal` (126).
    InvalidIp,
    /// `extension constructor requires a literal string argument` (486).
    CtorNeedsLiteral,
    /// A count, depth or index above `usize::MAX`.
    Overflow,
    /// An index of `cands m` with no node of `leftPath m` (not reached, as
    /// `cands` returns indices below the length of `leftPath m`).
    NoNode,
}

/// Why `compileSchema` (`SchemaCheck.lean:232`), `compileSchemaEncoded` (333) or `tablesOf`
/// (341) failed: one variant per message of `SchemaCheck.lean:146-360`.
pub enum SchemaErr {
    /// `schema is not well formed: {·}` (217).
    NotWellFormed(WfErr),
    /// The schema has no request environment (`noEnvironmentError`).
    NoEnvironment,
    /// `schema: type nested too deeply` (133).
    TooDeep,
    /// `schema: record type with unsorted keys` (151).
    UnsortedKeys,
    /// `schema: the ancestors of an action are not a well-formed set` (191).
    ActionAncestors,
    /// `value {n} does not fit in u32` (229).
    NotU32(usize),
    /// `a schema id of {n} bytes, expected {idSize}` (330).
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
/// variant per message of `Wire.lean:137-393`.
pub enum WireErr {
    /// `value {n} does not fit in u32` (123, 170).
    NotU32(usize),
    /// `jmpact on the context` (231).
    JmpactContext,
    /// `a section of {n} bytes does not fit in u32` (263).
    SectionTooLarge(usize),
    /// `a hash of {h} bytes and a schema id of {s}, expected 32` (277).
    HashSize(usize, usize),
    /// `a section of the metadata has the critical bit` (369).
    CriticalSection,
    /// `link {id}: template index {t} out of range` (297): the link id and the index.
    TplRange(Vec<u8>, usize),
    /// `a links digest of {n} bytes, expected 32` (336).
    DigestSize(usize),
    /// `a decision set with templates and no forbids program` (355).
    NoForbids,
    /// `a compiled policy set of {n} bytes, above the limit of 1073741824 bytes`
    /// (`checkPolicySetSize`): the size of the compiled policy set.
    SetTooLarge(usize),
}

/// Why compiling a policy set failed (`Except String` of `compilePolicySet` and
/// `compilePolicySetEncoded`, `CedarcSpec/Exec/Authorizer.lean:133-141`): the typing pass, the code
/// construction and assembler, or the encoder.
pub enum PolicySetErr {
    Typing(Err),
    Compile(CompileErr),
    Wire(WireErr),
}

/// Why compiling a policy set with templates failed (`compileSetT` and `compilePolicySetEncodedT`,
/// `CedarcSpec/Exec/Authorizer.lean:237-269`). A template index is its position in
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
}

/// Why linking a template failed (`linkWith`, `TInput.lean:59`).
pub enum LinkErr {
    /// `templateId {id} not found` (`TInput.lean:63`).
    TemplateNotFound(Vec<u8>),
    /// `missing binding for slot {id}` (`Cedar/Spec/Template.lean:85`).
    MissingSlot(Vec<u8>),
}

/// Why reading a compiled schema or a compiled policy set (`Read.lean`, `SchemaDecode.lean`,
/// `Relink.lean`) failed: one variant per message, with the values the message prints.
pub enum ReadErr {
    /// `truncated at byte {p}` (`Read.lean:37`).
    Truncated(usize),
    /// `truncated at byte {p}: a u32 expected` (25).
    TruncatedU32(usize),
    /// `truncated at byte {p}: {n} bytes expected` (29).
    TruncatedBytes(usize, usize),
    /// `string at byte {p} is not UTF-8` (37).
    NotUtf8(usize),
    /// `{b.size - p} trailing bytes at byte {p}` (55).
    Trailing(usize, usize),
    /// `entity type {s} at byte {p} is not an encoded name` (`SchemaDecode.lean:49`).
    NotName(Vec<u8>, usize),
    /// `eids code {t}` (39).
    EidsCode(u8),
    /// `required bit {t}` (46).
    RequiredBit(u8),
    /// `node code {c}` (64).
    NodeCode(u8),
    /// `tags code {t}` (74).
    TagsCode(u8),
    /// `not a compiled schema: bad magic` (92).
    BadMagic,
    /// `compiled schema version {v}, expected {version}` (94).
    Version(usize),
    /// `the action order is not that of the actions` (100).
    ActionOrder,
    /// `effect code {e}` (`Relink.lean:101`).
    EffectCode(u8),
    /// `slot test code {t}` (92).
    SlotTestCode(u8),
    /// `program kind {k}` (98).
    KindCode(u8),
    /// `section {id} at byte {p}: ids start at 1 and increase` (119).
    SectionOrder(usize, usize),
    /// `unknown critical section {id} at byte {p}` (124).
    CriticalSection(usize, usize),
    /// `template {id} with no slot` (134).
    NoSlot(Vec<u8>),
    /// `link {id}: template index {i} of {ts.length}` (142).
    TemplateIndex(Vec<u8>, usize, usize),
    /// `links section with no template` (150).
    NoTemplate,
    /// `{nl} links and {np} policies in the header` (153).
    TooManyLinks(usize, usize),
    /// `not a CEPA compiled policy set (bad magic)` (166).
    NotCepa,
    /// `format version {v}, expected {Wire.version}` (168).
    CepaVersion(usize),
    /// `no templates: the compiled policy set has no links section` (174).
    NoLinksSection,
    /// `the last entries of the header are not the links' ids and template effects` (183).
    HeaderLinks,
    /// `link types: the signature at byte {p} is not above the one before` (202).
    SigOrder(usize),
    /// `link types: {nt} entries for {ts.length} templates` (218).
    LinkTypesCount(usize, usize),
}

/// Why `compileRelink` (`Relink.lean:316`) failed: reading the compiled policy set, the link types or
/// the compiled schema, writing it again, or one variant per message of `Relink.lean:243-330`,
/// with the values the message prints. An id is a link id unless the variant says otherwise.
pub enum RelinkErr {
    /// `splitPolicySet`, `decodeLinkTypes` or `Schema.decodeSchema`.
    Read(ReadErr),
    /// The writers, `Wire.linksDigestInputRows`, and `link {id}: template index {t} out of
    /// range` (314), which is the message of `WireErr::TplRange`.
    Wire(WireErr),
    /// `no linkTypes section: the compiled policy set cannot be relinked` (304).
    NoLinkTypes,
    /// `the compiled schema is for another schema` (308).
    OtherSchema,
    /// `link {r} is not in the compiled policy set` (243): the removed id.
    NotInPolicySet(Vec<u8>),
    /// `link {a} is added twice` (230).
    AddedTwice(Vec<u8>),
    /// `link {a} is a static policy` (231).
    IsStatic(Vec<u8>),
    /// `link {a} is a template` (232).
    IsTemplate(Vec<u8>),
    /// `link {a} is a link` (233).
    IsLink(Vec<u8>),
    /// `templateId {id} not found` (255): the template id.
    TemplateNotFound(Vec<u8>),
    /// `templateId {id}: no link types` (257): the template id.
    NoLinkTypesFor(Vec<u8>),
    /// `link {id}: missing binding for slot {s}` (260).
    MissingSlot(Vec<u8>, Vec<u8>),
    /// `link {id}: {reprStr u} is not a valid uid` (262).
    InvalidUid(Vec<u8>, Uid),
    /// `link {id} is not valid` (264).
    LinkNotValid(Vec<u8>),
}
