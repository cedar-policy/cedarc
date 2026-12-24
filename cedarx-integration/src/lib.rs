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

//! Support for the tests, examples and benchmarks that use both `cedarc` (the compiler) and
//! `cedarx` (the runtime): the fixtures ([`fixture`]) and the compile and relink functions
//! below, which call the `cedarc` library in process. Neither `cedarc` nor `cedarx` depends on
//! this crate.
//!
//! The compiled policy sets and schemas are those of `cedarc::compile`,
//! `cedarc::compile_schema_from` and `cedarc::relink`, which write what the `cedarc` command line
//! writes for the same inputs, except that the input hash of the metadata is `cedarc::input_hash`
//! of the policy set's protobuf encoding (the command line hashes the whole `ValidationRequest`,
//! schema included). The tests that run the `cedarc` binary (`cli_diff`, `formats`) find it with
//! [`fixture::cedarc`].

use std::fmt;
use std::sync::Arc;

use cedarx::cedar::ConvertError;
use cedarx::kind::Kind;
use cedarx::{CompiledSchema, LoadError, PolicySet, UncheckedPolicySet};

pub mod cli;
pub mod fixture;

/// Why a compile or a relink failed.
#[derive(Debug)]
#[non_exhaustive]
pub enum Error {
    /// A cedar-policy value cannot be converted.
    Convert(ConvertError),
    /// `cedarc` failed; its message.
    Cedarc(String),
    /// The bytes `cedarc` wrote were rejected by the loader.
    Load(LoadError),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Convert(e) => write!(f, "{e}"),
            Error::Cedarc(m) => f.write_str(m),
            Error::Load(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for Error {}

fn cedarc_kind<K: Kind>() -> cedarc::Kind {
    if K::CODE == cedarx_kernel::KIND_FULL {
        cedarc::Kind::Full
    } else {
        cedarc::Kind::Decision
    }
}

/// The compiled policy set of `policies` for `schema`, for the program of kind `K`
/// (`cedarc::compile`). The input hash is `cedarc::input_hash` of the protobuf encoding of
/// `policies`.
pub fn compile_bytes<K: Kind>(
    schema: &cedar_policy::Schema,
    policies: &cedar_policy::PolicySet,
) -> Result<Vec<u8>, Error> {
    use cedar_policy::proto::traits::Protobuf;
    let pb = policies
        .encode()
        .map_err(|e| Error::Convert(ConvertError::Convert(format!("policies: {e}"))))?;
    let hash: [u8; 32] = cedarc::input_hash(&pb, None)
        .try_into()
        .expect("SHA-256 digests have 32 bytes");
    cedarc::compile(policies, schema, cedarc_kind::<K>(), hash)
        .map_err(|e| Error::Cedarc(e.to_string()))
}

/// The compiled schema's bytes (`cedarc::compile_schema_from`).
pub fn compile_schema_bytes(schema: &cedar_policy::Schema) -> Result<Vec<u8>, Error> {
    cedarc::compile_schema_from(schema).map_err(|e| Error::Cedarc(e.to_string()))
}

/// [`compile_schema_bytes`], then [`CompiledSchema::from_bytes`].
pub fn compile_schema(schema: &cedar_policy::Schema) -> Result<CompiledSchema, Error> {
    let b = compile_schema_bytes(schema)?;
    CompiledSchema::from_bytes(&b).map_err(Error::Load)
}

/// [`compile_bytes`], then [`PolicySet::from_bytes`] for `compiled_schema`, which must be the
/// compiled schema of `schema` ([`compile_schema`]). The load fails (`Error::Load`) if it is not.
pub fn compile<K: Kind>(
    schema: &cedar_policy::Schema,
    policies: &cedar_policy::PolicySet,
    compiled_schema: &Arc<CompiledSchema>,
) -> Result<PolicySet<K>, Error> {
    let b = compile_bytes::<K>(schema, policies)?;
    PolicySet::from_bytes(compiled_schema, &b).map_err(Error::Load)
}

/// [`compile_bytes`], then `UncheckedPolicySet::from_bytes`, without the compiled schema.
pub fn compile_unchecked<K: Kind>(
    schema: &cedar_policy::Schema,
    policies: &cedar_policy::PolicySet,
) -> Result<UncheckedPolicySet<K>, Error> {
    let b = compile_bytes::<K>(schema, policies)?;
    UncheckedPolicySet::from_bytes(&b).map_err(Error::Load)
}

/// Relink a compiled policy set with templates that `cedarc` wrote: remove the links of the ids in
/// `remove`, then add the links of `links`, after the others; return the bytes of the new compiled
/// policy set (`cedarc::relink`, then the limits check that the command line makes).
/// `compiled_schema` is the compiled schema of the schema the compiled policy set was compiled for
/// ([`compile_schema_bytes`]). `links` holds the links to add and the templates they name
/// (cedar-policy encodes a link with its template; the templates are ignored, a link names a
/// template of the compiled policy set by id), and no static policy.
///
/// The result is the compiled policy set a fresh compile of the set with the new links gives,
/// except the input hash, which is kept from `artifact` (`Cedarc.Thm.compileRelink_eq`). It is an
/// error if a removed id is not a link of the compiled policy set, if an added id is used twice or
/// is that of a static policy, a template or a remaining link, if an added link is not valid for
/// the schema, and if `compiled_schema` is for another schema. Load the result for the same
/// compiled schema with `PolicySet::reload`.
pub fn relink_bytes(
    artifact: &[u8],
    compiled_schema: &[u8],
    links: &cedar_policy::PolicySet,
    remove: &[&str],
) -> Result<Vec<u8>, Error> {
    use cedar_policy::proto::traits::Protobuf;
    let lpb = links
        .encode()
        .map_err(|e| Error::Convert(ConvertError::Convert(format!("links: {e}"))))?;
    let b = cedarc::relink(artifact, compiled_schema, &lpb, remove)
        .map_err(|e| Error::Cedarc(e.to_string()))?;
    // The relinked compiled policy set has the kind of the input compiled policy set (as in
    // `cedarc relink`).
    let kind = match cedarc_kernel::relink::split_policy_set(&artifact.to_vec()) {
        Ok(sp) if matches!(sp.kind, cedarc::Kind::Full) => cedarc::Kind::Full,
        _ => cedarc::Kind::Decision,
    };
    cedarc::check_limits(&b, &kind).map_err(|e| Error::Cedarc(e.to_string()))?;
    Ok(b)
}

/// [`relink_bytes`], then [`PolicySet::from_bytes`] for `schema`, which must be the loaded form
/// of `compiled_schema`.
pub fn relink<K: Kind>(
    artifact: &[u8],
    compiled_schema: &[u8],
    links: &cedar_policy::PolicySet,
    remove: &[&str],
    schema: &Arc<CompiledSchema>,
) -> Result<PolicySet<K>, Error> {
    let b = relink_bytes(artifact, compiled_schema, links, remove)?;
    PolicySet::from_bytes(schema, &b).map_err(Error::Load)
}

/// [`relink_bytes`], then `UncheckedPolicySet::from_bytes`, without the compiled schema.
pub fn relink_unchecked<K: Kind>(
    artifact: &[u8],
    compiled_schema: &[u8],
    links: &cedar_policy::PolicySet,
    remove: &[&str],
) -> Result<UncheckedPolicySet<K>, Error> {
    let b = relink_bytes(artifact, compiled_schema, links, remove)?;
    UncheckedPolicySet::from_bytes(&b).map_err(Error::Load)
}
