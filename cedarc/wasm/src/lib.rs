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

//! WebAssembly bindings of `cedarc`, the Cedar policy compiler, for the browser demo.
//!
//! **This build is not covered by the proofs.** The Rust kernels of `cedarc` and `cedarx` are
//! verified with Aeneas and Verus against the Lean specification under the assumption that
//! `usize` has 64 bits. WebAssembly in the browser (`wasm32`) has a 32-bit `usize`, so this
//! build uses the kernels' `unverified-32bit` feature, which lifts the assumption. The
//! compiled code is the same Rust source; what the proofs say about it does not carry over
//! until the 32-bit case is checked. [`warning`] returns this text for the page to show.
//!
//! Every function takes text and returns bytes or a JavaScript value, and fails with a
//! JavaScript `Error` whose message is the compiler's.

use cedarc::{
    Format, Kind, Metadata, check_limits, compile_policy_set_encoded, compile_schema_from,
    from_ast, input_hash, parse_policies, parse_schema, schema_id,
};
use serde::Serialize;
use wasm_bindgen::prelude::*;

/// Call once, before anything else: panics are reported to the browser console.
#[wasm_bindgen]
pub fn init() {
    console_error_panic_hook::set_once();
}

/// What the page must tell the user about this build.
#[wasm_bindgen]
pub fn warning() -> String {
    "This build runs the cedarc and cedarx Rust code compiled to 32-bit WebAssembly. The proofs of \
     the Rust kernels against the Lean specification assume a 64-bit usize, so they do not cover \
     this build. Use the native cedarc and cedarx for anything that matters."
        .to_string()
}

fn err(e: impl std::fmt::Display) -> JsError {
    JsError::new(&e.to_string())
}

/// The compiled schema (the bytes of a `.cesc`) of a schema in Cedar syntax, as
/// `cedarc --schema <file> <output.cesc>` writes it.
#[wasm_bindgen]
pub fn compile_schema(schema: &str) -> Result<Vec<u8>, JsError> {
    let schema = parse_schema(schema.as_bytes(), Format::Cedar).map_err(err)?;
    compile_schema_from(&schema).map_err(err)
}

/// The compiled policy set (the bytes of a `.cepa`) of a policy set in Cedar syntax, for a schema
/// in Cedar syntax, as `cedarc --policies` writes it with `--full` (`kind` is `"full"`) or
/// `--decision` (`"decision"`).
#[wasm_bindgen]
pub fn compile_policies(policies: &str, schema: &str, kind: &str) -> Result<Vec<u8>, JsError> {
    let (k, check) = match kind {
        "full" => (Kind::Full, Kind::Full),
        "decision" => (Kind::Decision, Kind::Decision),
        _ => {
            return Err(err(format!(
                "unknown kind {kind}: expected full or decision"
            )));
        }
    };
    let schema = parse_schema(schema.as_bytes(), Format::Cedar).map_err(err)?;
    let ps = parse_policies(policies.as_bytes(), Format::Cedar, None).map_err(err)?;
    let input = from_ast(&ps, &schema).map_err(err)?;
    let md = Metadata {
        hash: input_hash(policies.as_bytes(), None),
        schema_id: schema_id(&input.schema),
        payload: Vec::new(),
        sections: Vec::new(),
    };
    let b = compile_policy_set_encoded(&input, k, &md).map_err(err)?;
    check_limits(&b, &check).map_err(err)?;
    Ok(b)
}

#[derive(Serialize)]
struct PolicyRow {
    /// The id cedarc and cedar-policy give the policy: `policy0`, `policy1`, ...
    id: String,
    /// The `@id("...")` annotation, if the policy has one.
    name: Option<String>,
    effect: &'static str,
    template: bool,
    /// Where the policy is in the text, in UTF-16 code units (the offsets of a JavaScript string).
    start: Option<usize>,
    end: Option<usize>,
}

/// The policies and templates of a policy set in Cedar syntax: id, `@id` annotation, effect and
/// position in the text.
#[wasm_bindgen]
pub fn policy_table(policies: &str) -> Result<JsValue, JsError> {
    let ps = parse_policies(policies.as_bytes(), Format::Cedar, None).map_err(err)?;
    let core: &cedar_policy_core::ast::PolicySet = ps.as_ref();
    // The core templates carry the source locations; a static policy is a template without slots.
    let utf16 = |byte: usize| policies.get(..byte).map(|p| p.encode_utf16().count());
    let place: std::collections::HashMap<String, (Option<usize>, Option<usize>)> = core
        .all_templates()
        .map(|t| {
            (
                t.id().to_string(),
                t.loc()
                    .map_or((None, None), |l| (utf16(l.start()), utf16(l.end()))),
            )
        })
        .collect();
    let eff = |e: &dyn std::fmt::Debug| {
        if format!("{e:?}") == "Permit" {
            "permit"
        } else {
            "forbid"
        }
    };
    let row = |id: String, name: Option<&str>, effect: &'static str, template: bool| {
        let (start, end) = place.get(&id).copied().unwrap_or((None, None));
        PolicyRow {
            id,
            name: name.map(str::to_string),
            effect,
            template,
            start,
            end,
        }
    };
    let mut rows: Vec<PolicyRow> = ps
        .policies()
        .map(|p| {
            row(
                p.id().to_string(),
                p.annotation("id"),
                eff(&p.effect()),
                false,
            )
        })
        .collect();
    rows.extend(ps.templates().map(|t| {
        row(
            t.id().to_string(),
            t.annotation("id"),
            eff(&t.effect()),
            true,
        )
    }));
    serde_wasm_bindgen::to_value(&rows).map_err(err)
}
