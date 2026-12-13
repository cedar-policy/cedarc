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

//! The Rust part of the walkthrough of `README.md`: load an artifact and its
//! compiled schema, answer a request, link a template with `cedarc::relink`,
//! load the relinked artifact for the same compiled schema with `reload`, and
//! answer the request again.
//!
//!     cargo run --release --example walkthrough -- <example-dir> <out-dir>
//!
//! `<example-dir>` holds `policy.cedar` (with the template `shared-view`) and
//! `entities.json`; `<out-dir>` holds `full.cepa` and `schema.cesc`, which
//! `cedarc --full` and `cedarc --schema` wrote. The example writes
//! `<out-dir>/links.pb` and `<out-dir>/linked.cepa`. `README.md` quotes the body
//! of `main` between the `walkthrough` markers.

use std::collections::{BTreeMap, HashMap};
use std::fs::{read, read_to_string, write};
use std::path::Path;
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedarx::{CompiledSchema, EntityUid, IpNet, PolicySet, Request, Session, Store, Value};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let (example, out) = (Path::new(&args[1]), Path::new(&args[2]));
    // walkthrough:begin
    // Load the compiled schema once (it is shared, behind an Arc), then the
    // artifact, and check the entities once.
    // Store::from_json adds the schema's action entities, which entities.json
    // does not list.
    let full = read(out.join("full.cepa"))?;
    let cesc = read(out.join("schema.cesc"))?;
    let schema = CompiledSchema::from_bytes(&cesc)?.into_shared();
    let mut set = PolicySet::from_bytes(&schema, &full)?;
    let entities = read_to_string(example.join("entities.json"))?;
    let store = Store::from_json(&schema, &entities)?;

    // Can bob view alice's private photo?
    let request = Request {
        principal: EntityUid::parse_type("User", "bob"),
        action: EntityUid::parse_type("Action", "view"),
        resource: EntityUid::parse_type("Photo", "whiteboard.jpg"),
        context: BTreeMap::from([
            ("authenticated".to_string(), Value::Bool(true)),
            (
                "source_ip".to_string(),
                Value::Ip(IpNet::parse("192.168.1.21").unwrap()),
            ),
        ]),
    };
    let mut session = Session::new(&set, &store);
    println!("{:?}", session.is_authorized(&request)?.decision);
    drop(session);

    // Link the template shared-view to bob and the photo.
    let parsed = cedar_policy::PolicySet::from_str(&read_to_string(example.join("policy.cedar"))?)?;
    let template = parsed
        .templates()
        .find(|t| t.annotation("id") == Some("shared-view"))
        .unwrap();
    let mut links = cedar_policy::PolicySet::new();
    links.add_template(template.new_id(cedar_policy::PolicyId::new("shared-view")))?;
    links.link(
        cedar_policy::PolicyId::new("shared-view"),
        cedar_policy::PolicyId::new("bob-whiteboard"),
        HashMap::from([
            (cedar_policy::SlotId::principal(), r#"User::"bob""#.parse()?),
            (
                cedar_policy::SlotId::resource(),
                r#"Photo::"whiteboard.jpg""#.parse()?,
            ),
        ]),
    )?;
    write(out.join("links.pb"), links.encode()?)?;

    // Relink the artifact (no link removed), load it for the same compiled
    // schema, and ask again. The store checked above stays checked.
    let linked = cedarx_integration::relink_bytes(&full, &cesc, &links, &[])?;
    write(out.join("linked.cepa"), &linked)?;
    set.reload(&linked)?;
    let mut session = Session::new(&set, &store);
    println!("{:?}", session.is_authorized(&request)?.decision);
    // walkthrough:end
    Ok(())
}
