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

//! The loaded request: the four request variables laid out once in the
//! request segment (`docs/BYTECODE_DESIGN.md` §6.2).

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use cedarx_kernel::PValue;

use crate::arena::{Addr, ArenaBuf, LayoutError, SEG_REQUEST, pack_pfields, pack_uid};
use crate::value::{Request, fill_record};

/// The kernel values of the last request packed, kept so that the next
/// request is converted into the same buffers: the type and id bytes of the
/// principal, action and resource, and the context fields; and the kernel's
/// stack of record field addresses.
#[derive(Clone, Debug, Default)]
struct Scratch {
    uids: [(Vec<u8>, Vec<u8>); 3],
    context: Vec<(Vec<u8>, PValue)>,
    stack: Vec<u32>,
}

/// A request laid out in the request segment of the VM, with the addresses of its principal,
/// action, resource and context.
#[derive(Clone, Debug)]
pub struct LoadedRequest {
    pub(crate) arena: ArenaBuf,
    pub(crate) principal: Addr,
    pub(crate) action: Addr,
    pub(crate) resource: Addr,
    pub(crate) context: Addr,
    scratch: Scratch,
}

impl LoadedRequest {
    fn empty() -> Self {
        LoadedRequest {
            arena: ArenaBuf::new(SEG_REQUEST),
            principal: 0,
            action: 0,
            resource: 0,
            context: 0,
            scratch: Scratch::default(),
        }
    }

    /// Lays out `req` in a new request segment.
    pub fn new(req: &Request) -> Result<Self, LayoutError> {
        let mut p = Self::empty();
        p.repack(req)?;
        Ok(p)
    }

    /// Pack `req` into this request, reusing its buffers: the request is
    /// converted to kernel values in the buffers of the previous one, and
    /// packed by the kernel (`cedarx_kernel::pack`).
    pub fn repack(&mut self, req: &Request) -> Result<(), LayoutError> {
        let a = &mut self.arena;
        let s = &mut self.scratch;
        a.clear();
        let [p, ac, r] = &mut s.uids;
        req.principal.fill_bytes(p);
        req.action.fill_bytes(ac);
        req.resource.fill_bytes(r);
        fill_record(&mut s.context, &req.context)?;
        self.principal = pack_uid(a, p)?;
        self.action = pack_uid(a, ac)?;
        self.resource = pack_uid(a, r)?;
        self.context = pack_pfields(a, &s.context, 0, &mut s.stack)?;
        Ok(())
    }

    /// The request segment and the addresses in it of the principal, the action, the resource and
    /// the context.
    pub fn parts(&self) -> (&[u8], [u32; 4]) {
        (
            &self.arena.data,
            [self.principal, self.action, self.resource, self.context],
        )
    }

    /// The request of the protobuf `Request` message `bytes` (`cedar_policy::Request`
    /// encoded with `Protobuf::encode`), packed by the kernel's `load_request`
    /// (`ProtoRequest.load_request_correct`, `docs/DESIGN.md` §3.5).
    pub fn from_protobuf(bytes: &[u8]) -> Result<Self, cedarx_kernel::ProtoError> {
        let mut p = Self::empty();
        p.repack_protobuf(bytes)?;
        Ok(p)
    }

    /// Replace this request by the one of the protobuf `Request` message `bytes`. The request
    /// segment is the one the kernel builds, so its buffer is not reused. On an error this
    /// request is unchanged.
    pub fn repack_protobuf(&mut self, bytes: &[u8]) -> Result<(), cedarx_kernel::ProtoError> {
        let (seg, vars) = cedarx_kernel::load_request(bytes)?;
        self.arena = ArenaBuf::from_vec(SEG_REQUEST, seg);
        self.principal = vars.principal;
        self.action = vars.action;
        self.resource = vars.resource;
        self.context = vars.context;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::value::{EntityUid, Value};

    /// Repacking into the buffers of earlier requests (the scratch values)
    /// gives what packing afresh gives.
    #[test]
    fn repack_matches_new() {
        let uid = EntityUid::parse_type;
        let ctx = |k: &str, v: Value| BTreeMap::from([(k.to_string(), v)]);
        let reqs = [
            (
                uid("User", "alice"),
                uid("Action", "read"),
                uid("Doc", "d"),
                BTreeMap::new(),
            ),
            (
                uid("User", "bob"),
                uid("Action", "read"),
                uid("Doc", "d"),
                ctx("n", Value::Long(1)),
            ),
            (
                uid("User", "bob"),
                uid("Action", "write"),
                uid("Doc", "d"),
                ctx("n", Value::Bool(true)),
            ),
            (
                uid("A::User", "bob"),
                uid("Action", "write"),
                uid("Doc", "e"),
                ctx("m", Value::String("s".into())),
            ),
            (
                uid("A::User", "bob"),
                uid("A::Action", "write"),
                uid("Doc", "e"),
                ctx("m", Value::Set(vec![Value::Long(1), Value::Long(1)])),
            ),
            (
                uid("A::User", "bob"),
                uid("A::Action", "write"),
                uid("A::Doc", "e"),
                ctx("m", Value::Record(ctx("x", Value::Long(2)))),
            ),
            (
                uid("A::User", "bob"),
                uid("A::Action", "write"),
                uid("A::Doc", "e"),
                BTreeMap::new(),
            ),
        ];
        let mut p = LoadedRequest::new(&Request {
            principal: uid("X", ""),
            action: uid("X", ""),
            resource: uid("X", ""),
            context: BTreeMap::new(),
        })
        .unwrap();
        for (principal, action, resource, context) in reqs.iter().chain(reqs.iter().rev()) {
            let req = Request {
                principal: principal.clone(),
                action: action.clone(),
                resource: resource.clone(),
                context: context.clone(),
            };
            p.repack(&req).unwrap();
            let q = LoadedRequest::new(&req).unwrap();
            assert_eq!(p.arena.data, q.arena.data);
            assert_eq!(
                (p.principal, p.action, p.resource, p.context),
                (q.principal, q.action, q.resource, q.context)
            );
        }
    }

    /// The request packed from the protobuf encoding of a `cedar_policy::Request` is the one
    /// `LoadedRequest::new` packs from the same request (no context holds a set with more than
    /// one element: cedar-policy writes set elements in its own order).
    #[cfg(feature = "cedar")]
    #[test]
    fn from_protobuf_matches_new() {
        use cedar_policy::proto::traits::Protobuf;
        let uid = |s: &str| s.parse::<cedar_policy::EntityUid>().unwrap();
        let ctx = serde_json::json!({
            "n": 1, "b": true, "s": "é", "e": [], "l": [7],
            "r": {"x": {"y": [1]}, "z": ""},
            "u": {"__entity": {"type": "A::B", "id": "i"}},
            "d": {"__extn": {"fn": "decimal", "arg": "1.5"}},
        });
        let cp = cedar_policy::Request::new(
            uid(r#"A::User::"alice""#),
            uid(r#"Action::"read""#),
            uid(r#"Doc::"""#),
            cedar_policy::Context::from_json_value(ctx, None).unwrap(),
            None,
        )
        .unwrap();
        let p = LoadedRequest::from_protobuf(&cp.encode().unwrap()).unwrap();
        let q = LoadedRequest::new(&crate::cedar::request(&cp).unwrap()).unwrap();
        assert_eq!(p.arena.data, q.arena.data);
        assert_eq!(
            (p.principal, p.action, p.resource, p.context),
            (q.principal, q.action, q.resource, q.context)
        );
        // On an error the request is unchanged.
        let mut r = p.clone();
        assert!(r.repack_protobuf(&[0x0a, 0x7f]).is_err());
        assert_eq!(r.arena.data, p.arena.data);
    }
}
