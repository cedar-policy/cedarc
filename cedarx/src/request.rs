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

//! The packed request: the four request variables packed once into the
//! request segment (`docs/BYTECODE_DESIGN.md` §6.2).

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use cedarx_kernel::PValue;

use crate::arena::{Addr, ArenaBuf, PackError, SEG_REQUEST, pack_pfields, pack_uid};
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

#[derive(Clone, Debug)]
pub struct PackedRequest {
    pub(crate) arena: ArenaBuf,
    pub(crate) principal: Addr,
    pub(crate) action: Addr,
    pub(crate) resource: Addr,
    pub(crate) context: Addr,
    scratch: Scratch,
}

impl PackedRequest {
    fn empty() -> Self {
        PackedRequest {
            arena: ArenaBuf::new(SEG_REQUEST),
            principal: 0,
            action: 0,
            resource: 0,
            context: 0,
            scratch: Scratch::default(),
        }
    }

    pub fn new(req: &Request) -> Result<Self, PackError> {
        let mut p = Self::empty();
        p.repack(req)?;
        Ok(p)
    }

    /// Pack `req` into this request, reusing its buffers: the request is
    /// converted to kernel values in the buffers of the previous one, and
    /// packed by the kernel (`cedarx_kernel::pack`).
    pub fn repack(&mut self, req: &Request) -> Result<(), PackError> {
        let a = &mut self.arena;
        let s = &mut self.scratch;
        a.clear();
        let [p, ac, r] = &mut s.uids;
        req.principal.fill_bytes(p);
        req.action.fill_bytes(ac);
        req.resource.fill_bytes(r);
        fill_record(&mut s.context, &req.context);
        self.principal = pack_uid(a, p)?;
        self.action = pack_uid(a, ac)?;
        self.resource = pack_uid(a, r)?;
        self.context = pack_pfields(a, &s.context, 0, &mut s.stack)?;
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
        let mut p = PackedRequest::new(&Request {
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
            let q = PackedRequest::new(&req).unwrap();
            assert_eq!(p.arena.data, q.arena.data);
            assert_eq!(
                (p.principal, p.action, p.resource, p.context),
                (q.principal, q.action, q.resource, q.context)
            );
        }
    }
}
