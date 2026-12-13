#!/usr/bin/env python3
# Copyright Cedar Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Generate seven differential and benchmark fixtures modelled on published Cedar
deployments, to check the compiler's choices against policy shapes other than
those it was tuned on.

- verified_access: AWS Verified Access style. Every policy is scope-less, or
  constrains only the endpoint, and reads the trust data in the context
  (identity, device posture, HTTP request or TCP flow): nested records, `like`
  on hosts, paths and user agents, `isInRange` on the client address,
  `contains`/`containsAny` on groups. No entity attribute is read but the
  endpoint's tier.
- k8s_authz: the schema of cedar-access-control-for-k8s (users, service
  accounts and nodes in groups; resources and non-resource URLs; one action per
  verb). Group scopes, optional attributes guarded by `has`, `like` on
  namespaces and paths, `unless` guardrails, a set of records.
- saas_tenants: a multi-tenant store shared by all tenants (Verified
  Permissions' shared policy store): tenant isolation as one forbid,
  `resource in principal.tenant`; global roles; action groups; plan and
  feature gating through an entity-valued attribute.
- doc_sharing: Google Drive style sharing. Most policies are what template
  links expand to (`permit (principal == ?principal, action in <role>,
  resource in ?resource)`), N_SHARES of them, plus owner, lock and suspension
  rules. cedarc does not take templates, so the links are written as the
  static policies they stand for.
- bank_transfers: decimals (balances, limits), long arithmetic (daily totals),
  business hours on `datetime`, a sanctions list, entity tags (region, legal
  hold), four-eyes approval over a set of entities in the context.
- clinical_records: care-team membership through attribute chains
  (`principal in resource.patient.careTeam`), optional attributes, break-glass
  with an optional context field, sensitivity labels, consent, a 24-hour
  amendment window and a retention period.
- iot_fleet: four principal types and five resource types, with policies per
  type pair, an entity in the context (the firmware image), tags and IP ranges.
- guard_*: eight small fixtures of one shape each, for the leading conjuncts of a
  policy that cannot raise an error and come before an entity read that can (a cheap
  check, then a read: the usual shape of an attribute-based policy). They share one schema
  (users in teams, documents with an owner, a classification and tags, a request
  context with an address, a flag, a region and an hour) and have 20 permits each:
  guard_has_role (`principal has role && principal.role == ".." && resource.owner ==
  principal`, a prefix of two, usually false at the second), guard_ip_range
  (`context.sourceIp.isInRange(ip("10.k.0.0/16")) && resource.classification.level <=
  principal.clearance`, usually false), guard_flag_true (`context.mfa && ..`, usually
  true), guard_flag_false (`context.region == "rk" && ..`, usually false), guard_three
  (a prefix of three conjuncts on the context), guard_middle (the unsafe read is in the
  middle of three conjuncts, `context.region == "rk" && resource.owner == principal &&
  resource.classification.level >= ..`, a condition nested to the left, usually false),
  guard_scope_in (`principal in
  Team::"tk"` in the scope, then reads), and guard_or_reads (`resource.tags.contains(..)
  || principal in resource.owner.team`: both operands read an entity, so there is no
  safe prefix and the rule does not apply).

Sizes are chosen so that the generated requests (every principal, action and
resource of the schema over the entities, `cedarx-integration/src/fixture.rs`) stay under the
benchmark's 10000, so that every action is measured.

Run from this directory: `python3 gen_domains.py`. Deterministic.
"""

import json
import os
import random

here = os.path.dirname(os.path.abspath(__file__))

N_SHARES = 400


def write(name, schema, policies, entities, contexts):
    """`contexts`: (action UID as `EntityUid` prints it, context) pairs, written
    as `queries/<action>/<n>.json`."""
    d = os.path.join(here, name)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, "schema.cedarschema"), "w") as f:
        f.write(schema.strip() + "\n")
    with open(os.path.join(d, "policy.cedar"), "w") as f:
        f.write(policies.strip() + "\n")
    with open(os.path.join(d, "entities.json"), "w") as f:
        json.dump(entities, f, indent=1)
        f.write("\n")
    q = os.path.join(d, "queries")
    counts = {}
    for action, ctx in contexts:
        a = action.split('"')[1]
        counts[a] = counts.get(a, 0) + 1
        os.makedirs(os.path.join(q, a), exist_ok=True)
        with open(os.path.join(q, a, f"c{counts[a]}.json"), "w") as f:
            json.dump({"action": action, "context": ctx}, f, indent=1)
            f.write("\n")


def uid(t, i):
    return {"type": t, "id": i}


def ent(t, i, attrs=None, parents=(), tags=None):
    e = {"uid": uid(t, i), "attrs": attrs or {}, "parents": [uid(*p) for p in parents]}
    if tags is not None:
        e["tags"] = tags
    return e


def ext(fn, arg):
    return {"__extn": {"fn": fn, "arg": arg}}


def dec(s):
    return ext("decimal", s)


def dt(s):
    return ext("datetime", s)


def ipa(s):
    return ext("ip", s)


def eref(t, i):
    return {"__entity": uid(t, i)}


# ---------------------------------------------------------------------------
# verified_access

VA_SCHEMA = """
// AWS Verified Access style trust data (identity provider, device posture,
// HTTP request, TCP flow). The policies are scope-less or constrain only the
// endpoint.
namespace VA {
  type Identity = {
    user: { email: String, email_verified: Bool, sub: String },
    groups: Set<String>,
    mfa: Bool,
    auth_age_s: Long,
  };
  type Device = {
    risk: String,
    managed: Bool,
    os: { family: String, version: Long },
    score: Long,
    compliant?: Bool,
  };
  type HttpRequest = {
    http_method: String,
    hostname: String,
    path: String,
    port: Long,
    user_agent: String,
    client_ip: ipaddr,
  };
  type TcpFlow = { client_ip: ipaddr, destination_port: Long };
  entity Session;
  entity Endpoint { tier: String };
  action http appliesTo {
    principal: [Session], resource: [Endpoint],
    context: { identity: Identity, device: Device, http_request: HttpRequest },
  };
  action tcp appliesTo {
    principal: [Session], resource: [Endpoint],
    context: { identity: Identity, device: Device, tcp_flow: TcpFlow },
  };
}
"""

VA_POLICIES = """
@id("baseline-web")
permit (principal, action == VA::Action::"http", resource)
when {
  resource.tier == "internal" &&
  context.identity.user.email_verified &&
  context.identity.user.email like "*@example.com" &&
  context.identity.groups.contains("employees") &&
  ["LOW", "MEDIUM"].contains(context.device.risk) &&
  context.http_request.port == 443
};

@id("payroll")
permit (principal, action == VA::Action::"http", resource == VA::Endpoint::"payroll")
when {
  context.identity.groups.contains("finance") &&
  context.identity.mfa &&
  context.device.managed &&
  context.device.score >= 70
};

@id("hr")
permit (principal, action == VA::Action::"http", resource == VA::Endpoint::"hr")
when {
  context.identity.groups.containsAny(["hr", "hr-admins"]) &&
  context.identity.mfa &&
  context.device.managed
};

@id("git")
permit (principal, action == VA::Action::"http", resource == VA::Endpoint::"git")
when {
  context.identity.groups.containsAny(["eng", "sre"]) &&
  context.http_request.hostname like "git.*.example.com" &&
  context.device.risk != "HIGH"
};

@id("console")
permit (principal, action == VA::Action::"http", resource == VA::Endpoint::"console")
when {
  context.identity.groups.contains("sre") &&
  context.identity.auth_age_s < 3600 &&
  context.http_request.client_ip.isInRange(ip("10.0.0.0/8"))
};

@id("metrics-read")
permit (principal, action == VA::Action::"http", resource == VA::Endpoint::"metrics")
when {
  context.http_request.http_method == "GET" &&
  context.http_request.path like "/api/v1/*" &&
  context.identity.user.email_verified
};

@id("bastion-ssh")
permit (principal, action == VA::Action::"tcp", resource == VA::Endpoint::"bastion")
when {
  context.tcp_flow.destination_port == 22 &&
  context.identity.groups.contains("sre") &&
  context.device.managed &&
  context.tcp_flow.client_ip.isInRange(ip("10.0.0.0/8"))
};

@id("db")
permit (principal, action == VA::Action::"tcp", resource == VA::Endpoint::"db")
when {
  context.tcp_flow.destination_port == 5432 &&
  context.identity.groups.containsAny(["data", "sre"]) &&
  context.identity.mfa
};

@id("deny-risk")
forbid (principal, action, resource)
when { context.device.risk == "HIGH" || context.device.risk == "CRITICAL" };

@id("deny-blocked-range")
forbid (principal, action == VA::Action::"http", resource)
when {
  context.http_request.client_ip.isInRange(ip("203.0.113.0/24")) ||
  context.http_request.client_ip.isInRange(ip("198.18.0.0/15"))
};

@id("deny-prod-without-mfa")
forbid (principal, action, resource)
when { resource.tier == "prod" }
unless { context.identity.mfa };

@id("deny-prod-writes")
forbid (principal, action == VA::Action::"http", resource)
when {
  resource.tier == "prod" &&
  ["POST", "PUT", "DELETE", "PATCH"].contains(context.http_request.http_method)
}
unless { context.identity.groups.contains("admins") || resource == VA::Endpoint::"payroll" };

@id("deny-sensitive-paths")
forbid (principal, action == VA::Action::"http", resource)
when {
  context.http_request.path like "*/.git/*" ||
  context.http_request.path like "*/admin/*" ||
  context.http_request.path like "*.env"
}
unless { context.identity.groups.contains("sre") };

@id("deny-scripted-prod")
forbid (principal, action == VA::Action::"http", resource)
when {
  resource.tier == "prod" &&
  (context.http_request.user_agent like "curl/*" ||
   context.http_request.user_agent like "python-requests/*")
};

@id("deny-old-os")
forbid (principal, action, resource)
when {
  (context.device.os.family == "windows" && context.device.os.version < 10) ||
  (context.device.os.family == "macos" && context.device.os.version < 13)
};

@id("deny-noncompliant")
forbid (principal, action, resource)
when { context.device has compliant && !context.device.compliant };

@id("deny-stale-auth")
forbid (principal, action, resource)
when { context.identity.auth_age_s > 43200 };
"""


def va_identity(email, groups, mfa=True, verified=True, age=600):
    return {
        "user": {"email": email, "email_verified": verified, "sub": email.split("@")[0]},
        "groups": groups,
        "mfa": mfa,
        "auth_age_s": age,
    }


def va_device(risk="LOW", managed=True, os=("macos", 14), score=90, compliant=None):
    d = {"risk": risk, "managed": managed, "os": {"family": os[0], "version": os[1]}, "score": score}
    if compliant is not None:
        d["compliant"] = compliant
    return d


def va_http(method, host, path, ip, ua="Mozilla/5.0", port=443):
    return {
        "http_method": method,
        "hostname": host,
        "path": path,
        "port": port,
        "user_agent": ua,
        "client_ip": ipa(ip),
    }


def verified_access():
    entities = [ent("VA::Session", f"s{i}") for i in range(1, 4)]
    for name, tier in [
        ("payroll", "prod"), ("hr", "prod"), ("console", "prod"), ("bastion", "prod"),
        ("db", "prod"), ("wiki", "internal"), ("git", "internal"), ("metrics", "internal"),
    ]:
        entities.append(ent("VA::Endpoint", name, {"tier": tier}))
    emp = ["employees"]
    http = [
        (va_identity("ana@example.com", emp + ["sre", "admins"], age=300),
         va_device(), va_http("GET", "console.example.com", "/admin/users", "10.1.2.3")),
        (va_identity("ben@example.com", emp + ["finance"]),
         va_device(score=85), va_http("POST", "payroll.example.com", "/payroll/run", "10.4.0.8")),
        (va_identity("cy@example.com", emp + ["eng"], mfa=False),
         va_device("MEDIUM", managed=False, score=55),
         va_http("GET", "git.eu.example.com", "/org/repo", "198.51.100.7")),
        (va_identity("dee@contractor.io", ["contractors"]),
         va_device("HIGH", managed=False, os=("windows", 11), score=20),
         va_http("GET", "wiki.example.com", "/page/1", "198.51.100.9")),
        (va_identity("eli@example.com", emp),
         va_device(), va_http("GET", "wiki.example.com", "/page/2", "203.0.113.5")),
        (va_identity("fay@example.com", emp + ["eng"]),
         va_device(), va_http("POST", "metrics.example.com", "/api/v1/write", "10.9.9.9")),
        (va_identity("gus@example.com", emp + ["eng"]),
         va_device(), va_http("GET", "metrics.example.com", "/api/v1/query", "10.9.9.9",
                              ua="curl/8.4.0")),
        (va_identity("hal@example.com", emp + ["hr"]),
         va_device(os=("windows", 7)), va_http("GET", "hr.example.com", "/people", "10.2.0.1")),
        (va_identity("ivy@example.com", emp + ["hr-admins"]),
         va_device(compliant=False), va_http("GET", "hr.example.com", "/people", "10.2.0.1")),
        (va_identity("jo@example.com", emp, verified=False),
         va_device("MEDIUM"), va_http("GET", "wiki.example.com", "/page/3", "10.3.3.3")),
        (va_identity("kai@example.com", emp + ["eng"], age=50000),
         va_device(), va_http("GET", "git.us.example.com", "/org/repo/.git/config", "10.5.5.5")),
    ]
    tcp = [
        (va_identity("ana@example.com", emp + ["sre"]), va_device(),
         {"client_ip": ipa("10.0.0.5"), "destination_port": 22}),
        (va_identity("lu@example.com", emp + ["data"]), va_device("MEDIUM", compliant=True),
         {"client_ip": ipa("10.2.2.2"), "destination_port": 5432}),
        (va_identity("cy@example.com", emp + ["eng"], mfa=False), va_device(managed=False),
         {"client_ip": ipa("198.51.100.7"), "destination_port": 22}),
        (va_identity("mo@example.com", emp + ["sre"]), va_device("CRITICAL"),
         {"client_ip": ipa("10.0.0.6"), "destination_port": 22}),
    ]
    contexts = [('VA::Action::"http"', {"identity": i, "device": d, "http_request": h})
                for i, d, h in http]
    contexts += [('VA::Action::"tcp"', {"identity": i, "device": d, "tcp_flow": t})
                 for i, d, t in tcp]
    write("verified_access", VA_SCHEMA, VA_POLICIES, entities, contexts)


# ---------------------------------------------------------------------------
# k8s_authz

K8S_SCHEMA = """
// The authorization schema of cedar-access-control-for-k8s, without the
// admission part. `ExtraAttribute.values` is required here (optional
// upstream), so that a record literal can be compared with an element of
// `extra`; Cedar's validator finds no common type for the two otherwise.
namespace k8s {
  type ExtraAttribute = { key: String, values: Set<String> };
  type LabelRequirement = { key: String, operator: String, values: Set<String> };
  entity Group { name: String };
  entity User in [Group] { name: String, extra?: Set<ExtraAttribute> };
  entity ServiceAccount in [Group] {
    name: String, namespace: String, extra?: Set<ExtraAttribute>,
  };
  entity Node in [Group] { name: String, extra?: Set<ExtraAttribute> };
  entity Resource {
    apiGroup: String,
    resource: String,
    namespace?: String,
    name?: String,
    subresource?: String,
    labelSelector?: Set<LabelRequirement>,
  };
  entity NonResourceURL { path: String };
  action get, list, watch appliesTo {
    principal: [User, ServiceAccount, Node], resource: [Resource, NonResourceURL],
  };
  action create, update, patch, delete, deletecollection appliesTo {
    principal: [User, ServiceAccount, Node], resource: [Resource],
  };
  action impersonate appliesTo {
    principal: [User, ServiceAccount, Node], resource: [User, Group, ServiceAccount],
  };
}
"""

K8S_POLICIES = """
@id("cluster-admins")
permit (principal in k8s::Group::"system:masters", action, resource);

@id("viewers")
permit (
  principal in k8s::Group::"viewers",
  action in [k8s::Action::"get", k8s::Action::"list", k8s::Action::"watch"],
  resource is k8s::Resource
)
unless { resource.resource == "secrets" && resource.apiGroup == "" };

@id("health")
permit (
  principal in k8s::Group::"system:authenticated",
  action == k8s::Action::"get",
  resource is k8s::NonResourceURL
)
when {
  ["/version", "/healthz", "/livez", "/readyz"].contains(resource.path) ||
  resource.path like "/healthz/*" ||
  resource.path like "/livez/*"
};

@id("prometheus-urls")
permit (
  principal == k8s::ServiceAccount::"monitoring:prometheus",
  action == k8s::Action::"get",
  resource is k8s::NonResourceURL
)
when { resource.path == "/metrics" || resource.path like "/metrics/*" };

@id("prometheus-discovery")
permit (
  principal == k8s::ServiceAccount::"monitoring:prometheus",
  action in [k8s::Action::"get", k8s::Action::"list", k8s::Action::"watch"],
  resource is k8s::Resource
)
when {
  resource.apiGroup == "" &&
  ["pods", "services", "endpoints", "nodes"].contains(resource.resource)
};

@id("sa-own-configmaps")
permit (
  principal is k8s::ServiceAccount,
  action in [k8s::Action::"get", k8s::Action::"list", k8s::Action::"watch"],
  resource is k8s::Resource
)
when {
  resource has namespace && resource.namespace == principal.namespace &&
  resource.apiGroup == "" && resource.resource == "configmaps"
};

@id("team-a")
permit (principal in k8s::Group::"team-a-devs", action, resource is k8s::Resource)
when { resource has namespace && resource.namespace like "team-a*" }
unless { resource.apiGroup == "rbac.authorization.k8s.io" };

@id("team-b")
permit (principal in k8s::Group::"team-b-devs", action, resource is k8s::Resource)
when { resource has namespace && resource.namespace like "team-b*" }
unless { resource.apiGroup == "rbac.authorization.k8s.io" };

@id("team-c-read")
permit (
  principal in k8s::Group::"team-c-devs",
  action in [k8s::Action::"list", k8s::Action::"watch"],
  resource is k8s::Resource
)
when {
  resource.resource == "pods" &&
  resource has labelSelector &&
  resource.labelSelector.contains({key: "team", operator: "=", values: ["team-c"]})
};

@id("deployers")
permit (
  principal in k8s::Group::"deployers",
  action in [k8s::Action::"create", k8s::Action::"update", k8s::Action::"patch"],
  resource is k8s::Resource
)
when {
  resource.apiGroup == "apps" &&
  ["deployments", "statefulsets", "daemonsets"].contains(resource.resource) &&
  resource has namespace &&
  !["kube-system", "kube-public"].contains(resource.namespace)
};

@id("oncall-logs")
permit (principal in k8s::Group::"oncall", action == k8s::Action::"get", resource is k8s::Resource)
when {
  resource.resource == "pods" &&
  resource has subresource && ["log", "status"].contains(resource.subresource)
};

@id("platform-crds")
permit (principal in k8s::Group::"platform", action, resource is k8s::Resource)
when { resource.apiGroup like "*.platform.example.com" };

@id("nodes-read")
permit (
  principal is k8s::Node,
  action in [k8s::Action::"get", k8s::Action::"list", k8s::Action::"watch"],
  resource is k8s::Resource
)
when {
  resource.apiGroup == "" &&
  ["nodes", "pods", "services", "endpoints", "configmaps"].contains(resource.resource)
};

@id("nodes-own-status")
permit (
  principal is k8s::Node,
  action in [k8s::Action::"update", k8s::Action::"patch"],
  resource is k8s::Resource
)
when {
  resource.resource == "nodes" &&
  resource has subresource && resource.subresource == "status" &&
  resource has name && resource.name == principal.name
};

@id("nodes-leases")
permit (principal in k8s::Group::"system:nodes", action, resource is k8s::Resource)
when {
  resource.apiGroup == "coordination.k8s.io" && resource.resource == "leases" &&
  resource has namespace && resource.namespace == "kube-node-lease"
};

@id("impersonate-ci")
permit (
  principal in k8s::Group::"impersonators",
  action == k8s::Action::"impersonate",
  resource is k8s::ServiceAccount
)
when { resource.namespace like "ci-*" };

@id("deny-exec")
forbid (principal, action == k8s::Action::"create", resource is k8s::Resource)
when { resource.resource == "pods" && resource has subresource && resource.subresource == "exec" }
unless { principal in k8s::Group::"system:masters" || principal in k8s::Group::"oncall" };

@id("deny-kube-system-secrets")
forbid (principal, action, resource is k8s::Resource)
when {
  resource.resource == "secrets" && resource has namespace && resource.namespace == "kube-system"
}
unless { principal in k8s::Group::"system:masters" };

@id("deny-kube-system-writes")
forbid (
  principal,
  action in [k8s::Action::"create", k8s::Action::"update", k8s::Action::"patch",
             k8s::Action::"delete", k8s::Action::"deletecollection"],
  resource is k8s::Resource
)
when { resource has namespace && resource.namespace == "kube-system" }
unless { principal in k8s::Group::"system:masters" || principal is k8s::Node };

@id("deny-namespace-delete")
forbid (
  principal,
  action in [k8s::Action::"delete", k8s::Action::"deletecollection"],
  resource is k8s::Resource
)
when { resource.resource == "namespaces" }
unless { principal in k8s::Group::"system:masters" };

@id("deny-impersonate-admins")
forbid (principal, action == k8s::Action::"impersonate", resource)
when { resource in k8s::Group::"system:masters" }
unless { principal in k8s::Group::"system:masters" };

@id("deny-anonymous")
forbid (principal == k8s::User::"system:anonymous", action, resource)
unless {
  resource is k8s::NonResourceURL && ["/healthz", "/livez", "/readyz"].contains(resource.path)
};

@id("deny-debug-urls")
forbid (principal, action, resource is k8s::NonResourceURL)
when { resource.path like "/debug/*" }
unless { principal in k8s::Group::"system:masters" };

@id("deny-break-glass-users")
forbid (principal is k8s::User, action, resource)
when {
  principal has extra &&
  principal.extra.contains({key: "break-glass", values: ["expired"]})
};
"""


def k8s_authz():
    G = "k8s::Group"
    groups = ["system:masters", "system:authenticated", "system:nodes", "viewers",
              "team-a-devs", "team-b-devs", "team-c-devs", "deployers", "oncall",
              "platform", "impersonators"]
    entities = [ent(G, g, {"name": g}) for g in groups]
    auth = (G, "system:authenticated")
    users = [
        ("alice", ["system:masters"]), ("bob", ["viewers"]),
        ("carol", ["team-a-devs", "deployers"]), ("dave", ["team-b-devs", "oncall"]),
        ("erin", ["team-c-devs"]), ("frank", ["platform", "impersonators"]),
        ("grace", []),
    ]
    for u, gs in users:
        attrs = {"name": u}
        if u == "grace":
            attrs["extra"] = [{"key": "break-glass", "values": ["expired"]}]
        if u == "bob":
            attrs["extra"] = [{"key": "department", "values": ["audit"]}]
        entities.append(ent("k8s::User", u, attrs, [auth] + [(G, g) for g in gs]))
    entities.append(ent("k8s::User", "system:anonymous", {"name": "system:anonymous"}))
    for sa, ns, gs in [
        ("team-a:builder", "team-a", ["deployers"]),
        ("monitoring:prometheus", "monitoring", []),
        ("kube-system:coredns", "kube-system", []),
        ("ci-runner:default", "ci-runner", []),
        ("team-b:app", "team-b", []),
    ]:
        entities.append(ent("k8s::ServiceAccount", sa, {"name": sa.split(":")[1], "namespace": ns},
                            [auth] + [(G, g) for g in gs]))
    for n in ["node-1", "node-2", "node-3"]:
        entities.append(ent("k8s::Node", n, {"name": n}, [auth, (G, "system:nodes")]))

    def res(api, r, ns=None, name=None, sub=None, sel=None):
        path = "/apis/" + api if api else "/api/v1"
        if ns:
            path += "/namespaces/" + ns
        path += "/" + r
        a = {"apiGroup": api, "resource": r}
        if ns is not None:
            a["namespace"] = ns
        if name is not None:
            a["name"] = name
            path += "/" + name
        if sub is not None:
            a["subresource"] = sub
            path += "/" + sub
        if sel is not None:
            a["labelSelector"] = sel
            path += "?" + ",".join(f"{s['key']}={next(iter(s['values']))}" for s in sel)
        return ent("k8s::Resource", path, a)

    team_c = [{"key": "team", "operator": "=", "values": ["team-c"]}]
    entities += [
        res("", "pods", "team-a"),
        res("", "pods", "team-a", "web-1", "log"),
        res("", "pods", "team-a", "web-1", "exec"),
        res("", "secrets", "team-a"),
        res("", "secrets", "kube-system"),
        res("", "configmaps", "kube-system"),
        res("", "configmaps", "team-b"),
        res("", "configmaps", "monitoring"),
        res("apps", "deployments", "team-b"),
        res("apps", "deployments", "kube-system"),
        res("apps", "statefulsets", "team-a-staging"),
        res("", "nodes"),
        res("", "nodes", None, "node-1", "status"),
        res("", "namespaces", None, "team-c"),
        res("rbac.authorization.k8s.io", "rolebindings", "team-a"),
        res("", "pods", "team-c", sel=team_c),
        res("", "pods", "team-c"),
        res("widgets.platform.example.com", "widgets", "team-b"),
        res("", "services", "monitoring"),
        res("coordination.k8s.io", "leases", "kube-node-lease", "node-2"),
    ]
    for p in ["/healthz", "/healthz/etcd", "/livez", "/metrics", "/version", "/debug/pprof/heap"]:
        entities.append(ent("k8s::NonResourceURL", p, {"path": p}))
    # No context: the generated requests have the empty context only.
    write("k8s_authz", K8S_SCHEMA, K8S_POLICIES, entities, [])


# ---------------------------------------------------------------------------
# saas_tenants

SAAS_SCHEMA = """
// A policy store shared by all the tenants of a SaaS application.
namespace SaaS {
  entity Tenant { plan: String, region: String, features: Set<String> };
  entity Role;
  entity User in [Role, Tenant] {
    tenant: Tenant, department: String, active: Bool, mfa: Bool,
  };
  entity Project in [Tenant] {
    tenant: Tenant, owner: User, members: Set<User>, archived: Bool,
  };
  entity Document in [Project] {
    tenant: Tenant, project: Project, owner: User, classification: String,
  };
  entity Invoice in [Tenant] { tenant: Tenant, amountCents: Long, status: String };
  type Ctx = { features: Set<String>, sourceApp: String };
  action ReadActions, WriteActions, AdminActions;
  action viewDocument in [ReadActions]
    appliesTo { principal: [User], resource: [Document], context: Ctx };
  action editDocument in [WriteActions]
    appliesTo { principal: [User], resource: [Document], context: Ctx };
  action deleteDocument in [WriteActions, AdminActions]
    appliesTo { principal: [User], resource: [Document], context: Ctx };
  action viewProject in [ReadActions]
    appliesTo { principal: [User], resource: [Project], context: Ctx };
  action manageProject in [AdminActions]
    appliesTo { principal: [User], resource: [Project], context: Ctx };
  action viewInvoice in [ReadActions]
    appliesTo { principal: [User], resource: [Invoice], context: Ctx };
  action payInvoice in [WriteActions]
    appliesTo { principal: [User], resource: [Invoice], context: Ctx };
  action exportData in [AdminActions]
    appliesTo { principal: [User], resource: [Tenant], context: Ctx };
}
"""

SAAS_POLICIES = """
@id("tenant-isolation")
forbid (principal, action, resource)
unless { resource in principal.tenant };

@id("inactive-users")
forbid (principal, action, resource)
unless { principal.active };

@id("admin")
permit (principal in SaaS::Role::"admin", action, resource);

@id("editor")
permit (
  principal in SaaS::Role::"editor",
  action in [SaaS::Action::"ReadActions", SaaS::Action::"WriteActions"],
  resource is SaaS::Document
);

@id("viewer")
permit (principal in SaaS::Role::"viewer", action in SaaS::Action::"ReadActions", resource);

@id("billing")
permit (
  principal in SaaS::Role::"billing",
  action in [SaaS::Action::"viewInvoice", SaaS::Action::"payInvoice"],
  resource
);

@id("document-owner")
permit (
  principal,
  action in [SaaS::Action::"viewDocument", SaaS::Action::"editDocument",
             SaaS::Action::"deleteDocument"],
  resource
)
when { resource.owner == principal };

@id("project-members-read")
permit (principal, action == SaaS::Action::"viewDocument", resource)
when { resource.project.members.contains(principal) };

@id("project-members-edit")
permit (principal, action == SaaS::Action::"editDocument", resource)
when {
  resource.project.members.contains(principal) &&
  resource.classification != "restricted"
};

@id("project-owner")
permit (
  principal,
  action in [SaaS::Action::"viewProject", SaaS::Action::"manageProject"],
  resource
)
when { resource.owner == principal };

@id("project-sharing")
permit (principal, action == SaaS::Action::"viewProject", resource)
when {
  context.features.contains("project-sharing") &&
  principal.tenant.features.contains("project-sharing") &&
  resource.members.contains(principal)
};

@id("public-documents")
permit (principal, action == SaaS::Action::"viewDocument", resource)
when { resource.classification == "public" };

@id("acme-finance-invoices")
permit (principal in SaaS::Tenant::"acme", action == SaaS::Action::"viewInvoice", resource)
when { principal.department == "finance" };

@id("export-enterprise-only")
forbid (principal, action == SaaS::Action::"exportData", resource)
unless { resource.plan == "enterprise" };

@id("restricted-needs-mfa")
forbid (principal, action, resource is SaaS::Document)
when { resource.classification == "restricted" }
unless { principal.mfa };

@id("archived-read-only")
forbid (principal, action in SaaS::Action::"WriteActions", resource is SaaS::Document)
when { resource.project.archived };

@id("pay-open-only")
forbid (principal, action == SaaS::Action::"payInvoice", resource)
when { resource.status != "open" };

@id("large-payments")
forbid (principal, action == SaaS::Action::"payInvoice", resource)
when { resource.amountCents > 500000 }
unless { principal in SaaS::Role::"admin" && principal.mfa };

@id("legacy-api")
forbid (principal, action, resource)
when { context.sourceApp == "legacy" && !principal.tenant.features.contains("legacy-api") };

@id("legacy-api-read-only")
forbid (principal, action in SaaS::Action::"WriteActions", resource)
when { context.sourceApp == "legacy" };
"""


def saas_tenants():
    T, R, U = "SaaS::Tenant", "SaaS::Role", "SaaS::User"
    tenants = [
        ("acme", "enterprise", "us", ["legacy-api", "project-sharing"]),
        ("globex", "pro", "eu", ["project-sharing"]),
        ("initech", "free", "us", []),
        ("umbrella", "enterprise", "eu", ["legacy-api"]),
    ]
    entities = [ent(T, t, {"plan": p, "region": r, "features": f}) for t, p, r, f in tenants]
    entities += [ent(R, r) for r in ["admin", "editor", "viewer", "billing"]]
    for t, *_ in tenants:
        tu = eref(T, t)
        spec = [
            ("1", ["admin"], "it", True, True),
            ("2", ["editor"], "eng", True, True),
            ("3", ["viewer", "billing"], "finance", True, False),
            ("4", ["viewer"], "sales", t != "globex", True),
        ]
        for n, roles, dept, active, mfa in spec:
            entities.append(ent(U, f"{t}-u{n}",
                                {"tenant": tu, "department": dept, "active": active, "mfa": mfa},
                                [(R, r) for r in roles] + [(T, t)]))
        for n, owner, members, archived in [("p1", "2", ["3", "4"], False),
                                            ("p2", "4", ["2"], t == "initech")]:
            entities.append(ent("SaaS::Project", f"{t}-{n}",
                                {"tenant": tu, "owner": eref(U, f"{t}-u{owner}"),
                                 "members": [eref(U, f"{t}-u{m}") for m in members],
                                 "archived": archived},
                                [(T, t)]))
        for n, proj, owner, cls in [("d1", "p1", "2", "internal"), ("d2", "p1", "3", "restricted"),
                                    ("d3", "p2", "4", "public")]:
            entities.append(ent("SaaS::Document", f"{t}-{n}",
                                {"tenant": tu, "project": eref("SaaS::Project", f"{t}-{proj}"),
                                 "owner": eref(U, f"{t}-u{owner}"), "classification": cls},
                                [("SaaS::Project", f"{t}-{proj}")]))
        for n, amount, status in [("i1", 120000, "open"), ("i2", 750000, "open"),
                                  ("i3", 9900, "paid")]:
            entities.append(ent("SaaS::Invoice", f"{t}-{n}",
                                {"tenant": tu, "amountCents": amount, "status": status},
                                [(T, t)]))
    ctxs = [{"features": ["project-sharing"], "sourceApp": "web"},
            {"features": [], "sourceApp": "legacy"},
            {"features": ["beta"], "sourceApp": "mobile"}]
    actions = ["viewDocument", "editDocument", "deleteDocument", "viewProject", "manageProject",
               "viewInvoice", "payInvoice", "exportData"]
    contexts = [(f'SaaS::Action::"{a}"', c) for a in actions for c in ctxs]
    write("saas_tenants", SAAS_SCHEMA, SAAS_POLICIES, entities, contexts)


# ---------------------------------------------------------------------------
# doc_sharing

DRIVE_SCHEMA = """
// Google Drive style sharing: roles are action groups, and most policies are
// the expansion of template links (one per share).
namespace Drive {
  entity Team in [Team];
  entity User in [Team] { email: String, suspended: Bool };
  entity Folder in [Folder] { owner: User, locked: Bool };
  entity File in [Folder] {
    owner: User, locked: Bool, sizeBytes: Long, labels: Set<String>,
  };
  action Viewer, Commenter, Editor;
  action view in [Viewer, Commenter, Editor]
    appliesTo { principal: [User], resource: [File, Folder] };
  action comment in [Commenter, Editor]
    appliesTo { principal: [User], resource: [File] };
  action edit in [Editor]
    appliesTo { principal: [User], resource: [File] };
  action delete, share
    appliesTo { principal: [User], resource: [File, Folder] };
}
"""

DRIVE_BASE = """
@id("owner")
permit (principal, action, resource)
when { resource.owner == principal };

@id("it-admins")
permit (
  principal in Drive::Team::"it-admins",
  action in [Drive::Action::"view", Drive::Action::"delete"],
  resource
);

@id("suspended")
forbid (principal, action, resource)
when { principal.suspended };

@id("locked")
forbid (
  principal,
  action in [Drive::Action::"edit", Drive::Action::"delete", Drive::Action::"share"],
  resource
)
when { resource.locked }
unless { resource.owner == principal };

@id("confidential-no-reshare")
forbid (principal, action == Drive::Action::"share", resource is Drive::File)
when { resource.labels.contains("confidential") }
unless { resource.owner == principal };

@id("large-files-no-comments")
forbid (principal, action == Drive::Action::"comment", resource)
when { resource.sizeBytes > 104857600 };
"""


def doc_sharing():
    rnd = random.Random(7)
    entities = []
    teams = [("all", None), ("eng", "all"), ("eng-backend", "eng"), ("eng-frontend", "eng"),
             ("sales", "all"), ("it-admins", "all"), ("legal", "all"), ("design", "all")]
    for t, p in teams:
        entities.append(ent("Drive::Team", t, {}, [("Drive::Team", p)] if p else []))
    leaf = ["eng-backend", "eng-frontend", "sales", "legal", "design"]
    users = [f"u{i:02}" for i in range(1, 26)]
    for i, u in enumerate(users):
        ts = rnd.sample(leaf, 1 + (i % 3 == 0))
        if u == "u24":
            ts = ["it-admins"]
        entities.append(ent("Drive::User", u, {"email": f"{u}@example.com",
                                               "suspended": u == "u25"},
                            [("Drive::Team", t) for t in ts]))
    folders = []
    for r in range(1, 6):
        top = f"f{r}"
        folders.append(top)
        entities.append(ent("Drive::Folder", top, {"owner": eref("Drive::User", rnd.choice(users)),
                                                   "locked": False}))
        for s in range(1, 4):
            sub = f"f{r}.{s}"
            folders.append(sub)
            entities.append(ent("Drive::Folder", sub,
                                {"owner": eref("Drive::User", rnd.choice(users)),
                                 "locked": r == 5 and s == 3},
                                [("Drive::Folder", top)]))
    files = []
    labels = ["confidential", "draft", "finance", "public"]
    for i in range(1, 41):
        f = f"doc{i:02}"
        files.append(f)
        entities.append(ent("Drive::File", f,
                            {"owner": eref("Drive::User", rnd.choice(users)),
                             "locked": i % 10 == 0,
                             "sizeBytes": rnd.choice([2048, 1 << 20, 50 << 20, 200 << 20]),
                             "labels": sorted(rnd.sample(labels, rnd.randint(0, 2)))},
                            [("Drive::Folder", rnd.choice(folders))]))
    roles = ["Viewer", "Viewer", "Commenter", "Editor"]
    shares = []
    for n in range(1, N_SHARES + 1):
        role = rnd.choice(roles)
        k = rnd.random()
        if k < 0.6:
            p = f'principal == Drive::User::"{rnd.choice(users)}"'
            r = f'resource in Drive::Folder::"{rnd.choice(folders)}"'
        elif k < 0.85:
            p = f'principal == Drive::User::"{rnd.choice(users)}"'
            r = f'resource == Drive::File::"{rnd.choice(files)}"'
        else:
            p = f'principal in Drive::Team::"{rnd.choice([t for t, _ in teams])}"'
            r = f'resource in Drive::Folder::"{rnd.choice(folders)}"'
        shares.append(f'@id("share-{n:03}")\npermit ({p}, action in Drive::Action::"{role}", {r});')
    write("doc_sharing", DRIVE_SCHEMA, DRIVE_BASE + "\n" + "\n\n".join(shares), entities, [])


# ---------------------------------------------------------------------------
# bank_transfers

BANK_SCHEMA = """
// Retail banking: customers and employees act on accounts.
namespace Bank {
  entity Region;
  entity Branch in [Region] { country: String };
  entity Role;
  entity Employee in [Role, Branch] {
    homeBranch: Branch, level: Long, approvalLimit: decimal, certifications: Set<String>,
  } tags String;
  entity Customer { kycLevel: Long, riskRating: String, residency: String };
  entity Account in [Branch] {
    holder: Customer, jointHolders: Set<Customer>, currency: String, balance: decimal,
    frozen: Bool, kind: String,
  } tags String;
  type Session = { now: datetime, channel: String, mfa: Bool, sourceIp: ipaddr };
  type Transfer = {
    now: datetime, channel: String, mfa: Bool, sourceIp: ipaddr,
    amount: decimal, amountCents: Long, dailyTotalCents: Long, currency: String,
    destCountry: String, approvers: Set<Employee>,
  };
  action viewAccount
    appliesTo { principal: [Employee, Customer], resource: [Account], context: Session };
  action transfer
    appliesTo { principal: [Employee, Customer], resource: [Account], context: Transfer };
  action freezeAccount, closeAccount
    appliesTo {
      principal: [Employee], resource: [Account],
      context: { now: datetime, mfa: Bool, reason?: String },
    };
  action approveLoan
    appliesTo {
      principal: [Employee], resource: [Account],
      context: { now: datetime, mfa: Bool, amount: decimal },
    };
}
"""

BANK_POLICIES = """
@id("customer-view")
permit (principal is Bank::Customer, action == Bank::Action::"viewAccount", resource)
when { resource.holder == principal || resource.jointHolders.contains(principal) };

@id("customer-transfer")
permit (principal is Bank::Customer, action == Bank::Action::"transfer", resource)
when {
  (resource.holder == principal || resource.jointHolders.contains(principal)) &&
  context.currency == resource.currency &&
  context.amount.lessThanOrEqual(resource.balance) &&
  context.dailyTotalCents + context.amountCents <= 1000000
};

@id("teller-view")
permit (principal in Bank::Role::"teller", action == Bank::Action::"viewAccount", resource)
when { resource in principal.homeBranch };

@id("teller-transfer")
permit (principal in Bank::Role::"teller", action == Bank::Action::"transfer", resource)
when {
  resource in principal.homeBranch &&
  context.channel == "branch" &&
  context.amount.lessThanOrEqual(principal.approvalLimit)
};

@id("manager-transfer")
permit (principal in Bank::Role::"branch-manager", action == Bank::Action::"transfer", resource)
when {
  resource in principal.homeBranch &&
  !context.approvers.isEmpty() &&
  !context.approvers.contains(principal)
};

@id("manager-freeze-close")
permit (
  principal in Bank::Role::"branch-manager",
  action in [Bank::Action::"freezeAccount", Bank::Action::"closeAccount"],
  resource
)
when { resource in principal.homeBranch && context.mfa };

@id("fraud-team")
permit (
  principal in Bank::Role::"fraud",
  action in [Bank::Action::"viewAccount", Bank::Action::"freezeAccount"],
  resource
)
when {
  principal.hasTag("region") && resource.hasTag("region") &&
  principal.getTag("region") == resource.getTag("region")
};

@id("auditors")
permit (principal in Bank::Role::"auditor", action == Bank::Action::"viewAccount", resource);

@id("loan-officer")
permit (principal in Bank::Role::"loan-officer", action == Bank::Action::"approveLoan", resource)
when {
  resource.kind == "loan" &&
  principal.level >= 2 &&
  principal.certifications.contains("lending") &&
  context.amount.lessThanOrEqual(principal.approvalLimit)
};

@id("step-up-mfa")
forbid (principal, action == Bank::Action::"transfer", resource)
when { context.amount.greaterThan(decimal("10000.00")) }
unless { context.mfa };

@id("sanctions")
forbid (principal, action == Bank::Action::"transfer", resource)
when { ["KP", "IR", "SY", "CU"].contains(context.destCountry) };

@id("frozen")
forbid (principal, action == Bank::Action::"transfer", resource)
when { resource.frozen };

@id("legal-hold")
forbid (
  principal,
  action in [Bank::Action::"transfer", Bank::Action::"closeAccount"],
  resource
)
when { resource.hasTag("legal_hold") && resource.getTag("legal_hold") == "active" };

@id("kyc")
forbid (principal is Bank::Customer, action == Bank::Action::"transfer", resource)
when { principal.kycLevel < 2 && context.amountCents > 100000 };

@id("night-online-limit")
forbid (principal is Bank::Customer, action == Bank::Action::"transfer", resource)
when {
  context.channel == "online" && context.amountCents > 500000 &&
  context.now.toTime() < duration("6h")
};

@id("business-hours")
forbid (principal is Bank::Employee, action, resource)
unless { context.now.toTime() >= duration("7h") && context.now.toTime() < duration("20h") };

@id("corporate-network")
forbid (
  principal is Bank::Employee,
  action in [Bank::Action::"viewAccount", Bank::Action::"transfer"],
  resource
)
unless {
  context.sourceIp.isInRange(ip("10.0.0.0/8")) ||
  context.sourceIp.isInRange(ip("172.16.0.0/12"))
};

@id("close-empty-only")
forbid (principal, action == Bank::Action::"closeAccount", resource)
unless { resource.balance == decimal("0.0") };

@id("high-risk-loans")
forbid (principal, action == Bank::Action::"approveLoan", resource)
when { resource.holder.riskRating == "high" }
unless { principal.level >= 4 };
"""


def bank_transfers():
    entities = [ent("Bank::Region", r) for r in ["west", "east"]]
    branches = {"sf": "west", "la": "west", "ny": "east", "bos": "east"}
    for b, r in branches.items():
        entities.append(ent("Bank::Branch", b, {"country": "US"}, [("Bank::Region", r)]))
    entities += [ent("Bank::Role", r)
                 for r in ["teller", "branch-manager", "fraud", "loan-officer", "auditor"]]
    emps = [
        ("e01", "sf", ["teller"], 1, "2500.00", []),
        ("e02", "sf", ["branch-manager"], 3, "50000.00", ["lending"]),
        ("e03", "la", ["teller"], 1, "2500.00", []),
        ("e04", "la", ["loan-officer"], 2, "250000.00", ["lending"]),
        ("e05", "ny", ["teller"], 2, "5000.00", []),
        ("e06", "ny", ["branch-manager", "loan-officer"], 4, "1000000.00", ["lending", "aml"]),
        ("e07", "bos", ["fraud"], 3, "0.0", ["aml"]),
        ("e08", "sf", ["fraud"], 3, "0.0", ["aml"]),
        ("e09", "bos", ["auditor"], 2, "0.0", []),
        ("e10", "bos", ["loan-officer"], 1, "100000.00", []),
    ]
    for e, b, roles, lvl, lim, certs in emps:
        tags = {"region": branches[b]} if "fraud" in roles or e in ("e01", "e05") else {}
        entities.append(ent("Bank::Employee", e,
                            {"homeBranch": eref("Bank::Branch", b), "level": lvl,
                             "approvalLimit": dec(lim), "certifications": certs},
                            [("Bank::Role", r) for r in roles] + [("Bank::Branch", b)], tags))
    for i in range(1, 11):
        entities.append(ent("Bank::Customer", f"c{i:02}",
                            {"kycLevel": 1 + i % 3, "riskRating": ["low", "medium", "high"][i % 3],
                             "residency": "US" if i < 9 else "CA"}))
    bl = list(branches)
    for i in range(1, 17):
        b = bl[i % 4]
        tags = {"region": branches[b]}
        if i == 7:
            tags["legal_hold"] = "active"
        if i == 8:
            tags["legal_hold"] = "released"
        entities.append(ent("Bank::Account", f"a{i:02}",
                            {"holder": eref("Bank::Customer", f"c{1 + (i - 1) % 10:02}"),
                             "jointHolders": [eref("Bank::Customer", f"c{1 + i % 10:02}")]
                             if i % 4 == 0 else [],
                             "currency": "EUR" if i % 5 == 0 else "USD",
                             "balance": dec("0.0" if i == 12 else f"{i * 1375}.50"),
                             "frozen": i == 3,
                             "kind": "loan" if i % 6 == 0 else ("savings" if i % 2 else "checking")},
                            [("Bank::Branch", b)], tags))
    day, night = dt("2026-03-02T14:30:00Z"), dt("2026-03-02T03:10:00Z")
    sess = [
        {"now": day, "channel": "branch", "mfa": True, "sourceIp": ipa("10.12.0.4")},
        {"now": day, "channel": "online", "mfa": False, "sourceIp": ipa("198.51.100.20")},
        {"now": night, "channel": "online", "mfa": True, "sourceIp": ipa("172.20.1.1")},
    ]

    def tx(base, amount, cents, daily, cur="USD", dest="US", approvers=()):
        return dict(base, amount=dec(amount), amountCents=cents, dailyTotalCents=daily,
                    currency=cur, destCountry=dest,
                    approvers=[eref("Bank::Employee", a) for a in approvers])

    txs = [
        tx(sess[0], "1200.00", 120000, 0),
        tx(sess[1], "12000.00", 1200000, 0),
        tx(sess[2], "6000.00", 600000, 300000),
        tx(sess[0], "150.00", 15000, 990000, cur="EUR", approvers=["e01"]),
        tx(sess[0], "800.00", 80000, 0, dest="IR", approvers=["e05"]),
    ]
    adm = [{"now": day, "mfa": True, "reason": "customer request"},
           {"now": night, "mfa": False}]
    loans = [{"now": day, "mfa": True, "amount": dec("80000.00")},
             {"now": day, "mfa": True, "amount": dec("400000.00")}]
    A = 'Bank::Action::"{}"'
    contexts = [(A.format("viewAccount"), c) for c in sess]
    contexts += [(A.format("transfer"), c) for c in txs]
    contexts += [(A.format(a), c) for a in ["freezeAccount", "closeAccount"] for c in adm]
    contexts += [(A.format("approveLoan"), c) for c in loans]
    write("bank_transfers", BANK_SCHEMA, BANK_POLICIES, entities, contexts)


# ---------------------------------------------------------------------------
# clinical_records

HEALTH_SCHEMA = """
// Electronic health records: clinicians, patients and researchers read records.
namespace Health {
  entity Clinic { region: String };
  entity CareTeam;
  entity Role;
  entity Clinician in [CareTeam, Role] {
    clinic: Clinic, licenseActive: Bool, licenseExpires: datetime, specialty: String,
  };
  entity Patient in [Clinic] {
    careTeam: CareTeam, vip: Bool, consentResearch: Bool, age: Long,
    guardian?: Patient, primaryClinician?: Clinician,
  };
  entity Record in [Patient] {
    patient: Patient, author: Clinician, kind: String, sensitivity: Set<String>,
    createdAt: datetime,
  };
  entity Researcher { institution: String, irbApprovals: Set<String> };
  type Ctx = {
    now: datetime, onSite: Bool, emergency: Bool, justification?: String, studyId?: String,
  };
  action readRecord, writeRecord, amendRecord
    appliesTo { principal: [Clinician], resource: [Record], context: Ctx };
  action viewAsPatient
    appliesTo { principal: [Patient], resource: [Record], context: Ctx };
  action researchQuery
    appliesTo { principal: [Researcher], resource: [Record], context: Ctx };
}
"""

HEALTH_POLICIES = """
@id("care-team")
permit (
  principal,
  action in [Health::Action::"readRecord", Health::Action::"writeRecord"],
  resource
)
when { principal in resource.patient.careTeam && principal.licenseActive };

@id("primary-clinician")
permit (principal, action == Health::Action::"readRecord", resource)
when {
  resource.patient has primaryClinician && resource.patient.primaryClinician == principal
};

@id("break-glass")
permit (
  principal in Health::Role::"emergency-physician",
  action == Health::Action::"readRecord",
  resource
)
when {
  context.emergency && context.onSite &&
  context has justification && context.justification != ""
};

@id("amend-own-24h")
permit (principal, action == Health::Action::"amendRecord", resource)
when {
  resource.author == principal &&
  context.now < resource.createdAt.offset(duration("24h"))
};

@id("patient-own")
permit (principal, action == Health::Action::"viewAsPatient", resource)
when {
  resource.patient == principal ||
  (resource.patient has guardian && resource.patient.guardian == principal &&
   resource.patient.age < 18)
};

@id("research")
permit (principal, action == Health::Action::"researchQuery", resource)
when {
  resource.patient.consentResearch &&
  context has studyId && principal.irbApprovals.contains(context.studyId) &&
  resource.kind != "note"
};

@id("sensitive-categories")
forbid (principal, action == Health::Action::"readRecord", resource)
when { resource.sensitivity.containsAny(["psychotherapy", "substance-use", "hiv"]) }
unless { principal.specialty == "psychiatry" && principal in resource.patient.careTeam };

@id("vip-on-site")
forbid (
  principal,
  action in [Health::Action::"readRecord", Health::Action::"writeRecord"],
  resource
)
when { resource.patient.vip && !context.onSite };

@id("expired-license")
forbid (principal is Health::Clinician, action, resource)
when { context.now > principal.licenseExpires };

@id("write-own-clinic")
forbid (principal, action == Health::Action::"writeRecord", resource)
unless { resource in principal.clinic || context.emergency };

@id("patient-no-psychotherapy-notes")
forbid (principal, action == Health::Action::"viewAsPatient", resource)
when { resource.sensitivity.contains("psychotherapy") };

@id("research-adults-only")
forbid (principal, action == Health::Action::"researchQuery", resource)
when { resource.patient.age < 18 };

@id("research-retention")
forbid (principal, action == Health::Action::"researchQuery", resource)
when { context.now.durationSince(resource.createdAt) > duration("3650d") };

@id("research-sensitive")
forbid (principal, action == Health::Action::"researchQuery", resource)
when { !resource.sensitivity.isEmpty() };
"""


def clinical_records():
    H = "Health::"
    entities = [ent(H + "Clinic", c, {"region": r}) for c, r in [("north", "n"), ("south", "s")]]
    entities += [ent(H + "CareTeam", t) for t in ["cardio", "onc", "peds", "psych"]]
    entities += [ent(H + "Role", r) for r in ["emergency-physician", "nurse"]]
    clin = [
        ("d1", "north", ["cardio"], ["emergency-physician"], True, "2027-06-30", "cardiology"),
        ("d2", "north", ["onc"], [], True, "2027-01-31", "oncology"),
        ("d3", "south", ["peds"], ["nurse"], True, "2026-12-31", "pediatrics"),
        ("d4", "south", ["psych", "peds"], [], True, "2027-03-31", "psychiatry"),
        ("d5", "north", ["cardio"], ["nurse"], False, "2027-03-31", "cardiology"),
        ("d6", "south", ["onc"], ["emergency-physician"], True, "2026-01-31", "oncology"),
    ]
    for c, clinic, teams, roles, active, exp, spec in clin:
        entities.append(ent(H + "Clinician", c,
                            {"clinic": eref(H + "Clinic", clinic), "licenseActive": active,
                             "licenseExpires": dt(exp), "specialty": spec},
                            [(H + "CareTeam", t) for t in teams] + [(H + "Role", r) for r in roles]))
    pats = [
        ("p1", "north", "cardio", False, True, 64, None, "d1"),
        ("p2", "north", "onc", False, True, 41, None, None),
        ("p3", "south", "peds", False, False, 9, "p2", "d3"),
        ("p4", "south", "psych", False, True, 33, None, "d4"),
        ("p5", "north", "cardio", True, False, 58, None, "d1"),
        ("p6", "south", "onc", False, True, 72, None, None),
        ("p7", "south", "peds", False, True, 16, "p6", None),
        ("p8", "north", "onc", True, True, 47, None, "d2"),
    ]
    for p, clinic, team, vip, consent, age, guardian, primary in pats:
        a = {"careTeam": eref(H + "CareTeam", team), "vip": vip, "consentResearch": consent,
             "age": age}
        if guardian:
            a["guardian"] = eref(H + "Patient", guardian)
        if primary:
            a["primaryClinician"] = eref(H + "Clinician", primary)
        entities.append(ent(H + "Patient", p, a, [(H + "Clinic", clinic)]))
    kinds = ["lab", "note", "imaging", "rx"]
    sens = [[], [], ["genetic"], ["psychotherapy"], ["substance-use"], [], ["hiv"], []]
    authors = {"cardio": "d1", "onc": "d2", "peds": "d3", "psych": "d4"}
    for i in range(1, 21):
        p = pats[(i - 1) % 8]
        created = "2026-03-01T20:00:00Z" if i % 4 == 0 else (
            "2014-05-10T09:00:00Z" if i % 7 == 0 else "2025-11-20T09:00:00Z")
        entities.append(ent(H + "Record", f"r{i:02}",
                            {"patient": eref(H + "Patient", p[0]),
                             "author": eref(H + "Clinician", authors[p[2]]),
                             "kind": kinds[i % 4], "sensitivity": sens[i % 8],
                             "createdAt": dt(created)},
                            [(H + "Patient", p[0])]))
    entities.append(ent(H + "Researcher", "rs1",
                        {"institution": "univ", "irbApprovals": ["STUDY-1", "STUDY-7"]}))
    entities.append(ent(H + "Researcher", "rs2", {"institution": "pharma", "irbApprovals": []}))
    now = dt("2026-03-02T10:00:00Z")
    ctxs = [
        {"now": now, "onSite": True, "emergency": False},
        {"now": now, "onSite": True, "emergency": True, "justification": "trauma bay 2"},
        {"now": now, "onSite": False, "emergency": False},
        {"now": now, "onSite": False, "emergency": False, "studyId": "STUDY-1"},
    ]
    contexts = [(f'Health::Action::"{a}"', c)
                for a in ["readRecord", "writeRecord", "amendRecord", "viewAsPatient",
                          "researchQuery"]
                for c in ctxs]
    write("clinical_records", HEALTH_SCHEMA, HEALTH_POLICIES, entities, contexts)


# ---------------------------------------------------------------------------
# iot_fleet

IOT_SCHEMA = """
// An IoT fleet: devices, gateways, back-end services and operators.
namespace IoT {
  entity Fleet in [Fleet] { env: String };
  entity OpsTeam;
  entity Operator in [OpsTeam] { clearance: Long, onCall: Bool };
  entity Gateway in [Fleet] { fleet: Fleet, site: String, status: String };
  entity Device in [Fleet] {
    fleet: Fleet, model: String, firmwareVersion: Long, status: String,
    gateway?: Gateway, location: { site: String, zone: String },
  } tags String;
  entity Service { scopes: Set<String> };
  entity Topic in [Fleet] { pattern: String, retained: Bool, qos: Long };
  entity FirmwareImage { model: String, version: Long, signed: Bool, channel: String };
  type Ctx = { now: datetime, sourceIp: ipaddr, protocol: String };
  type FwCtx = { now: datetime, sourceIp: ipaddr, protocol: String, image: FirmwareImage };
  action publish
    appliesTo { principal: [Device, Gateway, Service], resource: [Topic], context: Ctx };
  action subscribe
    appliesTo { principal: [Device, Gateway, Service, Operator], resource: [Topic], context: Ctx };
  action readTelemetry
    appliesTo { principal: [Operator, Service], resource: [Device, Gateway, Fleet], context: Ctx };
  action sendCommand
    appliesTo { principal: [Operator, Service, Gateway], resource: [Device], context: Ctx };
  action updateFirmware
    appliesTo { principal: [Operator, Service], resource: [Device, Gateway], context: FwCtx };
  action provision, decommission
    appliesTo { principal: [Operator, Service], resource: [Device, Gateway], context: Ctx };
}
"""

IOT_POLICIES = """
@id("device-telemetry")
permit (principal is IoT::Device, action == IoT::Action::"publish", resource is IoT::Topic)
when {
  resource in principal.fleet &&
  (resource.pattern like "telemetry/*" || resource.pattern == "shadow/update")
};

@id("device-commands")
permit (principal is IoT::Device, action == IoT::Action::"subscribe", resource is IoT::Topic)
when { resource in principal.fleet && resource.pattern like "commands/*" };

@id("gateway-relay")
permit (
  principal is IoT::Gateway,
  action in [IoT::Action::"publish", IoT::Action::"subscribe"],
  resource
)
when { resource in principal.fleet && principal.status == "online" };

@id("gateway-commands")
permit (principal is IoT::Gateway, action == IoT::Action::"sendCommand", resource)
when { resource has gateway && resource.gateway == principal };

@id("service-mqtt")
permit (
  principal is IoT::Service,
  action in [IoT::Action::"publish", IoT::Action::"subscribe"],
  resource
)
when { principal.scopes.contains("mqtt") };

@id("service-telemetry")
permit (principal is IoT::Service, action == IoT::Action::"readTelemetry", resource)
when { principal.scopes.contains("telemetry:read") };

@id("service-commands")
permit (principal is IoT::Service, action == IoT::Action::"sendCommand", resource)
when { principal.scopes.contains("commands") && resource.status == "active" };

@id("service-ota")
permit (principal is IoT::Service, action == IoT::Action::"updateFirmware", resource is IoT::Device)
when {
  principal.scopes.contains("ota") &&
  context.image.signed && context.image.channel == "stable" &&
  context.image.model == resource.model &&
  context.image.version > resource.firmwareVersion
};

@id("service-provisioning")
permit (
  principal is IoT::Service,
  action == IoT::Action::"provision",
  resource
)
when { principal.scopes.contains("provision") };

@id("field-ops")
permit (
  principal in IoT::OpsTeam::"field-ops",
  action in [IoT::Action::"readTelemetry", IoT::Action::"sendCommand"],
  resource
)
when { principal.clearance >= 2 };

@id("noc")
permit (principal in IoT::OpsTeam::"noc", action == IoT::Action::"readTelemetry", resource);

@id("operator-alerts")
permit (principal is IoT::Operator, action == IoT::Action::"subscribe", resource)
when { resource.pattern like "alerts/*" };

@id("firmware-devices")
permit (
  principal in IoT::OpsTeam::"firmware",
  action == IoT::Action::"updateFirmware",
  resource is IoT::Device
)
when {
  context.image.signed && context.image.model == resource.model &&
  context.image.version > resource.firmwareVersion
};

@id("firmware-gateways")
permit (
  principal in IoT::OpsTeam::"firmware",
  action == IoT::Action::"updateFirmware",
  resource is IoT::Gateway
)
when { context.image.signed && context.image.model == "gateway" };

@id("provisioning-team")
permit (
  principal in IoT::OpsTeam::"provisioning",
  action in [IoT::Action::"provision", IoT::Action::"decommission"],
  resource
);

@id("no-insecure-transport")
forbid (principal, action, resource)
when { context.protocol == "mqtt-insecure" };

@id("inactive-devices")
forbid (principal is IoT::Device, action, resource)
when { principal.status != "active" };

@id("gateway-network")
forbid (principal is IoT::Gateway, action, resource)
unless { context.sourceIp.isInRange(ip("10.20.0.0/16")) };

@id("maintenance-lock")
forbid (
  principal,
  action in [IoT::Action::"sendCommand", IoT::Action::"updateFirmware"],
  resource is IoT::Device
)
when { resource.hasTag("maintenance-lock") };

@id("decommission-active")
forbid (principal, action == IoT::Action::"decommission", resource is IoT::Device)
when { resource.status == "active" }
unless { principal is IoT::Operator && principal.clearance >= 3 };

@id("operator-hours")
forbid (principal is IoT::Operator, action == IoT::Action::"sendCommand", resource)
unless {
  principal.onCall ||
  (context.now.toTime() >= duration("8h") && context.now.toTime() <= duration("18h"))
};

@id("retained-high-qos")
forbid (principal, action == IoT::Action::"publish", resource)
when { resource.retained && resource.qos > 1 }
unless { principal is IoT::Service };

@id("prod-beta-firmware")
forbid (principal, action == IoT::Action::"updateFirmware", resource is IoT::Device)
when { context.image.channel == "beta" && resource.fleet.env == "prod" };
"""


def iot_fleet():
    I = "IoT::"
    entities = [ent(I + "Fleet", "root", {"env": "prod"}),
                ent(I + "Fleet", "west", {"env": "prod"}, [(I + "Fleet", "root")]),
                ent(I + "Fleet", "east", {"env": "prod"}, [(I + "Fleet", "root")]),
                ent(I + "Fleet", "lab", {"env": "dev"})]
    entities += [ent(I + "OpsTeam", t) for t in ["field-ops", "noc", "firmware", "provisioning"]]
    for o, teams, cl, oncall in [("op1", ["field-ops"], 2, False), ("op2", ["noc"], 1, True),
                                 ("op3", ["firmware", "field-ops"], 3, False),
                                 ("op4", ["provisioning"], 3, True), ("op5", [], 1, False)]:
        entities.append(ent(I + "Operator", o, {"clearance": cl, "onCall": oncall},
                            [(I + "OpsTeam", t) for t in teams]))
    gws = [("gw-w1", "west", "online"), ("gw-e1", "east", "online"), ("gw-l1", "lab", "offline")]
    for g, f, st in gws:
        entities.append(ent(I + "Gateway", g, {"fleet": eref(I + "Fleet", f), "site": g[3:],
                                               "status": st}, [(I + "Fleet", f)]))
    models = ["thermo-x1", "cam-z2"]
    for i in range(1, 16):
        f, gw = [("west", "gw-w1"), ("east", "gw-e1"), ("lab", "gw-l1")][i % 3]
        a = {"fleet": eref(I + "Fleet", f), "model": models[i % 2],
             "firmwareVersion": 10 + i % 4,
             "status": "retired" if i == 13 else ("active" if i % 5 else "provisioning"),
             "location": {"site": f, "zone": f"z{i % 4}"}}
        if i % 4:
            a["gateway"] = eref(I + "Gateway", gw)
        tags = {"maintenance-lock": "ticket-42"} if i == 6 else {}
        entities.append(ent(I + "Device", f"dev{i:02}", a, [(I + "Fleet", f)], tags))
    for s, scopes in [("ingest", ["mqtt", "telemetry:read"]),
                      ("ota", ["ota", "telemetry:read"]),
                      ("control", ["commands", "provision"])]:
        entities.append(ent(I + "Service", s, {"scopes": scopes}))
    for t, f, pat, ret, qos in [
        ("t-tel-w", "west", "telemetry/west", False, 0),
        ("t-cmd-w", "west", "commands/west", False, 1),
        ("t-cfg-w", "west", "config/west", True, 2),
        ("t-tel-e", "east", "telemetry/east", False, 0),
        ("t-cmd-e", "east", "commands/east", False, 1),
        ("t-shadow-e", "east", "shadow/update", True, 1),
        ("t-alerts", "root", "alerts/all", True, 1),
        ("t-debug", "lab", "lab/debug", False, 0),
    ]:
        entities.append(ent(I + "Topic", t, {"pattern": pat, "retained": ret, "qos": qos},
                            [(I + "Fleet", f)]))
    for fw, model, ver, signed, ch in [("fw-thermo-12", "thermo-x1", 12, True, "stable"),
                                       ("fw-thermo-14b", "thermo-x1", 14, True, "beta"),
                                       ("fw-cam-13u", "cam-z2", 13, False, "stable"),
                                       ("fw-gw-3", "gateway", 3, True, "stable")]:
        entities.append(ent(I + "FirmwareImage", fw,
                            {"model": model, "version": ver, "signed": signed, "channel": ch}))
    day, night = dt("2026-03-02T11:00:00Z"), dt("2026-03-02T23:30:00Z")
    base = [{"now": day, "sourceIp": ipa("10.20.3.4"), "protocol": "mqtts"},
            {"now": night, "sourceIp": ipa("10.20.3.4"), "protocol": "mqtts"},
            {"now": day, "sourceIp": ipa("198.51.100.3"), "protocol": "mqtt-insecure"}]
    A = 'IoT::Action::"{}"'
    contexts = [(A.format(a), c)
                for a in ["publish", "subscribe", "readTelemetry", "sendCommand", "provision",
                          "decommission"]
                for c in base]
    contexts += [(A.format("updateFirmware"), dict(base[0], image=eref(I + "FirmwareImage", fw)))
                 for fw in ["fw-thermo-12", "fw-thermo-14b", "fw-cam-13u", "fw-gw-3"]]
    write("iot_fleet", IOT_SCHEMA, IOT_POLICIES, entities, contexts)


# ---------------------------------------------------------------------------
# guard_*: a safe prefix, then an entity read (`docs/COMPILER_PASSES.md` §3)

GUARD_SCHEMA = """
// Users in teams, documents with an owner, a classification and tags. The request context
// has the address, a flag, a region and an hour: the cheap checks that cannot fail.
entity Team;
entity User in [Team] { role?: String, clearance: Long, team: Team };
entity Doc { owner: User, classification: { level: Long }, tags: Set<String> };
action view appliesTo {
  principal: [User], resource: [Doc],
  context: { sourceIp: ipaddr, mfa: Bool, region: String, hour: Long },
};
"""

GUARD_N = 20


def guard_entities():
    entities = [ent("Team", f"t{k}") for k in range(4)]
    roles = ["r0", "r1", "r2", "r3", None, "r5", "r6", "r7"]
    for u in range(8):
        a = {"clearance": 1 + u % 5, "team": eref("Team", f"t{u % 4}")}
        if roles[u] is not None:
            a["role"] = roles[u]
        entities.append(ent("User", f"u{u}", a, [("Team", f"t{u % 4}")]))
    for d in range(6):
        entities.append(ent("Doc", f"d{d}",
                            {"owner": eref("User", f"u{(3 * d) % 8}"),
                             "classification": {"level": 1 + d % 5},
                             "tags": ["public"] if d % 3 == 0 else []}))
    return entities


def guard_contexts():
    ips = ["10.0.1.1", "10.3.1.1", "10.7.1.1", "10.11.1.1", "10.15.1.1", "198.51.100.9"]
    out = []
    for k in range(6):
        out.append(('Action::"view"',
                    {"sourceIp": ipa(ips[k]), "mfa": k != 5, "region": f"r{k}",
                     "hour": [9, 12, 15, 17, 20, 23][k]}))
    return out


def guard_fixture(name, policy):
    """`policy(i)`: the text of the i-th permit."""
    text = "\n".join(policy(i) for i in range(GUARD_N))
    write(name, GUARD_SCHEMA, text, guard_entities(), guard_contexts())


def guard_shapes():
    V = 'action == Action::"view"'
    guard_fixture("guard_has_role", lambda i: (
        f'permit (principal, {V}, resource) when {{ principal has role && '
        f'principal.role == "r{i}" && resource.owner == principal }};'))
    guard_fixture("guard_ip_range", lambda i: (
        f'permit (principal, {V}, resource) when {{ '
        f'context.sourceIp.isInRange(ip("10.{i}.0.0/16")) && '
        f'resource.classification.level <= principal.clearance }};'))
    guard_fixture("guard_flag_true", lambda i: (
        f'permit (principal, {V}, resource) when {{ context.mfa && '
        f'resource.owner == principal && resource.classification.level >= {i % 6} }};'))
    guard_fixture("guard_flag_false", lambda i: (
        f'permit (principal, {V}, resource) when {{ context.region == "r{i}" && '
        f'resource.owner == principal }};'))
    guard_fixture("guard_middle", lambda i: (
        f'permit (principal, {V}, resource) when {{ context.region == "r{i}" && '
        f'resource.owner == principal && resource.classification.level >= {i % 6} }};'))
    guard_fixture("guard_three", lambda i: (
        f'permit (principal, {V}, resource) when {{ context.mfa && '
        f'context.hour < {8 + i % 12} && context.region == "r{i % 8}" && '
        f'resource.owner == principal }};'))
    guard_fixture("guard_scope_in", lambda i: (
        f'permit (principal in Team::"t{i % 4}", {V}, resource is Doc) when {{ '
        f'resource.owner == principal && resource.classification.level >= {i % 5} }};'))
    guard_fixture("guard_or_reads", lambda i: (
        f'permit (principal, {V}, resource) when {{ '
        f'resource.tags.contains("t{i}") || principal in resource.owner.team }};'))


if __name__ == "__main__":
    verified_access()
    k8s_authz()
    saas_tenants()
    doc_sharing()
    bank_transfers()
    clinical_records()
    iot_fleet()
    guard_shapes()
