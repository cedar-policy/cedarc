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
