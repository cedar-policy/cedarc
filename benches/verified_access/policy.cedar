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
