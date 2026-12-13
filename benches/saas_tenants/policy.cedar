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
