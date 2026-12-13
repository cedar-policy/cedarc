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
