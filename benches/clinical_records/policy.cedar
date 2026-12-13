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
