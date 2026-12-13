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
