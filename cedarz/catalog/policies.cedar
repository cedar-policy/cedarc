// The policy set of the cedarz example catalog (cedarz/tests/catalog.rs).
// Each policy has an @id, which names its result slot in the full program.
// The comment above each policy lists what it exercises.

// action set in the scope, `==` on entities, attribute read
@id("owner")
permit (principal, action in [Action::"view", Action::"edit"], resource is Doc)
when { resource.owner == principal };

// `in` on the hierarchy (scope), `!=`
@id("staff-view")
permit (principal in Group::"staff", action == Action::"view", resource)
when { resource.classification != "secret" };

// `contains` on a set of entities
@id("reader")
permit (principal, action == Action::"view", resource)
when { resource.readers.contains(principal) };

// `>=` (flipped `<=`), `containsAny` on a set built at run time (`mkSet`)
@id("adult-editor")
permit (principal, action == Action::"edit", resource)
when { principal.age >= 18 && principal.roles.containsAny([principal.name, "editor"]) };

// `containsAll`, `-`, `>` (flipped `<`), `if then else`
@id("mfa-delete")
permit (principal, action == Action::"delete", resource)
when {
  principal.roles.containsAll(["admin"]) &&
  (if context.mfa then principal.level - 1 > 0 else principal.level > 4)
};

// `has` on an optional attribute, `==` on read entities
@id("manager")
permit (principal, action == Action::"view", resource)
when { principal has manager && resource.owner == principal.manager };

// `has` on a path (`hasAttrs`), nested attribute read
@id("paris")
permit (principal, action == Action::"view", resource)
when { principal has address.zip && principal.address.city == "Paris" };

// `hasTag`, `getTag`
@id("project")
permit (principal, action == Action::"edit", resource)
when { principal.hasTag("project") && principal.getTag("project") == resource.classification };

// `offset`, datetime comparison, `toHours`, `toMinutes`, `toSeconds`
@id("not-expired")
forbid (principal, action == Action::"edit", resource)
unless {
  resource.created.offset(resource.ttl) > context.now &&
  resource.ttl.toHours() >= 1 && resource.ttl.toMinutes() < 1000000 && resource.ttl.toSeconds() > 0
};

// `durationSince`, `toDays`, `toTime`, duration comparison, `toDate`
@id("office-hours")
forbid (principal, action == Action::"delete", resource)
when {
  context.now.durationSince(resource.created).toDays() < 7 ||
  context.now.toTime() < duration("9h") ||
  context.now.toDate() == datetime("2026-12-25")
};

// `lessThan`, `greaterThanOrEqual`, `lessThanOrEqual`, `greaterThan` on decimals
@id("budget")
permit (principal, action == Action::"view", resource)
when {
  resource.price.lessThan(decimal("10.00")) ||
  (context.amount.greaterThanOrEqual(resource.price) &&
   context.amount.lessThanOrEqual(decimal("1000.00")) &&
   context.amount.greaterThan(decimal("0.00")))
};

// `isInRange`, `isLoopback`, `isMulticast`, `isIpv4`, `isIpv6`
@id("intranet")
permit (principal, action == Action::"connect", resource is Host)
when {
  context.src_ip.isInRange(ip("10.0.0.0/8")) && !context.src_ip.isLoopback() &&
  !resource.addr.isMulticast() && (resource.addr.isIpv4() || resource.addr.isIpv6())
};

// `like`
@id("no-guests")
forbid (principal, action, resource)
when { principal.name like "guest-*" };

// optional context field, record built at run time (`mkRecord`), `*`, `+`
@id("linux")
permit (principal, action == Action::"connect", resource)
when {
  context has device &&
  context.device == { os: "linux", version: principal.level } &&
  context.device.version * 2 + 1 > 7
};

// `isEmpty`, `contains` on strings, unary `-`
@id("blocked")
forbid (principal, action, resource)
when { !context.labels.isEmpty() && context.labels.contains("blocked") || -context.tries < -3 };

// overflow (`*`): an error for 10 tries or more
@id("risk")
forbid (principal, action, resource)
when { context.tries * 1000000000000000000 > 5000000000000000000 };

// `is` with `in` in the scope, `in` on a set of entities
@id("admins")
permit (principal is User in Group::"admins", action, resource)
when { principal in [Group::"staff", Group::"admins"] && resource is Doc };
