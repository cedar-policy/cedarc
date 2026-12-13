permit (principal, action == App::Action::"read", resource) when { resource.owner == principal };
permit (principal in App::Group::"admins", action, resource);
forbid (principal == App::User::"mallory", action, resource);
permit (principal is App::User in App::Group::"g1", action in [App::Action::"read", App::Action::"write"], resource is App::Doc);
forbid (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.age < 18 && resource.labels.contains("adult") };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { resource.readers.contains(principal) || principal in resource.readers };
permit (principal, action == App::Action::"read", resource) when { principal.name like "a*e" };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.req.containsAll(resource.labels) && !resource.labels.isEmpty() };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.req.containsAny(["x", "y"]) };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal has manager && principal.manager.name == "boss" };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.profile has nick && principal.profile.nick == context.rec.b };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal has profile.nick };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.score.greaterThan(decimal("1.5")) && principal.score.lessThanOrEqual(decimal("100.0")) };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { decimal("1.0").lessThan(principal.score) && principal.score.greaterThanOrEqual(decimal("-1.25")) };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.ip.isInRange(ip("10.0.0.0/8")) || context.src.isLoopback() || context.src.isMulticast() || context.src.isIpv6() };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.src.isIpv4() && context.src.isInRange(ip("192.168.0.0/16")) && ip("192.168.1.1") == context.src };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.now > principal.joined.offset(principal.ttl) && context.now.toDate() == datetime("2024-01-01") };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.now.durationSince(principal.joined).toDays() > 30 && context.now.toTime().toHours() < 12 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.now.toTime().toMinutes() > 30 && principal.ttl.toSeconds() > 60 && principal.ttl.toMilliseconds() < 100000000 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.now < datetime("2025-01-01T00:00:00Z") && duration("1h") < principal.ttl };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.hasTag("role") && principal.getTag("role") == "editor" };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.age + 1 > 0 && principal.age * 3 != 7 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { -principal.age < 0 && principal.age - 100 < 0 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { {a: principal.age, b: "x"} == {b: "x", a: 30} };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { [principal.age, 1, 1, principal.age] == [1, 30] };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { if principal.age > 20 then resource.size > 10 else resource.size < 5 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { resource.meta.nested.x == 3 && resource.meta.kind != "secret" };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context.rec == {a: 1, b: "q"} };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { context has opt && context.opt like "*z*" };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.profile.flags.contains(context.n) };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { [principal, resource.owner].contains(principal) && resource.owner in App::Group::"g1" };
permit (principal, action == App::Action::"list", resource)
  when { principal is App::Group || resource in principal };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.tags_ == ["a", "b"] };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { resource.owner has manager && resource.owner.manager.age > 1 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.age >= 21 && principal.age <= 65 && principal.age != 40 };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { {x: [{level: 1, flags: [2, 3]}]}.x.contains({flags: [3, 2], level: principal.profile.level}) };
permit (principal, action in [App::Action::"read", App::Action::"write"], resource)
  when { principal.name == "bob" || (principal.age > 100 && !(resource.size == 20)) };
