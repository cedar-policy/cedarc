// Owners can view and edit their photos.
@id("owner-access")
permit (principal, action in [Action::"view", Action::"edit"], resource)
when { resource.owner == principal };

// Friends can view the public photos of the vacation album and its sub-albums.
@id("friends-view-vacation")
permit (principal in Group::"friends", action == Action::"view", resource in Album::"vacation")
when { !resource.private };

// Senior staff can view photos tagged "work".
@id("senior-view-work")
permit (principal, action == Action::"view", resource)
when { principal.jobLevel >= 5 && resource.tags.contains("work") };

// Nothing without authentication.
@id("require-auth")
forbid (principal, action, resource)
unless { context.authenticated };

// Edits only from the internal network.
@id("internal-edit-only")
forbid (principal, action == Action::"edit", resource)
unless { context.source_ip.isInRange(ip("10.0.0.0/8")) };

// Shared photos: each link names one user and one photo.
@id("shared-view")
permit (principal == ?principal, action == Action::"view", resource == ?resource);
