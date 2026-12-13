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

@id("share-001")
permit (principal == Drive::User::"u23", action in Drive::Action::"Editor", resource in Drive::Folder::"f5.3");

@id("share-002")
permit (principal == Drive::User::"u24", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.3");

@id("share-003")
permit (principal == Drive::User::"u04", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.3");

@id("share-004")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.3");

@id("share-005")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.3");

@id("share-006")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource == Drive::File::"doc25");

@id("share-007")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-008")
permit (principal == Drive::User::"u24", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4");

@id("share-009")
permit (principal == Drive::User::"u03", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.1");

@id("share-010")
permit (principal in Drive::Team::"all", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-011")
permit (principal == Drive::User::"u05", action in Drive::Action::"Editor", resource == Drive::File::"doc40");

@id("share-012")
permit (principal == Drive::User::"u12", action in Drive::Action::"Editor", resource == Drive::File::"doc10");

@id("share-013")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-014")
permit (principal == Drive::User::"u07", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-015")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-016")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource == Drive::File::"doc17");

@id("share-017")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource == Drive::File::"doc23");

@id("share-018")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource == Drive::File::"doc27");

@id("share-019")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-020")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.3");

@id("share-021")
permit (principal == Drive::User::"u05", action in Drive::Action::"Viewer", resource == Drive::File::"doc12");

@id("share-022")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-023")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-024")
permit (principal == Drive::User::"u04", action in Drive::Action::"Editor", resource == Drive::File::"doc36");

@id("share-025")
permit (principal == Drive::User::"u09", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-026")
permit (principal == Drive::User::"u18", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1");

@id("share-027")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-028")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource == Drive::File::"doc33");

@id("share-029")
permit (principal == Drive::User::"u08", action in Drive::Action::"Editor", resource in Drive::Folder::"f5");

@id("share-030")
permit (principal in Drive::Team::"eng-frontend", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.2");

@id("share-031")
permit (principal == Drive::User::"u13", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-032")
permit (principal == Drive::User::"u08", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.1");

@id("share-033")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-034")
permit (principal in Drive::Team::"it-admins", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-035")
permit (principal in Drive::Team::"design", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.3");

@id("share-036")
permit (principal == Drive::User::"u16", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.1");

@id("share-037")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-038")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.3");

@id("share-039")
permit (principal == Drive::User::"u12", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1");

@id("share-040")
permit (principal == Drive::User::"u15", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1");

@id("share-041")
permit (principal == Drive::User::"u20", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.1");

@id("share-042")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-043")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.1");

@id("share-044")
permit (principal == Drive::User::"u14", action in Drive::Action::"Commenter", resource == Drive::File::"doc17");

@id("share-045")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource in Drive::Folder::"f5.2");

@id("share-046")
permit (principal == Drive::User::"u03", action in Drive::Action::"Editor", resource == Drive::File::"doc18");

@id("share-047")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource == Drive::File::"doc28");

@id("share-048")
permit (principal == Drive::User::"u01", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-049")
permit (principal == Drive::User::"u08", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.2");

@id("share-050")
permit (principal in Drive::Team::"design", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1");

@id("share-051")
permit (principal in Drive::Team::"legal", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-052")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-053")
permit (principal in Drive::Team::"sales", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-054")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-055")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.1");

@id("share-056")
permit (principal == Drive::User::"u01", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-057")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-058")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-059")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource == Drive::File::"doc28");

@id("share-060")
permit (principal == Drive::User::"u13", action in Drive::Action::"Editor", resource in Drive::Folder::"f5");

@id("share-061")
permit (principal == Drive::User::"u08", action in Drive::Action::"Commenter", resource == Drive::File::"doc22");

@id("share-062")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource == Drive::File::"doc09");

@id("share-063")
permit (principal in Drive::Team::"all", action in Drive::Action::"Editor", resource in Drive::Folder::"f2");

@id("share-064")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-065")
permit (principal == Drive::User::"u03", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-066")
permit (principal == Drive::User::"u23", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.1");

@id("share-067")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-068")
permit (principal == Drive::User::"u12", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.2");

@id("share-069")
permit (principal == Drive::User::"u10", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.2");

@id("share-070")
permit (principal == Drive::User::"u11", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4");

@id("share-071")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-072")
permit (principal == Drive::User::"u01", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-073")
permit (principal == Drive::User::"u05", action in Drive::Action::"Commenter", resource == Drive::File::"doc26");

@id("share-074")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-075")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-076")
permit (principal == Drive::User::"u24", action in Drive::Action::"Editor", resource == Drive::File::"doc32");

@id("share-077")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-078")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource == Drive::File::"doc33");

@id("share-079")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource == Drive::File::"doc09");

@id("share-080")
permit (principal == Drive::User::"u19", action in Drive::Action::"Viewer", resource == Drive::File::"doc15");

@id("share-081")
permit (principal == Drive::User::"u05", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.3");

@id("share-082")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.1");

@id("share-083")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource == Drive::File::"doc35");

@id("share-084")
permit (principal == Drive::User::"u01", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-085")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource == Drive::File::"doc35");

@id("share-086")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource == Drive::File::"doc31");

@id("share-087")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource == Drive::File::"doc16");

@id("share-088")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-089")
permit (principal == Drive::User::"u03", action in Drive::Action::"Editor", resource == Drive::File::"doc31");

@id("share-090")
permit (principal == Drive::User::"u20", action in Drive::Action::"Commenter", resource == Drive::File::"doc13");

@id("share-091")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-092")
permit (principal == Drive::User::"u05", action in Drive::Action::"Commenter", resource == Drive::File::"doc01");

@id("share-093")
permit (principal == Drive::User::"u09", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.3");

@id("share-094")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource == Drive::File::"doc34");

@id("share-095")
permit (principal == Drive::User::"u15", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.3");

@id("share-096")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.3");

@id("share-097")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-098")
permit (principal in Drive::Team::"legal", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.2");

@id("share-099")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-100")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.3");

@id("share-101")
permit (principal in Drive::Team::"it-admins", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.3");

@id("share-102")
permit (principal in Drive::Team::"design", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-103")
permit (principal == Drive::User::"u16", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-104")
permit (principal == Drive::User::"u05", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.1");

@id("share-105")
permit (principal == Drive::User::"u04", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.2");

@id("share-106")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-107")
permit (principal in Drive::Team::"eng-frontend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1");

@id("share-108")
permit (principal == Drive::User::"u03", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4");

@id("share-109")
permit (principal in Drive::Team::"eng", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.3");

@id("share-110")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource == Drive::File::"doc18");

@id("share-111")
permit (principal == Drive::User::"u22", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-112")
permit (principal == Drive::User::"u09", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-113")
permit (principal == Drive::User::"u12", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.1");

@id("share-114")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource == Drive::File::"doc26");

@id("share-115")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource == Drive::File::"doc27");

@id("share-116")
permit (principal == Drive::User::"u05", action in Drive::Action::"Editor", resource == Drive::File::"doc19");

@id("share-117")
permit (principal == Drive::User::"u18", action in Drive::Action::"Editor", resource in Drive::Folder::"f2");

@id("share-118")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-119")
permit (principal == Drive::User::"u24", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-120")
permit (principal == Drive::User::"u10", action in Drive::Action::"Editor", resource == Drive::File::"doc31");

@id("share-121")
permit (principal == Drive::User::"u21", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.1");

@id("share-122")
permit (principal == Drive::User::"u16", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.1");

@id("share-123")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-124")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.3");

@id("share-125")
permit (principal == Drive::User::"u18", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-126")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.2");

@id("share-127")
permit (principal in Drive::Team::"legal", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-128")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource == Drive::File::"doc25");

@id("share-129")
permit (principal == Drive::User::"u02", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.3");

@id("share-130")
permit (principal == Drive::User::"u12", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2");

@id("share-131")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-132")
permit (principal == Drive::User::"u14", action in Drive::Action::"Editor", resource == Drive::File::"doc20");

@id("share-133")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.3");

@id("share-134")
permit (principal == Drive::User::"u13", action in Drive::Action::"Editor", resource in Drive::Folder::"f5");

@id("share-135")
permit (principal in Drive::Team::"eng-frontend", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.3");

@id("share-136")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-137")
permit (principal == Drive::User::"u25", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.1");

@id("share-138")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource == Drive::File::"doc37");

@id("share-139")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource == Drive::File::"doc09");

@id("share-140")
permit (principal == Drive::User::"u14", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.3");

@id("share-141")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.2");

@id("share-142")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.3");

@id("share-143")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-144")
permit (principal in Drive::Team::"eng-frontend", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.3");

@id("share-145")
permit (principal == Drive::User::"u01", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-146")
permit (principal == Drive::User::"u07", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.3");

@id("share-147")
permit (principal == Drive::User::"u08", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.1");

@id("share-148")
permit (principal == Drive::User::"u02", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.2");

@id("share-149")
permit (principal == Drive::User::"u13", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.2");

@id("share-150")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource == Drive::File::"doc33");

@id("share-151")
permit (principal == Drive::User::"u07", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-152")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-153")
permit (principal == Drive::User::"u20", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.3");

@id("share-154")
permit (principal in Drive::Team::"design", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-155")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-156")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-157")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.1");

@id("share-158")
permit (principal == Drive::User::"u23", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.2");

@id("share-159")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.2");

@id("share-160")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-161")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-162")
permit (principal in Drive::Team::"design", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.1");

@id("share-163")
permit (principal == Drive::User::"u09", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-164")
permit (principal == Drive::User::"u04", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.1");

@id("share-165")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-166")
permit (principal == Drive::User::"u23", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.3");

@id("share-167")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-168")
permit (principal == Drive::User::"u16", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1");

@id("share-169")
permit (principal == Drive::User::"u21", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-170")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-171")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-172")
permit (principal == Drive::User::"u11", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.3");

@id("share-173")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.2");

@id("share-174")
permit (principal == Drive::User::"u24", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.3");

@id("share-175")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-176")
permit (principal == Drive::User::"u15", action in Drive::Action::"Editor", resource == Drive::File::"doc25");

@id("share-177")
permit (principal in Drive::Team::"design", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2");

@id("share-178")
permit (principal == Drive::User::"u24", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.1");

@id("share-179")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource == Drive::File::"doc21");

@id("share-180")
permit (principal == Drive::User::"u20", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.2");

@id("share-181")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-182")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.3");

@id("share-183")
permit (principal == Drive::User::"u14", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.3");

@id("share-184")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-185")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-186")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-187")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource == Drive::File::"doc08");

@id("share-188")
permit (principal == Drive::User::"u19", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-189")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.2");

@id("share-190")
permit (principal == Drive::User::"u08", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.3");

@id("share-191")
permit (principal == Drive::User::"u19", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-192")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.3");

@id("share-193")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource == Drive::File::"doc30");

@id("share-194")
permit (principal == Drive::User::"u16", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-195")
permit (principal in Drive::Team::"all", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.1");

@id("share-196")
permit (principal == Drive::User::"u07", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.3");

@id("share-197")
permit (principal in Drive::Team::"it-admins", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-198")
permit (principal == Drive::User::"u09", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1");

@id("share-199")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource == Drive::File::"doc40");

@id("share-200")
permit (principal == Drive::User::"u12", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.2");

@id("share-201")
permit (principal == Drive::User::"u09", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-202")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource == Drive::File::"doc27");

@id("share-203")
permit (principal == Drive::User::"u10", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.2");

@id("share-204")
permit (principal == Drive::User::"u16", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.1");

@id("share-205")
permit (principal == Drive::User::"u04", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-206")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource == Drive::File::"doc11");

@id("share-207")
permit (principal == Drive::User::"u14", action in Drive::Action::"Editor", resource == Drive::File::"doc19");

@id("share-208")
permit (principal == Drive::User::"u02", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.1");

@id("share-209")
permit (principal == Drive::User::"u01", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.3");

@id("share-210")
permit (principal == Drive::User::"u13", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-211")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-212")
permit (principal == Drive::User::"u13", action in Drive::Action::"Viewer", resource == Drive::File::"doc37");

@id("share-213")
permit (principal == Drive::User::"u06", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2");

@id("share-214")
permit (principal == Drive::User::"u05", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-215")
permit (principal == Drive::User::"u12", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-216")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.1");

@id("share-217")
permit (principal in Drive::Team::"eng", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-218")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource == Drive::File::"doc20");

@id("share-219")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource == Drive::File::"doc31");

@id("share-220")
permit (principal == Drive::User::"u21", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4");

@id("share-221")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-222")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource == Drive::File::"doc31");

@id("share-223")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-224")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-225")
permit (principal in Drive::Team::"eng-frontend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-226")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource == Drive::File::"doc08");

@id("share-227")
permit (principal == Drive::User::"u18", action in Drive::Action::"Editor", resource in Drive::Folder::"f3.1");

@id("share-228")
permit (principal == Drive::User::"u08", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.1");

@id("share-229")
permit (principal == Drive::User::"u15", action in Drive::Action::"Editor", resource == Drive::File::"doc33");

@id("share-230")
permit (principal == Drive::User::"u01", action in Drive::Action::"Editor", resource in Drive::Folder::"f5.3");

@id("share-231")
permit (principal == Drive::User::"u15", action in Drive::Action::"Editor", resource in Drive::Folder::"f5.3");

@id("share-232")
permit (principal == Drive::User::"u16", action in Drive::Action::"Editor", resource == Drive::File::"doc26");

@id("share-233")
permit (principal == Drive::User::"u12", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-234")
permit (principal == Drive::User::"u15", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5");

@id("share-235")
permit (principal == Drive::User::"u05", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-236")
permit (principal == Drive::User::"u17", action in Drive::Action::"Commenter", resource == Drive::File::"doc06");

@id("share-237")
permit (principal == Drive::User::"u13", action in Drive::Action::"Viewer", resource == Drive::File::"doc09");

@id("share-238")
permit (principal in Drive::Team::"eng", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-239")
permit (principal in Drive::Team::"design", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.1");

@id("share-240")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource == Drive::File::"doc15");

@id("share-241")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource == Drive::File::"doc17");

@id("share-242")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-243")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.3");

@id("share-244")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-245")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-246")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-247")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-248")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource == Drive::File::"doc24");

@id("share-249")
permit (principal == Drive::User::"u19", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.3");

@id("share-250")
permit (principal in Drive::Team::"legal", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.3");

@id("share-251")
permit (principal == Drive::User::"u12", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.2");

@id("share-252")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-253")
permit (principal == Drive::User::"u20", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.1");

@id("share-254")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource == Drive::File::"doc20");

@id("share-255")
permit (principal == Drive::User::"u24", action in Drive::Action::"Commenter", resource == Drive::File::"doc03");

@id("share-256")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-257")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource in Drive::Folder::"f2");

@id("share-258")
permit (principal == Drive::User::"u21", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.1");

@id("share-259")
permit (principal == Drive::User::"u19", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.3");

@id("share-260")
permit (principal == Drive::User::"u12", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.1");

@id("share-261")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.2");

@id("share-262")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.3");

@id("share-263")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-264")
permit (principal == Drive::User::"u21", action in Drive::Action::"Editor", resource in Drive::Folder::"f2");

@id("share-265")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1");

@id("share-266")
permit (principal == Drive::User::"u18", action in Drive::Action::"Viewer", resource == Drive::File::"doc23");

@id("share-267")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource == Drive::File::"doc32");

@id("share-268")
permit (principal == Drive::User::"u01", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-269")
permit (principal == Drive::User::"u13", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.1");

@id("share-270")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-271")
permit (principal == Drive::User::"u22", action in Drive::Action::"Viewer", resource == Drive::File::"doc13");

@id("share-272")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.3");

@id("share-273")
permit (principal == Drive::User::"u06", action in Drive::Action::"Editor", resource == Drive::File::"doc33");

@id("share-274")
permit (principal == Drive::User::"u21", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.1");

@id("share-275")
permit (principal == Drive::User::"u01", action in Drive::Action::"Editor", resource == Drive::File::"doc25");

@id("share-276")
permit (principal == Drive::User::"u15", action in Drive::Action::"Editor", resource == Drive::File::"doc06");

@id("share-277")
permit (principal == Drive::User::"u04", action in Drive::Action::"Editor", resource in Drive::Folder::"f3");

@id("share-278")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource == Drive::File::"doc22");

@id("share-279")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource == Drive::File::"doc36");

@id("share-280")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource == Drive::File::"doc17");

@id("share-281")
permit (principal == Drive::User::"u07", action in Drive::Action::"Commenter", resource == Drive::File::"doc06");

@id("share-282")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.2");

@id("share-283")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource == Drive::File::"doc13");

@id("share-284")
permit (principal == Drive::User::"u08", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-285")
permit (principal == Drive::User::"u17", action in Drive::Action::"Editor", resource in Drive::Folder::"f1");

@id("share-286")
permit (principal == Drive::User::"u24", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-287")
permit (principal == Drive::User::"u13", action in Drive::Action::"Commenter", resource == Drive::File::"doc40");

@id("share-288")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-289")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.3");

@id("share-290")
permit (principal == Drive::User::"u05", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1");

@id("share-291")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-292")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource == Drive::File::"doc38");

@id("share-293")
permit (principal == Drive::User::"u18", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.2");

@id("share-294")
permit (principal == Drive::User::"u07", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.2");

@id("share-295")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-296")
permit (principal == Drive::User::"u05", action in Drive::Action::"Commenter", resource in Drive::Folder::"f1.3");

@id("share-297")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-298")
permit (principal == Drive::User::"u09", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.1");

@id("share-299")
permit (principal == Drive::User::"u12", action in Drive::Action::"Viewer", resource == Drive::File::"doc21");

@id("share-300")
permit (principal in Drive::Team::"all", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.1");

@id("share-301")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.3");

@id("share-302")
permit (principal == Drive::User::"u02", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.1");

@id("share-303")
permit (principal == Drive::User::"u03", action in Drive::Action::"Viewer", resource == Drive::File::"doc37");

@id("share-304")
permit (principal == Drive::User::"u01", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5");

@id("share-305")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-306")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.3");

@id("share-307")
permit (principal in Drive::Team::"it-admins", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-308")
permit (principal == Drive::User::"u06", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.1");

@id("share-309")
permit (principal in Drive::Team::"eng-frontend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.3");

@id("share-310")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.2");

@id("share-311")
permit (principal == Drive::User::"u23", action in Drive::Action::"Editor", resource == Drive::File::"doc36");

@id("share-312")
permit (principal == Drive::User::"u12", action in Drive::Action::"Viewer", resource == Drive::File::"doc07");

@id("share-313")
permit (principal in Drive::Team::"eng", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.1");

@id("share-314")
permit (principal == Drive::User::"u10", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-315")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-316")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.1");

@id("share-317")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-318")
permit (principal in Drive::Team::"design", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.1");

@id("share-319")
permit (principal == Drive::User::"u15", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-320")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-321")
permit (principal == Drive::User::"u25", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.3");

@id("share-322")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource == Drive::File::"doc21");

@id("share-323")
permit (principal == Drive::User::"u11", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.2");

@id("share-324")
permit (principal in Drive::Team::"eng", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.1");

@id("share-325")
permit (principal == Drive::User::"u05", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-326")
permit (principal == Drive::User::"u14", action in Drive::Action::"Commenter", resource == Drive::File::"doc18");

@id("share-327")
permit (principal == Drive::User::"u04", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3");

@id("share-328")
permit (principal in Drive::Team::"design", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-329")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2.3");

@id("share-330")
permit (principal == Drive::User::"u05", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3");

@id("share-331")
permit (principal == Drive::User::"u08", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.1");

@id("share-332")
permit (principal == Drive::User::"u22", action in Drive::Action::"Editor", resource == Drive::File::"doc38");

@id("share-333")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource == Drive::File::"doc08");

@id("share-334")
permit (principal == Drive::User::"u09", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.3");

@id("share-335")
permit (principal == Drive::User::"u13", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.1");

@id("share-336")
permit (principal == Drive::User::"u16", action in Drive::Action::"Commenter", resource == Drive::File::"doc30");

@id("share-337")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource == Drive::File::"doc34");

@id("share-338")
permit (principal in Drive::Team::"it-admins", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1");

@id("share-339")
permit (principal == Drive::User::"u04", action in Drive::Action::"Editor", resource == Drive::File::"doc03");

@id("share-340")
permit (principal == Drive::User::"u06", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.2");

@id("share-341")
permit (principal == Drive::User::"u19", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.2");

@id("share-342")
permit (principal == Drive::User::"u17", action in Drive::Action::"Viewer", resource == Drive::File::"doc02");

@id("share-343")
permit (principal == Drive::User::"u14", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.2");

@id("share-344")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-345")
permit (principal == Drive::User::"u20", action in Drive::Action::"Viewer", resource == Drive::File::"doc23");

@id("share-346")
permit (principal == Drive::User::"u13", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4");

@id("share-347")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-348")
permit (principal == Drive::User::"u04", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.3");

@id("share-349")
permit (principal == Drive::User::"u17", action in Drive::Action::"Commenter", resource == Drive::File::"doc15");

@id("share-350")
permit (principal == Drive::User::"u06", action in Drive::Action::"Editor", resource in Drive::Folder::"f2");

@id("share-351")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource == Drive::File::"doc13");

@id("share-352")
permit (principal == Drive::User::"u24", action in Drive::Action::"Editor", resource == Drive::File::"doc15");

@id("share-353")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-354")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.3");

@id("share-355")
permit (principal == Drive::User::"u08", action in Drive::Action::"Commenter", resource == Drive::File::"doc18");

@id("share-356")
permit (principal == Drive::User::"u14", action in Drive::Action::"Editor", resource == Drive::File::"doc12");

@id("share-357")
permit (principal == Drive::User::"u24", action in Drive::Action::"Editor", resource in Drive::Folder::"f3");

@id("share-358")
permit (principal == Drive::User::"u10", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.2");

@id("share-359")
permit (principal == Drive::User::"u20", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.2");

@id("share-360")
permit (principal == Drive::User::"u10", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4");

@id("share-361")
permit (principal == Drive::User::"u19", action in Drive::Action::"Viewer", resource in Drive::Folder::"f3.2");

@id("share-362")
permit (principal == Drive::User::"u12", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.2");

@id("share-363")
permit (principal == Drive::User::"u07", action in Drive::Action::"Viewer", resource == Drive::File::"doc05");

@id("share-364")
permit (principal == Drive::User::"u04", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.2");

@id("share-365")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-366")
permit (principal == Drive::User::"u07", action in Drive::Action::"Commenter", resource == Drive::File::"doc26");

@id("share-367")
permit (principal == Drive::User::"u23", action in Drive::Action::"Viewer", resource == Drive::File::"doc39");

@id("share-368")
permit (principal == Drive::User::"u18", action in Drive::Action::"Viewer", resource == Drive::File::"doc20");

@id("share-369")
permit (principal == Drive::User::"u07", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5");

@id("share-370")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource == Drive::File::"doc08");

@id("share-371")
permit (principal == Drive::User::"u08", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-372")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource in Drive::Folder::"f4.3");

@id("share-373")
permit (principal in Drive::Team::"design", action in Drive::Action::"Editor", resource in Drive::Folder::"f2.3");

@id("share-374")
permit (principal == Drive::User::"u20", action in Drive::Action::"Editor", resource in Drive::Folder::"f1");

@id("share-375")
permit (principal == Drive::User::"u15", action in Drive::Action::"Viewer", resource == Drive::File::"doc37");

@id("share-376")
permit (principal == Drive::User::"u15", action in Drive::Action::"Editor", resource == Drive::File::"doc24");

@id("share-377")
permit (principal == Drive::User::"u22", action in Drive::Action::"Editor", resource in Drive::Folder::"f1.2");

@id("share-378")
permit (principal == Drive::User::"u21", action in Drive::Action::"Viewer", resource == Drive::File::"doc02");

@id("share-379")
permit (principal == Drive::User::"u22", action in Drive::Action::"Viewer", resource == Drive::File::"doc22");

@id("share-380")
permit (principal == Drive::User::"u16", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-381")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f2");

@id("share-382")
permit (principal == Drive::User::"u22", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.3");

@id("share-383")
permit (principal == Drive::User::"u17", action in Drive::Action::"Commenter", resource in Drive::Folder::"f5.1");

@id("share-384")
permit (principal == Drive::User::"u11", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.1");

@id("share-385")
permit (principal == Drive::User::"u10", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.1");

@id("share-386")
permit (principal == Drive::User::"u13", action in Drive::Action::"Commenter", resource == Drive::File::"doc22");

@id("share-387")
permit (principal in Drive::Team::"it-admins", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.2");

@id("share-388")
permit (principal == Drive::User::"u11", action in Drive::Action::"Editor", resource == Drive::File::"doc13");

@id("share-389")
permit (principal == Drive::User::"u05", action in Drive::Action::"Commenter", resource == Drive::File::"doc38");

@id("share-390")
permit (principal == Drive::User::"u02", action in Drive::Action::"Viewer", resource == Drive::File::"doc26");

@id("share-391")
permit (principal == Drive::User::"u02", action in Drive::Action::"Editor", resource in Drive::Folder::"f4");

@id("share-392")
permit (principal == Drive::User::"u02", action in Drive::Action::"Commenter", resource in Drive::Folder::"f2.2");

@id("share-393")
permit (principal == Drive::User::"u22", action in Drive::Action::"Editor", resource == Drive::File::"doc04");

@id("share-394")
permit (principal == Drive::User::"u21", action in Drive::Action::"Editor", resource == Drive::File::"doc39");

@id("share-395")
permit (principal == Drive::User::"u22", action in Drive::Action::"Viewer", resource in Drive::Folder::"f4.2");

@id("share-396")
permit (principal == Drive::User::"u06", action in Drive::Action::"Viewer", resource in Drive::Folder::"f1.1");

@id("share-397")
permit (principal == Drive::User::"u21", action in Drive::Action::"Editor", resource == Drive::File::"doc01");

@id("share-398")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Commenter", resource in Drive::Folder::"f3.1");

@id("share-399")
permit (principal in Drive::Team::"eng-backend", action in Drive::Action::"Commenter", resource in Drive::Folder::"f4.1");

@id("share-400")
permit (principal == Drive::User::"u14", action in Drive::Action::"Viewer", resource in Drive::Folder::"f5.2");
