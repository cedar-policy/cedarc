@id("p0")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g111"
};
@id("p1")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g112"
};
@id("p2")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g113"
};
@id("p3")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g114"
};
@id("p4")
permit (principal in Group::"g4", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g115"
};
@id("p5")
permit (principal in Group::"g5", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g116"
};
@id("p6")
permit (principal in Group::"g11", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g117"
};
@id("p7")
permit (principal in Group::"g21", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g118"
};
@id("p8")
permit (principal in Group::"g31", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g119"
};
@id("p9")
permit (principal in Group::"g41", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g120"
};
@id("p10")
permit (principal in Group::"g51", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g121"
};
@id("p11")
permit (principal in Group::"g111", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g122"
};
@id("p12")
permit (principal in Group::"g212", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g123"
};
@id("p13")
permit (principal in Group::"g313", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g124"
};
@id("p14")
permit (principal in Group::"g414", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g125"
};
@id("p15")
permit (principal in Group::"g515", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g126"
};
@id("p16")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g127"
};
@id("p17")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g128"
};
@id("p18")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g129"
};
@id("p19")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g130"
};
@id("p20")
permit (principal in Group::"g4", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g131"
};
@id("p21")
permit (principal in Group::"g5", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g132"
};
@id("p22")
permit (principal in Group::"g11", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g133"
};
@id("p23")
permit (principal in Group::"g21", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g134"
};
@id("p24")
permit (principal in Group::"g31", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g135"
};
@id("p25")
permit (principal in Group::"g41", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g136"
};
@id("p26")
permit (principal in Group::"g51", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g137"
};
@id("p27")
permit (principal in Group::"g111", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g138"
};
@id("p28")
permit (principal in Group::"g212", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g139"
};
@id("p29")
permit (principal in Group::"g313", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g140"
};
@id("p30")
permit (principal in Group::"g414", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g141"
};
@id("p31")
permit (principal in Group::"g515", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g142"
};
@id("p32")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g143"
};
@id("p33")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g144"
};
@id("p34")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g145"
};
@id("p35")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g146"
};
@id("p36")
permit (principal in Group::"g4", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g147"
};
@id("p37")
permit (principal in Group::"g5", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g149"
};
@id("p38")
permit (principal in Group::"g11", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g150"
};
@id("p39")
permit (principal in Group::"g21", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g151"
};
@id("p40")
permit (principal in Group::"g31", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g152"
};
@id("p41")
permit (principal in Group::"g41", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g153"
};
@id("p42")
permit (principal in Group::"g51", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g154"
};
@id("p43")
permit (principal in Group::"g111", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g155"
};
@id("p44")
permit (principal in Group::"g212", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g156"
};
@id("p45")
permit (principal in Group::"g313", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g157"
};
@id("p46")
permit (principal in Group::"g414", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g158"
};
@id("p47")
permit (principal in Group::"g515", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g159"
};
@id("p48")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g160"
};
@id("p49")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g161"
};
@id("p50")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g162"
};
@id("p51")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g163"
};
@id("p52")
permit (principal in Group::"g4", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g164"
};
@id("p53")
permit (principal in Group::"g5", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g165"
};
@id("p54")
permit (principal in Group::"g11", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g166"
};
@id("p55")
permit (principal in Group::"g21", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g167"
};
@id("p56")
permit (principal in Group::"g31", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g168"
};
@id("p57")
permit (principal in Group::"g41", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g169"
};
@id("p58")
permit (principal in Group::"g51", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g170"
};
@id("p59")
permit (principal in Group::"g111", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g171"
};
@id("p60")
permit (principal in Group::"g212", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g172"
};
@id("p61")
permit (principal in Group::"g313", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g173"
};
@id("p62")
permit (principal in Group::"g414", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g174"
};
@id("p63")
permit (principal in Group::"g515", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g175"
};
@id("p64")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g176"
};
@id("p65")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g177"
};
@id("p66")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g178"
};
@id("p67")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g179"
};
@id("p68")
permit (principal in Group::"g4", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g180"
};
@id("p69")
permit (principal in Group::"g5", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g181"
};
@id("p70")
permit (principal in Group::"g11", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g182"
};
@id("p71")
permit (principal in Group::"g21", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g183"
};
@id("p72")
permit (principal in Group::"g31", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g184"
};
@id("p73")
permit (principal in Group::"g41", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g185"
};
@id("p74")
permit (principal in Group::"g51", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g186"
};
@id("p75")
permit (principal in Group::"g111", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g187"
};
@id("p76")
permit (principal in Group::"g212", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g188"
};
@id("p77")
permit (principal in Group::"g313", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g189"
};
@id("p78")
permit (principal in Group::"g414", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g190"
};
@id("p79")
permit (principal in Group::"g515", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g191"
};
@id("p80")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g192"
};
@id("p81")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g193"
};
@id("p82")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g194"
};
@id("p83")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g195"
};
@id("p84")
permit (principal in Group::"g4", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g196"
};
@id("p85")
permit (principal in Group::"g5", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g197"
};
@id("p86")
permit (principal in Group::"g11", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g198"
};
@id("p87")
permit (principal in Group::"g21", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g199"
};
@id("p88")
permit (principal in Group::"g31", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g200"
};
@id("p89")
permit (principal in Group::"g41", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g201"
};
@id("p90")
permit (principal in Group::"g51", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g202"
};
@id("p91")
permit (principal in Group::"g111", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g203"
};
@id("p92")
permit (principal in Group::"g212", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g204"
};
@id("p93")
permit (principal in Group::"g313", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g205"
};
@id("p94")
permit (principal in Group::"g414", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g206"
};
@id("p95")
permit (principal in Group::"g515", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g207"
};
@id("p96")
permit (principal in Group::"g0", action == Action::"read", resource in Folder::"f0") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g208"
};
@id("p97")
permit (principal in Group::"g1", action == Action::"read", resource in Folder::"f1") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g209"
};
@id("p98")
permit (principal in Group::"g2", action == Action::"read", resource in Folder::"f11") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g210"
};
@id("p99")
permit (principal in Group::"g3", action == Action::"read", resource in Folder::"f111") when {
  principal.level >= 0 && resource.owner.level < 100 &&
  resource.owner in Group::"g0"
};
