import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem401 : ℕ := 0x0
namespace File401
private theorem p0 : Smaller rem401 0 → Span 604278 604778 := batch rem401 0 604278 604778 0x3cdb2ef60bbd8aef5abcdb2f372bcda2ef5cbbd9aef58bcdaaf384bcdd2f36ebcda2ef62bbd72f372bcdeaef58bbd9af370bcdd2f37ebcda2f380bde1a (by decide +kernel)
private theorem p1 : Smaller rem401 0 → Span 604778 605278 := batch rem401 0 604778 605278 0xf37abbd6af368bcdeaf788a03804f9b75e6e57bc35dec979be5e6d17bc440114bba5472fee3eadf86ce142e57878092f423bd9aef5ebcdbaf378bde1aef64bbd8af37ebcda2f372bbd72 (by decide +kernel)
private theorem p2 : Smaller rem401 0 → Span 605278 605778 := batch rem401 0 605278 605778 0x3cdeaf37abce0aef62bce12f788bcdc2f36ebcdf2f36abcdaaef62bce02f36cbbd9af382bcda2f36cbbd82f384bcdcaf374bce12f378bbd82f37ebbd8a (by decide +kernel)
private theorem p3 : Smaller rem401 0 → Span 605778 606278 := batch rem401 0 605778 606278 0x3de1a (by decide +kernel)
private theorem p4 : Smaller rem401 0 → Span 606278 606778 := batch rem401 0 606278 606778 0x0 (by decide +kernel)
private theorem p5 : Smaller rem401 0 → Span 606778 607278 := batch rem401 0 606778 607278 0x0 (by decide +kernel)
private theorem p6 : Smaller rem401 0 → Span 607278 607778 := batch rem401 0 607278 607778 0x0 (by decide +kernel)
private theorem p7 : Smaller rem401 0 → Span 607778 608278 := batch rem401 0 607778 608278 0x0 (by decide +kernel)
private theorem p8 : Smaller rem401 0 → Span 608278 608778 := batch rem401 0 608278 608778 0x0 (by decide +kernel)
private theorem p9 : Smaller rem401 0 → Span 608778 609278 := batch rem401 0 608778 609278 0x0 (by decide +kernel)
private theorem p10 : Smaller rem401 0 → Span 609278 609778 := batch rem401 0 609278 609778 0x0 (by decide +kernel)
private theorem p11 : Smaller rem401 0 → Span 609778 610278 := batch rem401 0 609778 610278 0x0 (by decide +kernel)
private theorem p12 : Smaller rem401 0 → Span 610278 610778 := batch rem401 0 610278 610778 0x0 (by decide +kernel)
private theorem p13 : Smaller rem401 0 → Span 610778 611278 := batch rem401 0 610778 611278 0x0 (by decide +kernel)
private theorem p14 : Smaller rem401 0 → Span 611278 611778 := batch rem401 0 611278 611778 0x0 (by decide +kernel)
theorem finish : Smaller rem401 0 → Span 604278 611778 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File401
end FourthEleven.Code
