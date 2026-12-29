import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem410 : ℕ := 0x0
namespace File410
private theorem p0 : Smaller rem410 0 → Span 669063 669563 := batch rem410 0 669063 669563 0x0 (by decide +kernel)
private theorem p1 : Smaller rem410 0 → Span 669563 670063 := batch rem410 0 669563 670063 0x0 (by decide +kernel)
private theorem p2 : Smaller rem410 0 → Span 670063 670563 := batch rem410 0 670063 670563 0x0 (by decide +kernel)
private theorem p3 : Smaller rem410 0 → Span 670563 671063 := batch rem410 0 670563 671063 0x0 (by decide +kernel)
private theorem p4 : Smaller rem410 0 → Span 671063 671563 := batch rem410 0 671063 671563 0x0 (by decide +kernel)
private theorem p5 : Smaller rem410 0 → Span 671563 672063 := batch rem410 0 671563 672063 0x0 (by decide +kernel)
private theorem p6 : Smaller rem410 0 → Span 672063 672563 := batch rem410 0 672063 672563 0x0 (by decide +kernel)
private theorem p7 : Smaller rem410 0 → Span 672563 673063 := batch rem410 0 672563 673063 0x0 (by decide +kernel)
private theorem p8 : Smaller rem410 0 → Span 673063 673563 := batch rem410 0 673063 673563 0x0 (by decide +kernel)
private theorem p9 : Smaller rem410 0 → Span 673563 674063 := batch rem410 0 673563 674063 0x0 (by decide +kernel)
private theorem p10 : Smaller rem410 0 → Span 674063 674563 := batch rem410 0 674063 674563 0x0 (by decide +kernel)
private theorem p11 : Smaller rem410 0 → Span 674563 675063 := batch rem410 0 674563 675063 0x0 (by decide +kernel)
private theorem p12 : Smaller rem410 0 → Span 675063 675563 := batch rem410 0 675063 675563 0x0 (by decide +kernel)
private theorem p13 : Smaller rem410 0 → Span 675563 676063 := batch rem410 0 675563 676063 0x0 (by decide +kernel)
private theorem p14 : Smaller rem410 0 → Span 676063 676563 := batch rem410 0 676063 676563 0x0 (by decide +kernel)
theorem finish : Smaller rem410 0 → Span 669063 676563 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File410
end FourthEleven.Code
