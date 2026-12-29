import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem403 : ℕ := 0x0
namespace File403
private theorem p0 : Smaller rem403 0 → Span 619278 619778 := batch rem403 0 619278 619778 0x0 (by decide +kernel)
private theorem p1 : Smaller rem403 0 → Span 619778 620278 := batch rem403 0 619778 620278 0x0 (by decide +kernel)
private theorem p2 : Smaller rem403 0 → Span 620278 620778 := batch rem403 0 620278 620778 0x0 (by decide +kernel)
private theorem p3 : Smaller rem403 0 → Span 620778 621278 := batch rem403 0 620778 621278 0x0 (by decide +kernel)
private theorem p4 : Smaller rem403 0 → Span 621278 621778 := batch rem403 0 621278 621778 0x0 (by decide +kernel)
private theorem p5 : Smaller rem403 0 → Span 621778 622278 := batch rem403 0 621778 622278 0x0 (by decide +kernel)
private theorem p6 : Smaller rem403 0 → Span 622278 622778 := batch rem403 0 622278 622778 0x0 (by decide +kernel)
private theorem p7 : Smaller rem403 0 → Span 622778 623278 := batch rem403 0 622778 623278 0x0 (by decide +kernel)
private theorem p8 : Smaller rem403 0 → Span 623278 623778 := batch rem403 0 623278 623778 0x0 (by decide +kernel)
private theorem p9 : Smaller rem403 0 → Span 623778 624278 := batch rem403 0 623778 624278 0x0 (by decide +kernel)
private theorem p10 : Smaller rem403 0 → Span 624278 624778 := batch rem403 0 624278 624778 0x0 (by decide +kernel)
private theorem p11 : Smaller rem403 0 → Span 624778 625278 := batch rem403 0 624778 625278 0x0 (by decide +kernel)
private theorem p12 : Smaller rem403 0 → Span 625278 625778 := batch rem403 0 625278 625778 0x0 (by decide +kernel)
private theorem p13 : Smaller rem403 0 → Span 625778 626278 := batch rem403 0 625778 626278 0x0 (by decide +kernel)
private theorem p14 : Smaller rem403 0 → Span 626278 626778 := batch rem403 0 626278 626778 0x0 (by decide +kernel)
theorem finish : Smaller rem403 0 → Span 619278 626778 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File403
end FourthEleven.Code
