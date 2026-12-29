import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem376 : ℕ := 0x0
namespace File376
private theorem p0 : Smaller rem376 0 → Span 484377 484877 := batch rem376 0 484377 484877 0x0 (by decide +kernel)
private theorem p1 : Smaller rem376 0 → Span 484877 485377 := batch rem376 0 484877 485377 0x0 (by decide +kernel)
private theorem p2 : Smaller rem376 0 → Span 485377 485877 := batch rem376 0 485377 485877 0x0 (by decide +kernel)
private theorem p3 : Smaller rem376 0 → Span 485877 486377 := batch rem376 0 485877 486377 0x0 (by decide +kernel)
private theorem p4 : Smaller rem376 0 → Span 486377 486877 := batch rem376 0 486377 486877 0x0 (by decide +kernel)
private theorem p5 : Smaller rem376 0 → Span 486877 487377 := batch rem376 0 486877 487377 0x0 (by decide +kernel)
private theorem p6 : Smaller rem376 0 → Span 487377 487877 := batch rem376 0 487377 487877 0x0 (by decide +kernel)
private theorem p7 : Smaller rem376 0 → Span 487877 488377 := batch rem376 0 487877 488377 0x0 (by decide +kernel)
private theorem p8 : Smaller rem376 0 → Span 488377 488877 := batch rem376 0 488377 488877 0x0 (by decide +kernel)
private theorem p9 : Smaller rem376 0 → Span 488877 489377 := batch rem376 0 488877 489377 0x0 (by decide +kernel)
private theorem p10 : Smaller rem376 0 → Span 489377 489877 := batch rem376 0 489377 489877 0x0 (by decide +kernel)
private theorem p11 : Smaller rem376 0 → Span 489877 490377 := batch rem376 0 489877 490377 0x0 (by decide +kernel)
private theorem p12 : Smaller rem376 0 → Span 490377 490877 := batch rem376 0 490377 490877 0x0 (by decide +kernel)
private theorem p13 : Smaller rem376 0 → Span 490877 491377 := batch rem376 0 490877 491377 0x0 (by decide +kernel)
private theorem p14 : Smaller rem376 0 → Span 491377 491877 := batch rem376 0 491377 491877 0x0 (by decide +kernel)
theorem finish : Smaller rem376 0 → Span 484377 491877 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File376
end FourthEleven.Code
