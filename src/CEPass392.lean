import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem392 : ℕ := 0x0
namespace File392
private theorem p0 : Smaller rem392 0 → Span 548572 549072 := batch rem392 0 548572 549072 0x0 (by decide +kernel)
private theorem p1 : Smaller rem392 0 → Span 549072 549572 := batch rem392 0 549072 549572 0x0 (by decide +kernel)
private theorem p2 : Smaller rem392 0 → Span 549572 550072 := batch rem392 0 549572 550072 0x0 (by decide +kernel)
private theorem p3 : Smaller rem392 0 → Span 550072 550572 := batch rem392 0 550072 550572 0x0 (by decide +kernel)
private theorem p4 : Smaller rem392 0 → Span 550572 551072 := batch rem392 0 550572 551072 0x0 (by decide +kernel)
private theorem p5 : Smaller rem392 0 → Span 551072 551572 := batch rem392 0 551072 551572 0x0 (by decide +kernel)
private theorem p6 : Smaller rem392 0 → Span 551572 552072 := batch rem392 0 551572 552072 0x0 (by decide +kernel)
private theorem p7 : Smaller rem392 0 → Span 552072 552572 := batch rem392 0 552072 552572 0x0 (by decide +kernel)
private theorem p8 : Smaller rem392 0 → Span 552572 553072 := batch rem392 0 552572 553072 0x0 (by decide +kernel)
private theorem p9 : Smaller rem392 0 → Span 553072 553572 := batch rem392 0 553072 553572 0x0 (by decide +kernel)
private theorem p10 : Smaller rem392 0 → Span 553572 554072 := batch rem392 0 553572 554072 0x0 (by decide +kernel)
private theorem p11 : Smaller rem392 0 → Span 554072 554572 := batch rem392 0 554072 554572 0x0 (by decide +kernel)
private theorem p12 : Smaller rem392 0 → Span 554572 555072 := batch rem392 0 554572 555072 0x0 (by decide +kernel)
private theorem p13 : Smaller rem392 0 → Span 555072 555572 := batch rem392 0 555072 555572 0x0 (by decide +kernel)
private theorem p14 : Smaller rem392 0 → Span 555572 556072 := batch rem392 0 555572 556072 0x0 (by decide +kernel)
theorem finish : Smaller rem392 0 → Span 548572 556072 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File392
end FourthEleven.Code
