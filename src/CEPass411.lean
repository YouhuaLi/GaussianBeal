import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem411 : ℕ := 0x0
namespace File411
private theorem p0 : Smaller rem411 0 → Span 676563 677063 := batch rem411 0 676563 677063 0x0 (by decide +kernel)
private theorem p1 : Smaller rem411 0 → Span 677063 677563 := batch rem411 0 677063 677563 0x0 (by decide +kernel)
private theorem p2 : Smaller rem411 0 → Span 677563 678063 := batch rem411 0 677563 678063 0x0 (by decide +kernel)
private theorem p3 : Smaller rem411 0 → Span 678063 678563 := batch rem411 0 678063 678563 0x0 (by decide +kernel)
private theorem p4 : Smaller rem411 0 → Span 678563 679063 := batch rem411 0 678563 679063 0x0 (by decide +kernel)
private theorem p5 : Smaller rem411 0 → Span 679063 679563 := batch rem411 0 679063 679563 0x0 (by decide +kernel)
private theorem p6 : Smaller rem411 0 → Span 679563 680063 := batch rem411 0 679563 680063 0x0 (by decide +kernel)
private theorem p7 : Smaller rem411 0 → Span 680063 680563 := batch rem411 0 680063 680563 0x0 (by decide +kernel)
private theorem p8 : Smaller rem411 0 → Span 680563 681063 := batch rem411 0 680563 681063 0x0 (by decide +kernel)
private theorem p9 : Smaller rem411 0 → Span 681063 681563 := batch rem411 0 681063 681563 0x0 (by decide +kernel)
private theorem p10 : Smaller rem411 0 → Span 681563 682063 := batch rem411 0 681563 682063 0x0 (by decide +kernel)
private theorem p11 : Smaller rem411 0 → Span 682063 682563 := batch rem411 0 682063 682563 0x0 (by decide +kernel)
private theorem p12 : Smaller rem411 0 → Span 682563 683063 := batch rem411 0 682563 683063 0x0 (by decide +kernel)
private theorem p13 : Smaller rem411 0 → Span 683063 683563 := batch rem411 0 683063 683563 0x0 (by decide +kernel)
private theorem p14 : Smaller rem411 0 → Span 683563 684063 := batch rem411 0 683563 684063 0x0 (by decide +kernel)
theorem finish : Smaller rem411 0 → Span 676563 684063 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File411
end FourthEleven.Code
