import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem412 : ℕ := 0x0
namespace File412
private theorem p0 : Smaller rem412 0 → Span 684063 684563 := batch rem412 0 684063 684563 0x0 (by decide +kernel)
private theorem p1 : Smaller rem412 0 → Span 684563 685063 := batch rem412 0 684563 685063 0x0 (by decide +kernel)
private theorem p2 : Smaller rem412 0 → Span 685063 685563 := batch rem412 0 685063 685563 0x0 (by decide +kernel)
private theorem p3 : Smaller rem412 0 → Span 685563 686063 := batch rem412 0 685563 686063 0x0 (by decide +kernel)
private theorem p4 : Smaller rem412 0 → Span 686063 686563 := batch rem412 0 686063 686563 0x0 (by decide +kernel)
private theorem p5 : Smaller rem412 0 → Span 686563 687063 := batch rem412 0 686563 687063 0x0 (by decide +kernel)
private theorem p6 : Smaller rem412 0 → Span 687063 687563 := batch rem412 0 687063 687563 0x0 (by decide +kernel)
private theorem p7 : Smaller rem412 0 → Span 687563 688063 := batch rem412 0 687563 688063 0x0 (by decide +kernel)
private theorem p8 : Smaller rem412 0 → Span 688063 688563 := batch rem412 0 688063 688563 0x0 (by decide +kernel)
private theorem p9 : Smaller rem412 0 → Span 688563 689063 := batch rem412 0 688563 689063 0x0 (by decide +kernel)
private theorem p10 : Smaller rem412 0 → Span 689063 689563 := batch rem412 0 689063 689563 0x0 (by decide +kernel)
private theorem p11 : Smaller rem412 0 → Span 689563 690063 := batch rem412 0 689563 690063 0x0 (by decide +kernel)
private theorem p12 : Smaller rem412 0 → Span 690063 690563 := batch rem412 0 690063 690563 0x0 (by decide +kernel)
private theorem p13 : Smaller rem412 0 → Span 690563 691063 := batch rem412 0 690563 691063 0x0 (by decide +kernel)
private theorem p14 : Smaller rem412 0 → Span 691063 691563 := batch rem412 0 691063 691563 0x0 (by decide +kernel)
theorem finish : Smaller rem412 0 → Span 684063 691563 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File412
end FourthEleven.Code
