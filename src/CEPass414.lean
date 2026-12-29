import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem414 : ℕ := 0x0
namespace File414
private theorem p0 : Smaller rem414 0 → Span 699063 699563 := batch rem414 0 699063 699563 0x0 (by decide +kernel)
private theorem p1 : Smaller rem414 0 → Span 699563 700063 := batch rem414 0 699563 700063 0x0 (by decide +kernel)
private theorem p2 : Smaller rem414 0 → Span 700063 700563 := batch rem414 0 700063 700563 0x0 (by decide +kernel)
private theorem p3 : Smaller rem414 0 → Span 700563 701063 := batch rem414 0 700563 701063 0x0 (by decide +kernel)
private theorem p4 : Smaller rem414 0 → Span 701063 701563 := batch rem414 0 701063 701563 0x0 (by decide +kernel)
private theorem p5 : Smaller rem414 0 → Span 701563 702063 := batch rem414 0 701563 702063 0x0 (by decide +kernel)
private theorem p6 : Smaller rem414 0 → Span 702063 702563 := batch rem414 0 702063 702563 0x0 (by decide +kernel)
private theorem p7 : Smaller rem414 0 → Span 702563 703063 := batch rem414 0 702563 703063 0x0 (by decide +kernel)
private theorem p8 : Smaller rem414 0 → Span 703063 703563 := batch rem414 0 703063 703563 0x0 (by decide +kernel)
private theorem p9 : Smaller rem414 0 → Span 703563 704000 := batch rem414 0 703563 704000 0x0 (by decide +kernel)
theorem finish : Smaller rem414 0 → Span 699063 704000 :=
  (combine (combine (combine p0 p1) (combine p2 (combine p3 p4))) (combine (combine p5 p6) (combine p7 (combine p8 p9))))
end File414
end FourthEleven.Code
