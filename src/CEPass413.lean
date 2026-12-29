import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem413 : ℕ := 0x0
namespace File413
private theorem p0 : Smaller rem413 0 → Span 691563 692063 := batch rem413 0 691563 692063 0x0 (by decide +kernel)
private theorem p1 : Smaller rem413 0 → Span 692063 692563 := batch rem413 0 692063 692563 0x0 (by decide +kernel)
private theorem p2 : Smaller rem413 0 → Span 692563 693063 := batch rem413 0 692563 693063 0x0 (by decide +kernel)
private theorem p3 : Smaller rem413 0 → Span 693063 693563 := batch rem413 0 693063 693563 0x0 (by decide +kernel)
private theorem p4 : Smaller rem413 0 → Span 693563 694063 := batch rem413 0 693563 694063 0x0 (by decide +kernel)
private theorem p5 : Smaller rem413 0 → Span 694063 694563 := batch rem413 0 694063 694563 0x0 (by decide +kernel)
private theorem p6 : Smaller rem413 0 → Span 694563 695063 := batch rem413 0 694563 695063 0x0 (by decide +kernel)
private theorem p7 : Smaller rem413 0 → Span 695063 695563 := batch rem413 0 695063 695563 0x0 (by decide +kernel)
private theorem p8 : Smaller rem413 0 → Span 695563 696063 := batch rem413 0 695563 696063 0x0 (by decide +kernel)
private theorem p9 : Smaller rem413 0 → Span 696063 696563 := batch rem413 0 696063 696563 0x0 (by decide +kernel)
private theorem p10 : Smaller rem413 0 → Span 696563 697063 := batch rem413 0 696563 697063 0x0 (by decide +kernel)
private theorem p11 : Smaller rem413 0 → Span 697063 697563 := batch rem413 0 697063 697563 0x0 (by decide +kernel)
private theorem p12 : Smaller rem413 0 → Span 697563 698063 := batch rem413 0 697563 698063 0x0 (by decide +kernel)
private theorem p13 : Smaller rem413 0 → Span 698063 698563 := batch rem413 0 698063 698563 0x0 (by decide +kernel)
private theorem p14 : Smaller rem413 0 → Span 698563 699063 := batch rem413 0 698563 699063 0x0 (by decide +kernel)
theorem finish : Smaller rem413 0 → Span 691563 699063 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File413
end FourthEleven.Code
