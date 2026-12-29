import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem402 : ℕ := 0x0
namespace File402
private theorem p0 : Smaller rem402 0 → Span 611778 612278 := batch rem402 0 611778 612278 0x0 (by decide +kernel)
private theorem p1 : Smaller rem402 0 → Span 612278 612778 := batch rem402 0 612278 612778 0x0 (by decide +kernel)
private theorem p2 : Smaller rem402 0 → Span 612778 613278 := batch rem402 0 612778 613278 0x0 (by decide +kernel)
private theorem p3 : Smaller rem402 0 → Span 613278 613778 := batch rem402 0 613278 613778 0x0 (by decide +kernel)
private theorem p4 : Smaller rem402 0 → Span 613778 614278 := batch rem402 0 613778 614278 0x0 (by decide +kernel)
private theorem p5 : Smaller rem402 0 → Span 614278 614778 := batch rem402 0 614278 614778 0x0 (by decide +kernel)
private theorem p6 : Smaller rem402 0 → Span 614778 615278 := batch rem402 0 614778 615278 0x0 (by decide +kernel)
private theorem p7 : Smaller rem402 0 → Span 615278 615778 := batch rem402 0 615278 615778 0x0 (by decide +kernel)
private theorem p8 : Smaller rem402 0 → Span 615778 616278 := batch rem402 0 615778 616278 0x0 (by decide +kernel)
private theorem p9 : Smaller rem402 0 → Span 616278 616778 := batch rem402 0 616278 616778 0x0 (by decide +kernel)
private theorem p10 : Smaller rem402 0 → Span 616778 617278 := batch rem402 0 616778 617278 0x0 (by decide +kernel)
private theorem p11 : Smaller rem402 0 → Span 617278 617778 := batch rem402 0 617278 617778 0x0 (by decide +kernel)
private theorem p12 : Smaller rem402 0 → Span 617778 618278 := batch rem402 0 617778 618278 0x0 (by decide +kernel)
private theorem p13 : Smaller rem402 0 → Span 618278 618778 := batch rem402 0 618278 618778 0x0 (by decide +kernel)
private theorem p14 : Smaller rem402 0 → Span 618778 619278 := batch rem402 0 618778 619278 0x0 (by decide +kernel)
theorem finish : Smaller rem402 0 → Span 611778 619278 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File402
end FourthEleven.Code
