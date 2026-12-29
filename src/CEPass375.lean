import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem375 : ℕ := 0x0
namespace File375
private theorem p0 : Smaller rem375 0 → Span 476877 477377 := batch rem375 0 476877 477377 0xef66bbd8af788bbd72f370bbd7af376bacda802023e6fd75a25debd77ad5e6ed73965dead79be5deb979b85d65d77a55e6dd79be5e6e175a35e70975a35ef0d79c25deb975995ce4177b05de9973925d66579b55e6ed79bb5dead79ba5e70177b15d65d77ac5deb579c05d66977a95d67573915de95017c43bc4b13eacd868385bdefefafa6144a618e728bde22ef66bbd2af378bacd2 (by decide +kernel)
private theorem p1 : Smaller rem375 0 → Span 477377 477877 := batch rem375 0 477377 477877 0x39c8aef5ebce0ae72abde22e720bbd62f384bacc2f382bbd72ef60bbd32eb44bce0af37cbad1af372bde1aef5abcde2f37ab9c92eb34bcddaf37cbbd5af786bbd92ef4cbbd52f36abce12e722b9ca2ef58bacf2f374b9c8a (by decide +kernel)
private theorem p2 : Smaller rem375 0 → Span 477877 478377 := batch rem375 0 477877 478377 0x0 (by decide +kernel)
private theorem p3 : Smaller rem375 0 → Span 478377 478877 := batch rem375 0 478377 478877 0x0 (by decide +kernel)
private theorem p4 : Smaller rem375 0 → Span 478877 479377 := batch rem375 0 478877 479377 0x0 (by decide +kernel)
private theorem p5 : Smaller rem375 0 → Span 479377 479877 := batch rem375 0 479377 479877 0x0 (by decide +kernel)
private theorem p6 : Smaller rem375 0 → Span 479877 480377 := batch rem375 0 479877 480377 0x0 (by decide +kernel)
private theorem p7 : Smaller rem375 0 → Span 480377 480877 := batch rem375 0 480377 480877 0x0 (by decide +kernel)
private theorem p8 : Smaller rem375 0 → Span 480877 481377 := batch rem375 0 480877 481377 0x0 (by decide +kernel)
private theorem p9 : Smaller rem375 0 → Span 481377 481877 := batch rem375 0 481377 481877 0x0 (by decide +kernel)
private theorem p10 : Smaller rem375 0 → Span 481877 482377 := batch rem375 0 481877 482377 0x0 (by decide +kernel)
private theorem p11 : Smaller rem375 0 → Span 482377 482877 := batch rem375 0 482377 482877 0x0 (by decide +kernel)
private theorem p12 : Smaller rem375 0 → Span 482877 483377 := batch rem375 0 482877 483377 0x0 (by decide +kernel)
private theorem p13 : Smaller rem375 0 → Span 483377 483877 := batch rem375 0 483377 483877 0x0 (by decide +kernel)
private theorem p14 : Smaller rem375 0 → Span 483877 484377 := batch rem375 0 483877 484377 0x0 (by decide +kernel)
theorem finish : Smaller rem375 0 → Span 476877 484377 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File375
end FourthEleven.Code
