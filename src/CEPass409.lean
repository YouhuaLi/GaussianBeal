import CESpan
namespace FourthEleven.Code
set_option maxHeartbeats 25000000
set_option maxRecDepth 64000
def rem409 : ℕ := 0x0
namespace File409
private theorem p0 : Smaller rem409 0 → Span 661563 662063 := batch rem409 0 661563 662063 0x77b35e70977aa5e6f177aa5dec579c15deb977a75de9d77ad5dea5004db131573bc4ebf67e263890955ac1f746cc8ef5abbd52ef62bbd92ef5e9fe7fcfbc35e70179bc5debd79bd5decd77ad5e6d57bc45de9d79b55e6e577a95dec53fb001f378bbd42f368bbd5aef50bcdfaef64bbd32ef64bbd32ef5cbbd52ef4cbcdc2ef58bcdaaef52bbd5af374bbd3af382bce0af36abbd42f37abbd62f368bcda2f374bce0aef60bce12ef5cbbd9af374bbd6aef52bbd4aef4cbbd82ef60bcdeaf37ebcdca (by decide +kernel)
private theorem p1 : Smaller rem409 0 → Span 662063 662563 := batch rem409 0 662063 662563 0x1dec900308835d3f3fcb87e829db7d022b289ebdea78f788bbd62ef4c8065ada165e9f550ebc0eb5ae86ea8ad03d9e1477a95ef0d79c25decd77b35dea177aa5de9d7bc35deb577aa5dead77ab5deb13f9011f384bcdb2f382bbd9aef62bbd4af376bcdbaf36cbcde2f36ebde1af37cbcdeaf384bcdbaef4cbbd42f384bcdb2f370bbd7af786bce0aef60bcdaaf378bcdf2f374bbd2af37ebbd52f384bcddaf786bbd6af384bce12ef58bbd52 (by decide +kernel)
private theorem p2 : Smaller rem409 0 → Span 662563 663063 := batch rem409 0 662563 663063 0x3bd82f37abcdfaf372bbd62ef66bbd8201aa6de21d48045ca2f385f22120a81bfc4c4a101c027cdeaef5abcdaaf372bcde2ef56bbd5aef54bcdbaef5cbbd72f370bbd92f37abcddaf384bde1aef52bcdbaef58bcde2ef5abce12f36ebcdfaf37abbd2aef4ebcdaaef5cbbd52f374bbd32f374bcdf2f372bcdd2ef5abcdcaef66bbd92f370bcdeaf372bbd92f376bce02ef4cbbd52ef52bbd32f378bde22f786bcde2ef52bcda2 (by decide +kernel)
private theorem p3 : Smaller rem409 0 → Span 663063 663563 := batch rem409 0 663063 663563 0xf786bbd8af36ebce0af378bbd3af368bbd42ef5abbd92ef62bbd82f382bbd92f368bcda2f370bbd92ef66bcdf2f37abbd5aef52bcda2ef50bbd3af36cbcda2f382bce0a80a013e70579ba5e6e579b55dec579c05e70179ba5e6dd79bf5deb577ac5004087de1aef66bbd6aef52bbd32 (by decide +kernel)
private theorem p4 : Smaller rem409 0 → Span 663563 664063 := batch rem409 0 663563 664063 0x0 (by decide +kernel)
private theorem p5 : Smaller rem409 0 → Span 664063 664563 := batch rem409 0 664063 664563 0x0 (by decide +kernel)
private theorem p6 : Smaller rem409 0 → Span 664563 665063 := batch rem409 0 664563 665063 0x0 (by decide +kernel)
private theorem p7 : Smaller rem409 0 → Span 665063 665563 := batch rem409 0 665063 665563 0x0 (by decide +kernel)
private theorem p8 : Smaller rem409 0 → Span 665563 666063 := batch rem409 0 665563 666063 0x0 (by decide +kernel)
private theorem p9 : Smaller rem409 0 → Span 666063 666563 := batch rem409 0 666063 666563 0x0 (by decide +kernel)
private theorem p10 : Smaller rem409 0 → Span 666563 667063 := batch rem409 0 666563 667063 0x0 (by decide +kernel)
private theorem p11 : Smaller rem409 0 → Span 667063 667563 := batch rem409 0 667063 667563 0x0 (by decide +kernel)
private theorem p12 : Smaller rem409 0 → Span 667563 668063 := batch rem409 0 667563 668063 0x0 (by decide +kernel)
private theorem p13 : Smaller rem409 0 → Span 668063 668563 := batch rem409 0 668063 668563 0x0 (by decide +kernel)
private theorem p14 : Smaller rem409 0 → Span 668563 669063 := batch rem409 0 668563 669063 0x0 (by decide +kernel)
theorem finish : Smaller rem409 0 → Span 661563 669063 :=
  (combine (combine (combine p0 (combine p1 p2)) (combine (combine p3 p4) (combine p5 p6))) (combine (combine (combine p7 p8) (combine p9 p10)) (combine (combine p11 p12) (combine p13 p14))))
end File409
end FourthEleven.Code
