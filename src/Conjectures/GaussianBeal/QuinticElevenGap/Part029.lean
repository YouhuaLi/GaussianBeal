import Conjectures.GaussianBeal.QuinticElevenGap.Packed
import Conjectures.GaussianBeal.QuinticElevenGap.FinalStep

namespace QEG.Part029

def g0 : List Gate := [⟨37,6,10,0x10a907a430⟩,
  ⟨37,31,10,0x170ec8051⟩,
  ⟨61,11,9,0x187e1a7bfdaa4d58⟩,
  ⟨61,50,9,0x109003601804098d⟩,
  ⟨73,27,9,0x9cf4402a3816a960⟩,
  ⟨73,46,9,0x1b44102650b840e4581⟩,
  ⟨97,22,8,0xf431422a201c260292224d23⟩,
  ⟨97,75,8,0x805240f2d2d971813a20142⟩,
  ⟨109,33,8,0x1e0c12202490505d8620d074ad80⟩,
  ⟨109,76,8,0xbc6000144242f78081a0aa54307⟩,
  ⟨157,28,8,0x2991034400c43c003046ce815af621a4b901a80⟩,
  ⟨157,129,8,0x88a88a405b8808cb16190025a28149867444386⟩,
  ⟨181,19,8,0x1030200000488024001610204000840b10462004001842⟩,
  ⟨421,29,6,0x120008a416268f100e46183002008e0020c0a418009121500b027b90947483034296186a80e010c500802a122c10b2790441200116⟩,
  ⟨241,64,7,0x60ba240228009481190bf2010a7a40e353154c801452137008092150820a⟩,
  ⟨409,143,6,0xb84a1c37e2210c021c0a951d290aac2440cac5559403a183010020201a21d8081851c51570010101889484e8a1d8dc606082cb⟩,
  ⟨13,8,11,0xb09⟩]
def h0 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible0 : g0.all (approved 19 8 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_0 : spanB (checked g0 h0) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_72 : spanB (checked g0 h0) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_144 : spanB (checked g0 h0) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_216 : spanB (checked g0 h0) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_288 : spanB (checked g0 h0) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_360 : spanB (checked g0 h0) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_432 : spanB (checked g0 h0) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_504 : spanB (checked g0 h0) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_576 : spanB (checked g0 h0) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_648 : spanB (checked g0 h0) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_720 : spanB (checked g0 h0) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_792 : spanB (checked g0 h0) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_864 : spanB (checked g0 h0) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_936 : spanB (checked g0 h0) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1008 : spanB (checked g0 h0) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1080 : spanB (checked g0 h0) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1152 : spanB (checked g0 h0) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1224 : spanB (checked g0 h0) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1296 : spanB (checked g0 h0) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1368 : spanB (checked g0 h0) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v0_1440 : spanB (checked g0 h0) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify0 : Classified 19 8 11 h0 := by
  apply packCert g0 admissible0
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v0_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v0_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v0_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v0_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v0_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v0_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v0_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v0_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v0_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v0_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v0_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v0_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v0_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v0_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v0_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v0_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v0_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v0_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v0_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v0_1368 lo hi
  exact readSpan v0_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result0 : Shut 11 (19,8) := by
  apply finish classify0
  simp [h0]
def g1 : List Gate := [⟨37,6,10,0x1846483491⟩,
  ⟨37,31,10,0x1a31429908⟩,
  ⟨61,11,9,0x9c20910006de0d4⟩,
  ⟨61,50,9,0x1235e6eabb821d28⟩,
  ⟨73,27,9,0x4c8100711530039f25⟩,
  ⟨73,46,9,0x1c823002a0256786524⟩,
  ⟨97,22,8,0x6436c1c43420607044a254a2⟩,
  ⟨97,75,8,0x15c893ea601044f900000e12a⟩,
  ⟨109,33,8,0xd20e0887064d04422382aa7862⟩,
  ⟨109,76,8,0x1080420ccc008299cba90664da18⟩,
  ⟨157,28,8,0x24200caee046807c37a714609e0c88898204208⟩,
  ⟨157,129,8,0xf43000ba5a30b4406c05858a80610d185154304⟩,
  ⟨181,19,8,0x401158044041000040800040c040024808008b0c80430⟩,
  ⟨661,106,6,0x2d2cc44dc0870c087206ba828a010712600a85c078803182100458d4421608f8348b4580405080001024047204e006085104039008a5b5580069022040220a8a4c8602bc0c4144683084a220030062086487⟩,
  ⟨733,380,6,0xe2a29a572c11000139404c48051e468821234eaf13220159202408a0848c3047be020000028430355015062009e0d5133533c00e4306097209af434f0e300788812603a2d00812505250408f400c50640d1512da7eb9240e8c44220⟩,
  ⟨241,177,7,0xc08662b28cb01045ee282094273308807c8a7233431d4c6c75c59698105c⟩,
  ⟨193,81,7,0x18390010810c9c98b884032c848e303142058e02d8a69b049⟩]
def h1 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible1 : g1.all (approved 19 9 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_0 : spanB (checked g1 h1) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_72 : spanB (checked g1 h1) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_144 : spanB (checked g1 h1) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_216 : spanB (checked g1 h1) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_288 : spanB (checked g1 h1) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_360 : spanB (checked g1 h1) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_432 : spanB (checked g1 h1) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_504 : spanB (checked g1 h1) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_576 : spanB (checked g1 h1) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_648 : spanB (checked g1 h1) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_720 : spanB (checked g1 h1) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_792 : spanB (checked g1 h1) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_864 : spanB (checked g1 h1) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_936 : spanB (checked g1 h1) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1008 : spanB (checked g1 h1) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1080 : spanB (checked g1 h1) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1152 : spanB (checked g1 h1) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1224 : spanB (checked g1 h1) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1296 : spanB (checked g1 h1) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1368 : spanB (checked g1 h1) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v1_1440 : spanB (checked g1 h1) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify1 : Classified 19 9 11 h1 := by
  apply packCert g1 admissible1
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v1_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v1_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v1_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v1_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v1_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v1_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v1_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v1_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v1_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v1_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v1_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v1_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v1_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v1_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v1_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v1_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v1_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v1_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v1_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v1_1368 lo hi
  exact readSpan v1_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result1 : Shut 11 (19,9) := by
  apply finish classify1
  simp [h1]
def g2 : List Gate := [⟨37,6,10,0x6d5c14012⟩,
  ⟨37,31,10,0xc078c8c60⟩,
  ⟨61,11,9,0x88116154040984⟩,
  ⟨61,50,9,0x101a12114c084018⟩,
  ⟨73,27,9,0x902007c8281952709d⟩,
  ⟨73,46,9,0x1e1246a04ce22822502⟩,
  ⟨97,22,8,0x193460440085c0e02512233d3⟩,
  ⟨97,75,8,0x1744b5223802140400d72063a⟩,
  ⟨109,33,8,0x12cd88b1428308000c09427bc0b8⟩,
  ⟨109,76,8,0x583268434c15d9a0a108908a0c1⟩,
  ⟨157,28,8,0x40d8051b0208a2b804b4143d0b3284435a428c8⟩,
  ⟨157,129,8,0x2006081e8c332cc886a21b058259e0060146964⟩,
  ⟨181,162,8,0x108600080118823408400081021a000900448000010302⟩,
  ⟨421,29,6,0x4081906cd48c834c20c1a15c000248211423e0401036102038a801e31182020502a111090a44022a8a0d600624304e02d402c0970⟩,
  ⟨709,613,6,0x38003308a0220ce9002dc9378c20211399644052fc4ec1441c81a6068814079519512b09c1d29a39920206692040c2619041002328026082884687c94010a0094a038453a007208029a202436039bff070c1b170ec1908130⟩,
  ⟨241,177,7,0x842044188dd381c0c70f30040011311e02500241b91c080566a4e10c9805⟩]
def h2 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible2 : g2.all (approved 19 10 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_0 : spanB (checked g2 h2) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_72 : spanB (checked g2 h2) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_144 : spanB (checked g2 h2) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_216 : spanB (checked g2 h2) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_288 : spanB (checked g2 h2) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_360 : spanB (checked g2 h2) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_432 : spanB (checked g2 h2) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_504 : spanB (checked g2 h2) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_576 : spanB (checked g2 h2) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_648 : spanB (checked g2 h2) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_720 : spanB (checked g2 h2) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_792 : spanB (checked g2 h2) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_864 : spanB (checked g2 h2) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_936 : spanB (checked g2 h2) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1008 : spanB (checked g2 h2) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1080 : spanB (checked g2 h2) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1152 : spanB (checked g2 h2) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1224 : spanB (checked g2 h2) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1296 : spanB (checked g2 h2) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1368 : spanB (checked g2 h2) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v2_1440 : spanB (checked g2 h2) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify2 : Classified 19 10 11 h2 := by
  apply packCert g2 admissible2
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v2_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v2_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v2_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v2_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v2_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v2_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v2_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v2_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v2_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v2_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v2_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v2_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v2_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v2_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v2_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v2_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v2_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v2_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v2_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v2_1368 lo hi
  exact readSpan v2_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result2 : Shut 11 (19,10) := by
  apply finish classify2
  simp [h2]
def g3 : List Gate := [⟨37,6,10,0x440632c2b⟩,
  ⟨37,31,10,0xa1c0a023b⟩,
  ⟨61,11,9,0x1712867cba5bff1a⟩,
  ⟨61,50,9,0x94a1879f46bed51⟩,
  ⟨73,27,9,0x704a464f4408a31409⟩,
  ⟨73,46,9,0x1a88a420569c0900e64⟩,
  ⟨97,22,8,0x10b3a80a26394804c21cb1009⟩,
  ⟨97,75,8,0x846d2e409b600488c919e20⟩,
  ⟨109,33,8,0x142bae5e8128aa4240524201c21⟩,
  ⟨109,76,8,0x18491f05093b218500401a1c88e1⟩,
  ⟨157,28,8,0x140625bc180c6b02635230d40010999c50a7208⟩,
  ⟨157,129,8,0x165841b0ca0414a46040130106921972ad4b8904⟩,
  ⟨181,162,8,0x30804c34400404900080c0800040800020808806a2008⟩,
  ⟨541,489,6,0x903e11cc450481c5006442224c894804c81104872a28400090101c70597a032b4200a34180900004018501608d280808a4c0885482849220023860914e8002200c008a0⟩,
  ⟨661,555,6,0x10ae5602223799a8a85e0d10c0ca72b30409d12161a840a38343421ac7324944e2a12e06aa853857250a4054460280692044e4b5c060f9b53b6967c0884022780a56ab0650ca04102080274b520209bc082082⟩,
  ⟨409,266,6,0x15c040a42d008a9102a929d1a2006b05cc0532e010868be00c040040800902028542a5f805a518ea0aecc02da022931e20e6647⟩,
  ⟨613,35,6,0x163e0cc28af42463851b0202161eebd68436bd12600183129c444066041f2063c40000c201812391c09260d998b28c110201008901001003436f24d45518021401037001848430ba9c0caa9a94⟩]
def h3 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible3 : g3.all (approved 19 11 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_0 : spanB (checked g3 h3) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_72 : spanB (checked g3 h3) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_144 : spanB (checked g3 h3) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_216 : spanB (checked g3 h3) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_288 : spanB (checked g3 h3) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_360 : spanB (checked g3 h3) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_432 : spanB (checked g3 h3) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_504 : spanB (checked g3 h3) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_576 : spanB (checked g3 h3) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_648 : spanB (checked g3 h3) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_720 : spanB (checked g3 h3) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_792 : spanB (checked g3 h3) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_864 : spanB (checked g3 h3) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_936 : spanB (checked g3 h3) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1008 : spanB (checked g3 h3) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1080 : spanB (checked g3 h3) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1152 : spanB (checked g3 h3) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1224 : spanB (checked g3 h3) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1296 : spanB (checked g3 h3) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1368 : spanB (checked g3 h3) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v3_1440 : spanB (checked g3 h3) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify3 : Classified 19 11 11 h3 := by
  apply packCert g3 admissible3
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v3_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v3_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v3_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v3_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v3_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v3_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v3_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v3_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v3_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v3_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v3_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v3_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v3_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v3_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v3_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v3_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v3_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v3_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v3_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v3_1368 lo hi
  exact readSpan v3_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result3 : Shut 11 (19,11) := by
  apply finish classify3
  simp [h3]
def g4 : List Gate := [⟨37,6,10,0x8901984ce⟩,
  ⟨37,31,10,0x3b6046a4⟩,
  ⟨61,11,9,0x1ada9f114e2c50dc⟩,
  ⟨61,50,9,0xde4090601f5a2c7⟩,
  ⟨73,27,9,0x689c08742990208b7⟩,
  ⟨73,46,9,0xa0764c40e4214902f0⟩,
  ⟨97,22,8,0x100820280b4b62468508c3799⟩,
  ⟨97,75,8,0xc464d8520234845506140437⟩,
  ⟨109,33,8,0x10119904e043c21cbf0d800350a⟩,
  ⟨109,76,8,0x9435045c4610296969051460162⟩,
  ⟨157,28,8,0x10ea08ec82c1c328a1ed008d4400124031851d9⟩,
  ⟨157,129,8,0x8624a664754605b8480e1040c44393306a60c0⟩,
  ⟨241,64,7,0x8c2c11416a80082245109840c81caa02812e21140840246484495009091⟩,
  ⟨541,52,6,0x1612460a6e72a8150000000dc430000e41e2706b10a4ad20a22014405a23001030c0080400d101020089421000408680c8c804900631380091c1a2011638a24a80d01521⟩,
  ⟨433,179,6,0x89029a461a5d02125010813904831280306e5620b8912d484a65b9c910e4ca542b8804036c0420998443b150868640d058464600d9⟩,
  ⟨673,615,6,0x1233a0c0948080739cb024f80b489008240a5cd4df3760464f2c8218882e0422c102402c51072039e4859c9218a4319c8012e1129137326a034e20b01002072c0080658224b0d04220c910a505802340335101390⟩,
  ⟨229,122,7,0x16e44324bda08146500382302152e400b3252223c24842709b40002b05⟩,
  ⟨13,5,11,0x4f⟩]
def h4 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible4 : g4.all (approved 19 12 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_0 : spanB (checked g4 h4) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_72 : spanB (checked g4 h4) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_144 : spanB (checked g4 h4) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_216 : spanB (checked g4 h4) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_288 : spanB (checked g4 h4) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_360 : spanB (checked g4 h4) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_432 : spanB (checked g4 h4) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_504 : spanB (checked g4 h4) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_576 : spanB (checked g4 h4) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_648 : spanB (checked g4 h4) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_720 : spanB (checked g4 h4) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_792 : spanB (checked g4 h4) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_864 : spanB (checked g4 h4) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_936 : spanB (checked g4 h4) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1008 : spanB (checked g4 h4) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1080 : spanB (checked g4 h4) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1152 : spanB (checked g4 h4) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1224 : spanB (checked g4 h4) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1296 : spanB (checked g4 h4) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1368 : spanB (checked g4 h4) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v4_1440 : spanB (checked g4 h4) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify4 : Classified 19 12 11 h4 := by
  apply packCert g4 admissible4
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v4_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v4_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v4_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v4_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v4_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v4_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v4_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v4_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v4_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v4_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v4_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v4_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v4_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v4_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v4_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v4_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v4_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v4_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v4_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v4_1368 lo hi
  exact readSpan v4_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result4 : Shut 11 (19,12) := by
  apply finish classify4
  simp [h4]
def g5 : List Gate := [⟨37,6,10,0x53166149⟩,
  ⟨37,31,10,0x90ad34890⟩,
  ⟨61,11,9,0xcc8190de43606c6⟩,
  ⟨61,50,9,0x18740a0209a00048⟩,
  ⟨73,27,9,0x929879a9015003104e⟩,
  ⟨73,46,9,0x1342562190c26544e0⟩,
  ⟨97,22,8,0x420c220916222b2c25a69584⟩,
  ⟨97,75,8,0xd1480709049888010d2ebdc⟩,
  ⟨109,33,8,0x474114010332a8d02dcc9806390⟩,
  ⟨109,76,8,0x80f10339009c400073e22cb1246⟩,
  ⟨157,28,8,0x12c01f1cca01686c65e8434343904301601a80⟩,
  ⟨157,129,8,0x1081128f5100cd0f2c4030120731663a0440d268⟩,
  ⟨601,125,6,0x1406c0108397a40000888160b848c18050082012000404c4700202224808c4904a80414018b84201146d0000134e84018148e511505000b42048cc43060004a243012024207cbc46918440⟩,
  ⟨601,476,6,0x182b188008000308240504014d4000b028608a52da0431b7b82007190563a10068310411499022108a50a11c70c21e2e0180020940004d120211324001102b47b902a90e3260824832392d⟩,
  ⟨313,25,7,0x30c88b095641209c5a487108440955f620c73a0d011060e6400f608040020e980f4866401065e4⟩,
  ⟨673,58,6,0x402800fe328020b4d7904081810c5a025087350019a4bc97049028294003a2047cb3d11806a4e930210072acc0a5409a821100f4ed28cc91b22a014042102c331028a2d2940af0e6a046ce40069e81802042b41⟩,
  ⟨181,19,8,0x882893c20013b824555f29635e521b00020b9b1cd4b24⟩]
def h5 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible5 : g5.all (approved 19 13 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_0 : spanB (checked g5 h5) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_72 : spanB (checked g5 h5) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_144 : spanB (checked g5 h5) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_216 : spanB (checked g5 h5) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_288 : spanB (checked g5 h5) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_360 : spanB (checked g5 h5) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_432 : spanB (checked g5 h5) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_504 : spanB (checked g5 h5) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_576 : spanB (checked g5 h5) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_648 : spanB (checked g5 h5) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_720 : spanB (checked g5 h5) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_792 : spanB (checked g5 h5) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_864 : spanB (checked g5 h5) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_936 : spanB (checked g5 h5) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1008 : spanB (checked g5 h5) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1080 : spanB (checked g5 h5) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1152 : spanB (checked g5 h5) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1224 : spanB (checked g5 h5) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1296 : spanB (checked g5 h5) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1368 : spanB (checked g5 h5) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v5_1440 : spanB (checked g5 h5) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify5 : Classified 19 13 11 h5 := by
  apply packCert g5 admissible5
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v5_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v5_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v5_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v5_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v5_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v5_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v5_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v5_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v5_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v5_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v5_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v5_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v5_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v5_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v5_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v5_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v5_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v5_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v5_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v5_1368 lo hi
  exact readSpan v5_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result5 : Shut 11 (19,13) := by
  apply finish classify5
  simp [h5]
def g6 : List Gate := [⟨37,6,10,0x2804dc3a1⟩,
  ⟨37,31,10,0x1002d5126a⟩,
  ⟨61,11,9,0x88110144040084⟩,
  ⟨61,50,9,0x303e4f01249f930⟩,
  ⟨73,27,9,0x102910511cc8158921e⟩,
  ⟨73,46,9,0x1e0582511122663c022⟩,
  ⟨97,22,8,0x128a1d5443108c73d04002454⟩,
  ⟨97,75,8,0x1085da9c508116358c3006c00⟩,
  ⟨109,33,8,0x111813a400195649731513084609⟩,
  ⟨109,76,8,0x13b5c1c230d44910022732480c20⟩,
  ⟨157,28,8,0x8541039119049012013550ad42c1921101ec2f6⟩,
  ⟨157,129,8,0x10027a0484d831a2023910453abb475110224601⟩,
  ⟨661,106,6,0x1040ec20035810d2af4800880b09c890a811d010405024108381022000881462641448e0241700471000019042091106804264dab802418e004422603c3a0806818844006dc0120000cc204541101240235106⟩,
  ⟨409,266,6,0x3a8a070551dd200203048b9c05b324600804011389710a3a416a446682c48122a7b2016c0d8c403c5411a900920b1011343a30⟩,
  ⟨673,58,6,0x1f910284354289698388091100ca566380423188240c08141660c1750c287861e2aba19088cca10c8b003d0050040c0034430a6bba88d80068c2c7c001c25a41006410e10d6810158a6dc57088f830c86940a8a0⟩,
  ⟨277,60,7,0x26848821c24001042c43fea0a1283a7202331552370ac001051114d308d986c0b8460⟩]
def h6 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible6 : g6.all (approved 19 14 11) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_0 : spanB (checked g6 h6) 0 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_72 : spanB (checked g6 h6) 72 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_144 : spanB (checked g6 h6) 144 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_216 : spanB (checked g6 h6) 216 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_288 : spanB (checked g6 h6) 288 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_360 : spanB (checked g6 h6) 360 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_432 : spanB (checked g6 h6) 432 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_504 : spanB (checked g6 h6) 504 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_576 : spanB (checked g6 h6) 576 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_648 : spanB (checked g6 h6) 648 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_720 : spanB (checked g6 h6) 720 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_792 : spanB (checked g6 h6) 792 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_864 : spanB (checked g6 h6) 864 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_936 : spanB (checked g6 h6) 936 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1008 : spanB (checked g6 h6) 1008 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1080 : spanB (checked g6 h6) 1080 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1152 : spanB (checked g6 h6) 1152 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1224 : spanB (checked g6 h6) 1224 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1296 : spanB (checked g6 h6) 1296 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1368 : spanB (checked g6 h6) 1368 72 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem v6_1440 : spanB (checked g6 h6) 1440 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem classify6 : Classified 19 14 11 h6 := by
  apply packCert g6 admissible6
  intro j hj
  have lo : 0 ≤ j := Nat.zero_le _
  rcases Nat.lt_or_ge j 72 with hi|lo
  · exact readSpan v6_0 lo hi
  rcases Nat.lt_or_ge j 144 with hi|lo
  · exact readSpan v6_72 lo hi
  rcases Nat.lt_or_ge j 216 with hi|lo
  · exact readSpan v6_144 lo hi
  rcases Nat.lt_or_ge j 288 with hi|lo
  · exact readSpan v6_216 lo hi
  rcases Nat.lt_or_ge j 360 with hi|lo
  · exact readSpan v6_288 lo hi
  rcases Nat.lt_or_ge j 432 with hi|lo
  · exact readSpan v6_360 lo hi
  rcases Nat.lt_or_ge j 504 with hi|lo
  · exact readSpan v6_432 lo hi
  rcases Nat.lt_or_ge j 576 with hi|lo
  · exact readSpan v6_504 lo hi
  rcases Nat.lt_or_ge j 648 with hi|lo
  · exact readSpan v6_576 lo hi
  rcases Nat.lt_or_ge j 720 with hi|lo
  · exact readSpan v6_648 lo hi
  rcases Nat.lt_or_ge j 792 with hi|lo
  · exact readSpan v6_720 lo hi
  rcases Nat.lt_or_ge j 864 with hi|lo
  · exact readSpan v6_792 lo hi
  rcases Nat.lt_or_ge j 936 with hi|lo
  · exact readSpan v6_864 lo hi
  rcases Nat.lt_or_ge j 1008 with hi|lo
  · exact readSpan v6_936 lo hi
  rcases Nat.lt_or_ge j 1080 with hi|lo
  · exact readSpan v6_1008 lo hi
  rcases Nat.lt_or_ge j 1152 with hi|lo
  · exact readSpan v6_1080 lo hi
  rcases Nat.lt_or_ge j 1224 with hi|lo
  · exact readSpan v6_1152 lo hi
  rcases Nat.lt_or_ge j 1296 with hi|lo
  · exact readSpan v6_1224 lo hi
  rcases Nat.lt_or_ge j 1368 with hi|lo
  · exact readSpan v6_1296 lo hi
  rcases Nat.lt_or_ge j 1440 with hi|lo
  · exact readSpan v6_1368 lo hi
  exact readSpan v6_1440 lo hj
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem result6 : Shut 11 (19,14) := by
  apply finish classify6
  simp [h6]
def points : List (Nat × Nat) := [(19,8),(19,9),(19,10),(19,11),(19,12),(19,13),(19,14)]
theorem all : ∀ t ∈ points, Shut 11 t :=
  sector result0 <|
  sector result1 <|
  sector result2 <|
  sector result3 <|
  sector result4 <|
  sector result5 <|
  sector result6 <|
  by simp
end QEG.Part029
