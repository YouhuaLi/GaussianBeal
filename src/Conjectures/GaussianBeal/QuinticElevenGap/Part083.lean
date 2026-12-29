import Conjectures.GaussianBeal.QuinticElevenGap.Packed
import Conjectures.GaussianBeal.QuinticElevenGap.FinalStep

namespace QEG.Part083

def g0 : List Gate := [⟨37,6,10,0x244b2d424⟩,
  ⟨37,31,10,0xc2024559a⟩,
  ⟨61,11,9,0x1a5bfe914e285079⟩,
  ⟨61,50,9,0x303e4f01249f930⟩,
  ⟨73,27,9,0x1a88a420569c0900e64⟩,
  ⟨73,46,9,0x98450b881480872ec8⟩,
  ⟨97,22,8,0x4b620312fb816482a1054050⟩,
  ⟨97,75,8,0x11418b9b5e6924000a37404⟩,
  ⟨109,33,8,0x86c6100206834b8f422024c1aac⟩,
  ⟨109,76,8,0x1c80023b119e089a01a23c040393⟩,
  ⟨157,28,8,0x1d88451400b20066caf628438c14c402400ac499⟩,
  ⟨157,129,8,0x10211220950381344c169cd043844ac809f86190⟩,
  ⟨661,106,6,0x18081b6009b704015445472283490058020894e00a94400e754212431010d4c81a00a550420007981423202848a040e0115804800040020880030844264d84605001342408042123022188081c684e8d202000⟩,
  ⟨733,380,6,0xd660406468c1150140f731409409850828c30260025011c14802564e0ea483103d1025408ce09339e99836e148de230f1418082e009288202440442041205d6c436cae00e80431e5028a2d4509a8c08040948b35c8a1d151c104c18⟩,
  ⟨601,476,6,0x821b82e0086020320972a88018341098a08054350c0e271d880d87356400500244504f2004d480083a308a24220401c08084c59b01941c164018c165c2414a9783509302c183289aa834d4⟩,
  ⟨349,213,7,0x112140ea58a1ab2230612561ed4e28c14c2110912013212404829004190eea2228c1000b5a82c8055ee4a0a⟩,
  ⟨241,64,7,0x1120018b028104c596e88267cca134420e4a40a9140318314d95a8a037447⟩]
def h0 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible0 : g0.all (approved 36 10 11) = true := by decide +kernel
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
private theorem classify0 : Classified 36 10 11 h0 := by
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
theorem result0 : Shut 11 (36,10) := by
  apply finish classify0
  simp [h0]
def g1 : List Gate := [⟨37,6,10,0x10ac804d43⟩,
  ⟨37,31,10,0x10ac804d43⟩,
  ⟨61,11,9,0x782851ca25ff697⟩,
  ⟨61,50,9,0x782851ca25ff697⟩,
  ⟨73,27,9,0x1063020c40971995740⟩,
  ⟨73,46,9,0x1063020c40971995740⟩,
  ⟨97,22,8,0x805240f2d2d971813a20142⟩,
  ⟨97,75,8,0x805240f2d2d971813a20142⟩,
  ⟨109,33,8,0x409504d5f0a594082a005912ac4⟩,
  ⟨109,76,8,0x409504d5f0a594082a005912ac4⟩,
  ⟨157,28,8,0x31b609a1270510f05005ab1f60810a34028a108⟩,
  ⟨157,129,8,0x31b609a1270510f05005ab1f60810a34028a108⟩,
  ⟨241,64,7,0x19e0005104a612316010834408499110d03483141395a488ca0301c041800⟩,
  ⟨853,520,5,0x234208a73065811068248d1286c5180cd890af6000a420004a3ac42310a190088b004ed0230599022280124a01085101101441671119c5c7c62028299909ea000398e0e2a1206172c283014221d6148a500ad5c39120c4f102b1e9be10c145a381a20b025224018d719b1⟩,
  ⟨457,348,6,0x7540028044450a4eb4020340101282504f8700eb41f0c20080859d28f012903e48292c9c3da88120f61ba04801b194151863007046080a3e83⟩,
  ⟨853,333,5,0x234208a73065811068248d1286c5180cd890af6000a420004a3ac42310a190088b004ed0230599022280124a01085101101441671119c5c7c62028299909ea000398e0e2a1206172c283014221d6148a500ad5c39120c4f102b1e9be10c145a381a20b025224018d719b1⟩,
  ⟨337,189,7,0x8b2c31c2a11a0488b788154091080805b3210244480ea50328e91236004a09b0018f2129223abd4a3a00⟩,
  ⟨13,5,11,0x8a6⟩]
def h1 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible1 : g1.all (approved 37 0 11) = true := by decide +kernel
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
private theorem classify1 : Classified 37 0 11 h1 := by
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
theorem result1 : Shut 11 (37,0) := by
  apply finish classify1
  simp [h1]
def g2 : List Gate := [⟨37,6,10,0x983a0013d⟩,
  ⟨37,31,10,0xf20017065⟩,
  ⟨61,11,9,0x303e4f01249f930⟩,
  ⟨61,50,9,0x14b6031ea99e469e⟩,
  ⟨73,27,9,0x12b6010023c8042a1e7⟩,
  ⟨73,46,9,0x1815450088c5e609039⟩,
  ⟨97,22,8,0xc84a9513448c282e2069c084⟩,
  ⟨97,75,8,0x15c893ea601044f900000e12a⟩,
  ⟨109,33,8,0xd560c90110bc74b058100218d84⟩,
  ⟨109,76,8,0xa1182081aa801cc03586a68740b⟩,
  ⟨157,28,8,0xcde40442681d92e467020e4c81bc620212003⟩,
  ⟨157,129,8,0x12040591194a9c141845745c202dc030c4a52510⟩,
  ⟨601,476,6,0x20221820a0061ded047013008484314bc0c4011880421c00aa71168410678a081af050004778a06118a8ac9820350a8fd80044a423e0a0a4816235910d8a6002089c21405f8c405903c014⟩,
  ⟨613,578,6,0x12154f85253408811111e9a7788280429011141ad07d047e02a58a46080a4474080889c0c41e34000471a0c072416f4a8181248412264a0f635115285823025200254805a2360a0c1de541284⟩,
  ⟨757,670,5,0x6009f0880404900304ab821b2e53691faa8650cc2429c182ac0a0ac56b480846502044d08922a580a36131222508de2d3414200401621006904231289226124ec7108052c2548a3a0298a86b80e0adf380699348588008482891a801410d1⟩,
  ⟨337,148,7,0x101251a121764d8a40278a6841110813812d408ac263ebce8012a742a33800aa041488732660804042450⟩,
  ⟨241,64,7,0xc404725a64e73300000400802c21593c986629c3290c2ea42a271416193b⟩,
  ⟨193,112,7,0x2285a2321286b026b0c11869102cc2a8508928312202c1f4⟩]
def h2 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible2 : g2.all (approved 37 1 11) = true := by decide +kernel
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
private theorem classify2 : Classified 37 1 11 h2 := by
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
theorem result2 : Shut 11 (37,1) := by
  apply finish classify2
  simp [h2]
def g3 : List Gate := [⟨37,6,10,0x52b1b54⟩,
  ⟨37,31,10,0xab6352800⟩,
  ⟨61,11,9,0x18740a0209a00048⟩,
  ⟨61,50,9,0x6ac956ff7961f86⟩,
  ⟨73,27,9,0xf01c0084c2964056cc⟩,
  ⟨73,46,9,0x84c0e596056644b01⟩,
  ⟨97,22,8,0x5ba218b9488814492e814280⟩,
  ⟨97,75,8,0x1744b5223802140400d72063a⟩,
  ⟨109,33,8,0x139f34068cc0100080c82ab4055c⟩,
  ⟨109,76,8,0xda0d400453e015762284008063e⟩,
  ⟨157,28,8,0xb845268b003f88028840c22c50054b45bd40a1⟩,
  ⟨157,129,8,0x6e921016e0afe925c152200d422120031820780⟩,
  ⟨241,64,7,0x14039601b0c82dc08100ee668d01504121001000104149114021c20611601⟩,
  ⟨853,333,5,0x15130d200b99ab305552b09016a0842703070c37e202acb10612420e88195280d9300504005228068c04325400408197c97e46046208a128078448541e104028cc880100a8a0c1ee2240411aed16684eac10002063400f2c6200084aa4548db771c425914724074029a172⟩,
  ⟨937,196,5,0x9c502040c660a4196c482241f83c192228e9188786e124a5158ac4b8e80c6620c0111466aef421955109b80023400207119041080441c5c06da804aa25ea8e5024b24cc949ee039e522086608d2125194171080134a0a46a00408283004270180438690089c223c00954202532208100b2a4880d8b⟩,
  ⟨277,60,7,0x9308092478055806048ec91210d3256b645503022c0a1d1c040885e02a4098859c04b⟩,
  ⟨733,353,6,0x1068208e4502c05f5262947cacc146015324533c93001313012b0800891b3888e09530002009a3104280e04940b64007424ec4994401353da110b60802ed1820983219910186412c80191478215bc801db001849a9c11a1c112a135⟩]
def h3 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible3 : g3.all (approved 37 2 11) = true := by decide +kernel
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
private theorem classify3 : Classified 37 2 11 h3 := by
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
theorem result3 : Shut 11 (37,2) := by
  apply finish classify3
  simp [h3]
def g4 : List Gate := [⟨37,6,10,0x4d81019f0⟩,
  ⟨37,31,10,0x3e60206c8⟩,
  ⟨61,11,9,0xde4090601f5a2c7⟩,
  ⟨61,50,9,0xac1ed80022410e4⟩,
  ⟨73,27,9,0xb805c9018a78740282⟩,
  ⟨73,46,9,0xc088d7a67022205904⟩,
  ⟨97,22,8,0x4a01a06671cd4a5822018a90⟩,
  ⟨97,75,8,0x846d2e409b600488c919e20⟩,
  ⟨109,33,8,0x1830a954160407bd0908a00018f5⟩,
  ⟨109,76,8,0x380ce61914aa261029e93060a00⟩,
  ⟨157,28,8,0x885f830cba0965552090808a2839cda18804080⟩,
  ⟨157,129,8,0x152190340043d622f2e040c0e34004aa902caa60⟩,
  ⟨241,177,7,0x1202050ac04ca89000406055d8060145a80e08600008400205217a0130408⟩,
  ⟨181,19,8,0x90f5884e510012385c70c50990003411a0201a905d00⟩,
  ⟨661,106,6,0x8409170841a8ad284060a126982489ba136d4514a2c004c22806208c83e8819346a0b9bee0910070019209439014000011a025840a081300a1c83805239890109044028c1c0232032c02e6041698021a90140⟩,
  ⟨877,151,5,0x184d4402913c090851906809282138c01d0b90299e2e10021b0101c109635408007a22b48c230340a8006c6b3010010e034552521d46454464102121f46443340100404a49d005a2329554009c8d08b2e49042a949b22368915b50895aa1ab0034b99e4180d62046d6016101860c⟩,
  ⟨13,5,11,0x1123⟩]
def h4 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible4 : g4.all (approved 37 3 11) = true := by decide +kernel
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
private theorem classify4 : Classified 37 3 11 h4 := by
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
theorem result4 : Shut 11 (37,3) := by
  apply finish classify4
  simp [h4]
def g5 : List Gate := [⟨37,6,10,0x166a89010c⟩,
  ⟨37,31,10,0xc2024559a⟩,
  ⟨61,11,9,0x94a1879f46bed51⟩,
  ⟨61,50,9,0x864080aa1a20440⟩,
  ⟨73,27,9,0x12302011c2306d29711⟩,
  ⟨73,46,9,0x1462269985b30b0802⟩,
  ⟨97,22,8,0x1407003254c01a420e00cdd87⟩,
  ⟨97,75,8,0xc464d8520234845506140437⟩,
  ⟨109,33,8,0x616c9982574e650400ccc108042⟩,
  ⟨109,76,8,0x16143235c3266200ab0381411182⟩,
  ⟨157,28,8,0x108124da248a21292a92110490ce94020c815b71⟩,
  ⟨157,129,8,0x15000682deb0d04081c570b6040a8e0926a080a5⟩,
  ⟨421,392,6,0x14460006d080008a021520146810960810600882510c00608688a21a05280082010100c011a0a42dfa0442002cc3b5f83004944120⟩,
  ⟨349,213,7,0x12e8f0309d00be1c0624a1036c064109105101562791043882a094020c5c521120422ea48a3494c541a22984⟩,
  ⟨373,269,6,0x1430840b662adb1c00248a012850084401853415447102a9d188c041c984398ed16c02683883688a91980ca202da40⟩,
  ⟨337,189,7,0xb26430c9b0319c006a80a483064704c6500700025048a29eb9022cc2a7020f1248184baa984ca0c00e01⟩,
  ⟨13,8,11,0xf8⟩]
def h5 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible5 : g5.all (approved 37 4 11) = true := by decide +kernel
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
private theorem classify5 : Classified 37 4 11 h5 := by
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
theorem result5 : Shut 11 (37,4) := by
  apply finish classify5
  simp [h5]
def g6 : List Gate := [⟨37,6,10,0x10a907a430⟩,
  ⟨37,31,10,0x309782542⟩,
  ⟨61,11,9,0x101a12114c084018⟩,
  ⟨61,50,9,0x163ff6974f98523a⟩,
  ⟨73,27,9,0x1a087b10842af088c80⟩,
  ⟨73,46,9,0x22dec2a78c50482100⟩,
  ⟨97,22,8,0x92023758513a4086f0604803⟩,
  ⟨97,75,8,0xd1480709049888010d2ebdc⟩,
  ⟨109,33,8,0xc144244214166ea0cb08593069⟩,
  ⟨109,76,8,0x900062a10e6b5019c105082b837⟩,
  ⟨157,28,8,0xa0418783ac9ca236801174c30a618060110e54⟩,
  ⟨157,129,8,0x266b404418320009a25233160b86492052c881f⟩,
  ⟨421,29,6,0x5042889050ac83d844018821112404c8349a8408930153c62170c7650071e8190402020924a80a08a884280c0a4004000d460202a⟩,
  ⟨241,177,7,0x10018101481380045da20054087232000c428b0218681402d059356da104c⟩,
  ⟨829,583,5,0xc2002960c0b833a003813c0c08ca12e48659544025a0423048a46032254d3c20800a027c64296a0580380382ad4123724313d083f0a801a3a8888c910048001208ca2544d827392721b6f248901241aa90190ce92024020680c005a406d8a4c145c18dd3e084541⟩,
  ⟨577,553,6,0x1c4d4f099838c168499d38040068698c00db539362c40120845561921340026115910010ce110ea840838012c8c2f596660a120049f2837f84e480ac220118005ccd6810480004401⟩,
  ⟨181,19,8,0x144314d6c4ae3607868840080d04110588e19ae06946b1⟩]
def h6 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible6 : g6.all (approved 37 5 11) = true := by decide +kernel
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
private theorem classify6 : Classified 37 5 11 h6 := by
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
theorem result6 : Shut 11 (37,5) := by
  apply finish classify6
  simp [h6]
def points : List (Nat × Nat) := [(36,10),(37,0),(37,1),(37,2),(37,3),(37,4),(37,5)]
theorem all : ∀ t ∈ points, Shut 11 t :=
  sector result0 <|
  sector result1 <|
  sector result2 <|
  sector result3 <|
  sector result4 <|
  sector result5 <|
  sector result6 <|
  by simp
end QEG.Part083
