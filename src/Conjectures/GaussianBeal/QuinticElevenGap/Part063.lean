import Conjectures.GaussianBeal.QuinticElevenGap.Packed
import Conjectures.GaussianBeal.QuinticElevenGap.FinalStep

namespace QEG.Part063

def g0 : List Gate := [⟨37,6,10,0x11148621a6⟩,
  ⟨37,31,10,0x166a89010c⟩,
  ⟨61,11,9,0x131086000a41b008⟩,
  ⟨61,50,9,0x327e49203c9f030⟩,
  ⟨73,27,9,0x12302011c2306d29711⟩,
  ⟨73,46,9,0x99c0240e5a81094456⟩,
  ⟨97,22,8,0xcd43618a62a503002248013e⟩,
  ⟨97,75,8,0x186ecc01c109600ca9300380b⟩,
  ⟨109,33,8,0x4208810b40869280dd12dee0a28⟩,
  ⟨109,76,8,0x583268434c15d9a0a108908a0c1⟩,
  ⟨157,28,8,0x8c443542a1100409e831001859983292c30bb16⟩,
  ⟨157,129,8,0x89446c180103284771fcf90824140a306850448⟩,
  ⟨421,392,6,0x2f005110031004101a0602a2828123540c009510f880651162800b106046119014549a3200128b0c8020e19104971c62a0980e405⟩,
  ⟨241,64,7,0x922110054818ae514e0a238c12160c02cc22830001990990e10aaa230455⟩,
  ⟨421,29,6,0x94d00200e71a00360323e81221058ad0e133e2e5123e50a953640e1725200a0456f9010c3056622983991591290010315292848d9⟩,
  ⟨709,613,6,0x1211015f2098042d8422b990e6102a2040e2948000050311054a20449e50205a0b1f600cc1305804809cc982dc5712ad481520404c52a72892cc8012d40144c108494000a91c701291151174102abea4d0498290bf7c600f21⟩,
  ⟨229,107,7,0x2814e34c131039220c0a20a392019104056ac8848cc28e1f01a64caa0⟩]
def h0 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible0 : g0.all (approved 29 7 11) = true := by decide +kernel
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
private theorem classify0 : Classified 29 7 11 h0 := by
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
theorem result0 : Shut 11 (29,7) := by
  apply finish classify0
  simp [h0]
def g1 : List Gate := [⟨37,6,10,0x1961184a22⟩,
  ⟨37,31,10,0x4d81019f0⟩,
  ⟨61,11,9,0x18520a1008284058⟩,
  ⟨61,50,9,0x480016410140b86⟩,
  ⟨73,27,9,0x1a087b10842af088c80⟩,
  ⟨73,46,9,0x102910511cc8158921e⟩,
  ⟨97,22,8,0x1f200491003029519461b0acc⟩,
  ⟨97,75,8,0x10048183d840972286bb10125⟩,
  ⟨109,33,8,0x209415001a033204806e5e22d9d⟩,
  ⟨109,76,8,0x18491f05093b218500401a1c88e1⟩,
  ⟨157,28,8,0x53120640b7bd0882558200c58048ee50d008c0a⟩,
  ⟨157,129,8,0x140838005c80454b32788a9e0508614135112456⟩,
  ⟨241,177,7,0x144056a034490364042a0c6c0b10408041803016202241590003c00a06a15⟩,
  ⟨241,64,7,0xc40432aaa00250088004c0b0680048349ca708c201099e003fa2020a0a52⟩,
  ⟨661,106,6,0x5102107d03070e7b060a056184841d0a496d200860f4e44401d36ad42c022b906d8138831817b0f4f06320541095a207845c43c0017026284a10222c204090205011010057162b6c2dc6d951e94d9014a4061⟩,
  ⟨229,122,7,0x14028206484d67054181241e036a433c21280528ab78807423540c02c8⟩]
def h1 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible1 : g1.all (approved 29 8 11) = true := by decide +kernel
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
private theorem classify1 : Classified 29 8 11 h1 := by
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
theorem result1 : Shut 11 (29,8) := by
  apply finish classify1
  simp [h1]
def g2 : List Gate := [⟨37,6,10,0x1002d5126a⟩,
  ⟨37,31,10,0x52b1b54⟩,
  ⟨61,11,9,0x1000068b043ad00⟩,
  ⟨61,50,9,0x18d16be0182409ed⟩,
  ⟨73,27,9,0x3131cd2224049e210c⟩,
  ⟨73,46,9,0x929879a9015003104e⟩,
  ⟨97,22,8,0xc841cc02a1961e4030b8b003⟩,
  ⟨97,75,8,0x71402b081536186f80903848⟩,
  ⟨109,33,8,0x100b86e05004f290204a7164c047⟩,
  ⟨109,76,8,0x9435045c4610296969051460162⟩,
  ⟨157,28,8,0xf2e88038ea00430600c34a4069d022688c46232⟩,
  ⟨157,129,8,0x80244885d80406680dc12401941a2be53c8da2⟩,
  ⟨541,489,6,0x1612460a6e72a8150000000dc430000e41e2706b10a4ad20a22014405a23001030c0080400d101020089421000408680c8c804900631380091c1a2011638a24a80d01521⟩,
  ⟨421,29,6,0x324f104006300c3078c0084847b210f72289090a2d50c81c19180a808903d80aad43d04202a0c001106849a12a800241f0b01020b⟩,
  ⟨229,107,7,0x666c40d41802b463a9124404423100a3b0ad10c4a08605c322817a70⟩,
  ⟨193,81,7,0xc414804410f0a1c7020c6644fb8662669ce2007400400233⟩,
  ⟨181,19,8,0x18016dfc6823981e6c8088abc012b040b81162a2085a5⟩]
def h2 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible2 : g2.all (approved 29 9 11) = true := by decide +kernel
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
private theorem classify2 : Classified 29 9 11 h2 := by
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
theorem result2 : Shut 11 (29,9) := by
  apply finish classify2
  simp [h2]
def g3 : List Gate := [⟨37,6,10,0x90ad34890⟩,
  ⟨37,31,10,0x983a0013d⟩,
  ⟨61,11,9,0x1816188a047a4a4⟩,
  ⟨61,50,9,0x2adf58be78614a5⟩,
  ⟨73,27,9,0x4a6678850145f00023⟩,
  ⟨73,46,9,0x689c08742990208b7⟩,
  ⟨97,22,8,0x7a0212b143a13028ec12107⟩,
  ⟨97,75,8,0x35a08d098927128143b98080⟩,
  ⟨109,33,8,0x176a80e00144004cc491308522bd⟩,
  ⟨109,76,8,0x80f10339009c400073e22cb1246⟩,
  ⟨157,28,8,0x3020226134624c0019a6b4214171292380de01e⟩,
  ⟨157,129,8,0x408da00020fd8248f0080a6acda224049e938a⟩,
  ⟨241,177,7,0x1a200140230588922003008800802d0228160890e8002001804069058532⟩,
  ⟨541,52,6,0x1101700921602828404f549c01416122128f02b34ae38701c1a8e0218743fe91766a1e0000184cc851100b00d915881018280d1021800a086ac43001910a055620e30b41⟩,
  ⟨349,213,7,0x615b725d0d1e00506454ed749498108c300800c14c80a04124880a528ca0b110681974025013242ed70a5⟩,
  ⟨757,87,5,0x4b8d94c39202a2a104a48b144c0402808852201214b1846c341c0c341cd948431c320d0c4434336304484098cf1703940848dc0024381818531a02308412a86762801bc1fd0c00155249c1243ac18912dcc001c026c1410001234a899e238⟩,
  ⟨277,60,7,0x111e630c42702404762e8635803788188402086a9d1a2541901c02980d12c124a25c⟩]
def h3 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible3 : g3.all (approved 29 10 11) = true := by decide +kernel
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
private theorem classify3 : Classified 29 10 11 h3 := by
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
theorem result3 : Shut 11 (29,10) := by
  apply finish classify3
  simp [h3]
def g4 : List Gate := [⟨37,6,10,0x3b6046a4⟩,
  ⟨37,31,10,0x10ac804d43⟩,
  ⟨61,11,9,0x129087000a04108d⟩,
  ⟨61,50,9,0x600840ca2121602⟩,
  ⟨73,27,9,0x242e91709b220111c2⟩,
  ⟨73,46,9,0x704a464f4408a31409⟩,
  ⟨97,22,8,0x3138fe4006aa883e21440011⟩,
  ⟨97,75,8,0x12e0b2975f100481248240461⟩,
  ⟨109,33,8,0x1e0c12202490505d8620d074ad80⟩,
  ⟨109,76,8,0x13b5c1c230d44910022732480c20⟩,
  ⟨157,28,8,0xc1c43000066e031ac491c24092724231165540d⟩,
  ⟨157,129,8,0x604cf56ac0249a4201800931260605e9090852e⟩,
  ⟨541,489,6,0x8002829316388a5a2a2800422212924400098b200c8010880629800440200340249702442b130d117040081861c4000c0081e181052000813f0a3240415888602cac632⟩,
  ⟨541,52,6,0x202863047200311e0b020854030198c062c88900265029de0008a0a70e88845da026810483a214a720299c01008440256060282a550088891103810084af02022158440⟩,
  ⟨337,189,7,0x10c2301988a9b304a67c04014072000c535c2c1807444f6142e811cc8c23c2c1423bb0140404111894c8⟩,
  ⟨13,5,11,0x1294⟩]
def h4 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible4 : g4.all (approved 29 11 11) = true := by decide +kernel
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
private theorem classify4 : Classified 29 11 11 h4 := by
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
theorem result4 : Shut 11 (29,11) := by
  apply finish classify4
  simp [h4]
def g5 : List Gate := [⟨37,6,10,0xa1c0a023b⟩,
  ⟨37,31,10,0xf20017065⟩,
  ⟨61,11,9,0x111002601841a908⟩,
  ⟨61,50,9,0x52e107755d9eb12⟩,
  ⟨73,27,9,0xe2882a56e2882c8210⟩,
  ⟨73,46,9,0x902007c8281952709d⟩,
  ⟨97,22,8,0x1085da9c508116358c3006c00⟩,
  ⟨97,75,8,0x4aa02058f45340b204a03c1c⟩,
  ⟨109,33,8,0xd20e0887064d04422382aa7862⟩,
  ⟨109,76,8,0x1219444ba019a44870d84021b890⟩,
  ⟨157,28,8,0xa9d2c04194ec90010d2432102d48b09ca214242⟩,
  ⟨157,129,8,0x20c043804001b40b40e00638f25bc95a15b0c21⟩,
  ⟨661,555,6,0x2da03000e6d3b7060480c2080092028c0824481208702822089a4800041a90405803003a904801078524081c0839c35014144524466401807260c804c410118153ec32400426c0024392b01137d0a4542a140⟩,
  ⟨577,24,6,0x9400fd0247a60ca8349601840011548000da849005a7230319fd902d280550148050e941002b9b0080900c0096100828cfd3240d9604ba80150402f71005e3d8f902302cca7e412⟩,
  ⟨709,96,6,0x8280c8006320905c1200140288b251608038b116b602848448004753891e42c808b8a209026783b11821b20152396826962c2063dd88c102f10934250ba8602cf1c04c45055a46bea24421c0100344d868008040d66ce048b⟩,
  ⟨997,161,5,0x210b358216893ffa064240805143a0020180b10490a61800364a9611c58f2440020897e0d3a794591622fac665084220c4a82f5281520724501a2de01811a0e024a866511c2803240d72033a2c048000c030b821248103108a01128c2203911142a163002182c1130926724439804ae9b52207744e0b9920530460588⟩,
  ⟨13,8,11,0x435⟩]
def h5 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible5 : g5.all (approved 29 12 11) = true := by decide +kernel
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
private theorem classify5 : Classified 29 12 11 h5 := by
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
theorem result5 : Shut 11 (29,12) := by
  apply finish classify5
  simp [h5]
def g6 : List Gate := [⟨37,6,10,0xc078c8c60⟩,
  ⟨37,31,10,0xab6352800⟩,
  ⟨61,11,9,0x360f010084931⟩,
  ⟨61,50,9,0xc64080601b00243⟩,
  ⟨73,27,9,0x4dd38404a047428864⟩,
  ⟨73,46,9,0x4c8100711530039f25⟩,
  ⟨97,22,8,0xd1480709049888010d2ebdc⟩,
  ⟨97,75,8,0x5a0528ce1c23cb06084c0809⟩,
  ⟨109,33,8,0x12cd88b1428308000c09427bc0b8⟩,
  ⟨109,76,8,0x1bf142940c20710035924c51c800⟩,
  ⟨157,28,8,0x10a608408464a8682cb142a830043158aa0cd709⟩,
  ⟨157,129,8,0x13e891684440023e218a71294239819110a78010⟩,
  ⟨181,19,8,0xa10f04288411041170022580c800094188900203034a9⟩,
  ⟨541,489,6,0xc1500223b0b840090d81ec1a1140940033863b8184d292103089510080001200ec440aa02c09850108105211060030411925000f201b00a00a9008008b7068100282813⟩,
  ⟨277,60,7,0x146a32cac78a201c19160128a8383f1818488801018cd5305200aacc204582d60060a4⟩,
  ⟨229,122,7,0x14001382da480120948500b4e815940b000b9b03bcd84c6519805900d2⟩]
def h6 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible6 : g6.all (approved 29 13 11) = true := by decide +kernel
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
private theorem classify6 : Classified 29 13 11 h6 := by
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
theorem result6 : Shut 11 (29,13) := by
  apply finish classify6
  simp [h6]
def points : List (Nat × Nat) := [(29,7),(29,8),(29,9),(29,10),(29,11),(29,12),(29,13)]
theorem all : ∀ t ∈ points, Shut 11 t :=
  sector result0 <|
  sector result1 <|
  sector result2 <|
  sector result3 <|
  sector result4 <|
  sector result5 <|
  sector result6 <|
  by simp
end QEG.Part063
