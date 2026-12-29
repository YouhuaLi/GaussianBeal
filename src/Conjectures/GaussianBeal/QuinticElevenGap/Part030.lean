import Conjectures.GaussianBeal.QuinticElevenGap.Packed
import Conjectures.GaussianBeal.QuinticElevenGap.FinalStep

namespace QEG.Part030

def g0 : List Gate := [⟨37,6,10,0x42650a316⟩,
  ⟨37,31,10,0x1961184a22⟩,
  ⟨61,11,9,0xc40080ca0320643⟩,
  ⟨61,50,9,0x782851ca25ff697⟩,
  ⟨73,27,9,0x99c0240e5a81094456⟩,
  ⟨73,46,9,0x13590a281201283a4a9⟩,
  ⟨97,22,8,0x50159b94c0482582a0c36482⟩,
  ⟨97,75,8,0x3138fe4006aa883e21440011⟩,
  ⟨109,33,8,0x190a24014a4274624024cf20ce30⟩,
  ⟨109,76,8,0x1219444ba019a44870d84021b890⟩,
  ⟨157,28,8,0x15c4188c07685460424947591c85208c20002cb1⟩,
  ⟨157,129,8,0x10211220950381344c169cd043844ac809f86190⟩,
  ⟨541,52,6,0x9003003002a804d044bd2143b212124f1101a824c60004094a8f0324c8033ac10901d3440900ca000200400c115102442106c1000501808596022a601188d2442200600⟩,
  ⟨337,189,7,0xd9134140c44864098b52830c420a80120074400a556081a458fb9e408788c4190cda18320cc32922a420⟩,
  ⟨397,334,6,0x3049e09000412351801d400b2640004d72b997559bd81046b0088422002a04088428158c93d89e1964647cca9d010030c8a⟩,
  ⟨229,122,7,0x959629213a438826c2ac031a812042210201464b706018c6854a407b⟩,
  ⟨349,213,7,0x804161344003122820a0060b246141e408918040802a305ec25359c2d50bf52642e00774b0003d25d325098⟩]
def h0 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible0 : g0.all (approved 19 15 11) = true := by decide +kernel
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
private theorem classify0 : Classified 19 15 11 h0 := by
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
theorem result0 : Shut 11 (19,15) := by
  apply finish classify0
  simp [h0]
def g1 : List Gate := [⟨37,6,10,0x18c4c780c⟩,
  ⟨37,31,10,0x11148621a6⟩,
  ⟨61,11,9,0x3609000084030⟩,
  ⟨61,50,9,0x14b6031ea99e469e⟩,
  ⟨73,27,9,0x3d024a109c08c9b814⟩,
  ⟨73,46,9,0x2104828c7950ded10⟩,
  ⟨97,22,8,0xc8986600f4438c0a43c8984⟩,
  ⟨97,75,8,0x7a0212b143a13028ec12107⟩,
  ⟨109,33,8,0x46337020600c305a1a550175015⟩,
  ⟨109,76,8,0x1bf142940c20710035924c51c800⟩,
  ⟨157,28,8,0x15802c538a2651ca22082e8a21d2ac0a85a0101⟩,
  ⟨157,129,8,0x146d1024013021b5092cc1a425c28051540a0b74⟩,
  ⟨601,476,6,0x2900110551e1a90085c1e8149b8ced865a49080400bc006607882068720100f0618282f29280100840418120eb288d104c180001181100100da8114000f021c865081908d0429c2c1e819d⟩,
  ⟨853,333,5,0x2898ac26189501891983609e0034034f00310882edb50d18286a881085d00c40219113450202d0347c911620a054008040c461284489145059e322908e83c8a8b503883923c5a2bc52ac229c41989a241600725222244c4a400981407e1494b079834443d61820046460⟩,
  ⟨193,81,7,0x20803b00b8d088700936a06025c33290c8408a2a91919d34⟩,
  ⟨877,726,5,0x75232005506c5473c0a38489423911c85847c2170004149891991ec0820e15e8898840181091021088a053839092a080109082a5c4376b98d6b900a01666d982ef0004664878438c31c10f8004141892495c52621021950d004320b0a982141a1707c14407a9e0002005c814320⟩,
  ⟨13,8,11,0xf8⟩]
def h1 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible1 : g1.all (approved 19 16 11) = true := by decide +kernel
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
private theorem classify1 : Classified 19 16 11 h1 := by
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
theorem result1 : Shut 11 (19,16) := by
  apply finish classify1
  simp [h1]
def g2 : List Gate := [⟨37,6,10,0x1710140e15⟩,
  ⟨37,31,10,0x15922ad002⟩,
  ⟨61,11,9,0xd4168e41071ab63⟩,
  ⟨61,50,9,0x6ac956ff7961f86⟩,
  ⟨73,27,9,0x1c8a990c2611a90b20⟩,
  ⟨73,46,9,0x10043433686659118a0⟩,
  ⟨97,22,8,0x25afc13a00705880020485ea⟩,
  ⟨97,75,8,0xc841cc02a1961e4030b8b003⟩,
  ⟨109,33,8,0x4c0205353010c537cd40244a648⟩,
  ⟨109,76,8,0x18601f08d1c0922a24014f4a6180⟩,
  ⟨157,28,8,0x1881e6980c11708440083901311a28cc024d3792⟩,
  ⟨157,129,8,0xee10194928822010d20960a40e8804f31696909⟩,
  ⟨421,392,6,0x2532000822108205080301a114608ae06d82808034100ee64d04d060020ca0879c801002082c00101e023280e108c070b1405002⟩,
  ⟨241,64,7,0x1201d011449062594e50c024520f0201c521030100479086c1068a221245⟩,
  ⟨421,29,6,0x1808d012342c1a08f000040ec14a0010414422d66a286882a599d8c6e24a046026048c23498645568823100038b24410458980d1⟩,
  ⟨277,60,7,0x850222370b200580101995826f045462154a221e10802a8d276589300d6a681c08131⟩,
  ⟨613,35,6,0x3a9cbd0922c2a347880e4581c010cb0229ad1e424ca12aa2a0184c8ad96084c215840808880858009a02f004c5a5210017c0040ca49126cb26420ec2110291c90224400c683103a934a2014e7⟩,
  ⟨13,5,11,0x1123⟩]
def h2 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible2 : g2.all (approved 19 17 11) = true := by decide +kernel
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
private theorem classify2 : Classified 19 17 11 h2 := by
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
theorem result2 : Shut 11 (19,17) := by
  apply finish classify2
  simp [h2]
def g3 : List Gate := [⟨37,6,10,0x95881b700⟩,
  ⟨37,31,10,0x244b2d424⟩,
  ⟨61,11,9,0x40160e410100b23⟩,
  ⟨61,50,9,0xac1ed80022410e4⟩,
  ⟨73,27,9,0x1100f1991222290681e⟩,
  ⟨73,46,9,0x826811103997ac440c⟩,
  ⟨97,22,8,0x48c6a10ee20ec048a0c90d1⟩,
  ⟨97,75,8,0x1f200491003029519461b0acc⟩,
  ⟨109,33,8,0x402080be5912309a2866a090d49⟩,
  ⟨109,76,8,0x4054083a07202c61920e62d5514⟩,
  ⟨157,28,8,0x100304102081c31201ce8e45549105f0e251468e⟩,
  ⟨157,129,8,0x425a5a33c8045c0941a412c201104524a6021dd⟩,
  ⟨241,177,7,0x112ba40180482841010260640890940b301004021064603548a1c28c01000⟩,
  ⟨421,29,6,0x1000182de692086204008884b000a218f2032a0000d9146b1100c8125782228100451810040060570048559d212f4021d99e40088⟩,
  ⟨613,578,6,0x12154f85253408811111e9a7788280429011141ad07d047e02a58a46080a4474080889c0c41e34000471a0c072416f4a8181248412264a0f635115285823025200254805a2360a0c1de541284⟩,
  ⟨997,161,5,0x88202e72998ea2009044a04f240912c146996c37c14845005e4600398e011810428cac400a41074004088f321040252d2c01a02c8833c08a431466004500d1c8d02494280162a846c038e3a42247952da0f424510204c92649948b4311a1604a2229e081522841880c17c52259eb8a80b60100aac093cd04b20092c63⟩,
  ⟨13,8,11,0xa52⟩]
def h3 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible3 : g3.all (approved 19 18 11) = true := by decide +kernel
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
private theorem classify3 : Classified 19 18 11 h3 := by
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
theorem result3 : Shut 11 (19,18) := by
  apply finish classify3
  simp [h3]
def g4 : List Gate := [⟨37,6,10,0x244b2d424⟩,
  ⟨37,31,10,0x95881b700⟩,
  ⟨61,11,9,0x131086000a41b008⟩,
  ⟨61,50,9,0x864080aa1a20440⟩,
  ⟨73,27,9,0x5497052012051426b3⟩,
  ⟨73,46,9,0x34899a81a69c0c841⟩,
  ⟨97,22,8,0x8c98481f22391209c2050a92⟩,
  ⟨97,75,8,0xcd43618a62a503002248013e⟩,
  ⟨109,33,8,0x7a5a2891c0aa20ece0044920109⟩,
  ⟨109,76,8,0x2a888486600802970209313c7c7⟩,
  ⟨157,28,8,0x1980951ac653b91c84400a2cb5c1001422084864⟩,
  ⟨157,129,8,0xbb4140aa28050e90960cd242b61032009022d8a⟩,
  ⟨241,64,7,0x9204c600c4c02b108550100c2028160903400302114e0ca2e48588190409⟩,
  ⟨433,179,6,0x90799a2c3000414800b314070020d340183500808b80b0224a44840b085060a022f761f21552091f97d501ac03c1710c93eb18088438⟩,
  ⟨229,122,7,0x1b47890c13b04080c2285883339082a0e4f1031ec0c688483490a10440⟩,
  ⟨601,476,6,0xc0a515407007610b6740e50f5285248034648000c220100034c00860707390680c21112018a82052c04cb0802b697e3773300a010238c0309a0fbd823a0434801526b19256608a49b70414⟩]
def h4 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible4 : g4.all (approved 19 19 11) = true := by decide +kernel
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
private theorem classify4 : Classified 19 19 11 h4 := by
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
theorem result4 : Shut 11 (19,19) := by
  apply finish classify4
  simp [h4]
def g5 : List Gate := [⟨37,6,10,0x1cc8660244⟩,
  ⟨37,31,10,0x1cc8660244⟩,
  ⟨61,11,9,0x94a1879f46bed51⟩,
  ⟨61,50,9,0x94a1879f46bed51⟩,
  ⟨73,27,9,0xc211e4809112ce3230⟩,
  ⟨73,46,9,0xc211e4809112ce3230⟩,
  ⟨97,22,8,0x20008a11f045558009fc7231⟩,
  ⟨97,75,8,0x20008a11f045558009fc7231⟩,
  ⟨109,33,8,0x4c01f54806291d0981301b90618⟩,
  ⟨109,76,8,0x4c01f54806291d0981301b90618⟩,
  ⟨157,28,8,0xa0418783ac9ca236801174c30a618060110e54⟩,
  ⟨157,129,8,0xa0418783ac9ca236801174c30a618060110e54⟩,
  ⟨421,29,6,0x52a420364c003011181c8d201040614424035400a422fd42a100032058c8041486202243c8018982002c22023083044c192393378⟩,
  ⟨421,392,6,0x52a420364c003011181c8d201040614424035400a422fd42a100032058c8041486202243c8018982002c22023083044c192393378⟩,
  ⟨877,151,5,0x1d9d4462e201866a089c0dc381805800095d4808803004098ae08a2900044311fa114180cdbab05620ff04404ba3462c4990217570c84854c41210a0a684a4e8ea500108944035282b8901861e8318cbcc26d8122d19844c336444890012256b030226ca08040220200029039835⟩,
  ⟨577,553,6,0xa095a4c331588a7c81196686558df8aac89b00010d012402a5480069579434003824a91910386008a0aa882241706824099c60529e13000480801200a4143022d1c824e1c55033d9⟩,
  ⟨997,836,5,0x94629908052adc85120ea20e183424060a09220b1054584e1083732488c0878dad12876464066030a8941d226c10448841104822f4128d041211b9029a07540298a4148981600007616044b08c2e046660f20341a01a00608d104397a14c13a700945b48062214c5d46865ae3111a599102061124101018606c0f4e09⟩,
  ⟨13,5,11,0xa52⟩]
def h5 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible5 : g5.all (approved 20 0 11) = true := by decide +kernel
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
private theorem classify5 : Classified 20 0 11 h5 := by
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
theorem result5 : Shut 11 (20,0) := by
  apply finish classify5
  simp [h5]
def g6 : List Gate := [⟨37,6,10,0x150d318089⟩,
  ⟨37,31,10,0x4a19a3281⟩,
  ⟨61,11,9,0x101a12114c084018⟩,
  ⟨61,50,9,0xde4090601f5a2c7⟩,
  ⟨73,27,9,0x4c443d50842378416⟩,
  ⟨73,46,9,0x110003e8a0284799949⟩,
  ⟨97,22,8,0x182120dc5032170a352101781⟩,
  ⟨97,75,8,0xd8030c6b1a20428e56e842⟩,
  ⟨109,33,8,0x1182c1400bad88834541a036094a⟩,
  ⟨109,76,8,0x16400380ab010bb0e0b61f808026⟩,
  ⟨157,28,8,0x187088b9864a0516900261a34c40476809445444⟩,
  ⟨157,129,8,0x108124da248a21292a92110490ce94020c815b71⟩,
  ⟨541,52,6,0x287ac2044780c1092b2848c8a0418100e0880410411202da5040b4084020c194c04600ab074400126091fb41210053410138a80e0084082001828a488c2284200002948⟩,
  ⟨241,177,7,0x97180000005109707600000e0008150d2540025c6d4b0800e1608a450c45⟩,
  ⟨337,189,7,0x6092500587244ed808a2211259b093ef900544008007438941018af4e10534288aa4904281542c116e04⟩,
  ⟨769,62,5,0x1844969af41820e4ac0348cdbcda148a020c40000202c4e19cc820e84039a019c60e02143022c6552afde4488836981a121058680c810f6a820a08646ce607583b4429e080c8c068708c320945a5460012404000180200954200e17168c960a01⟩,
  ⟨13,8,11,0x1944⟩]
def h6 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible6 : g6.all (approved 20 1 11) = true := by decide +kernel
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
private theorem classify6 : Classified 20 1 11 h6 := by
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
theorem result6 : Shut 11 (20,1) := by
  apply finish classify6
  simp [h6]
def points : List (Nat × Nat) := [(19,15),(19,16),(19,17),(19,18),(19,19),(20,0),(20,1)]
theorem all : ∀ t ∈ points, Shut 11 t :=
  sector result0 <|
  sector result1 <|
  sector result2 <|
  sector result3 <|
  sector result4 <|
  sector result5 <|
  sector result6 <|
  by simp
end QEG.Part030
