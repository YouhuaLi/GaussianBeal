import Conjectures.GaussianBeal.QuinticElevenGap.Packed
import Conjectures.GaussianBeal.QuinticElevenGap.FinalStep

namespace QEG.Part003

def g0 : List Gate := [⟨37,6,10,0x440632c2b⟩,
  ⟨37,31,10,0x1846483491⟩,
  ⟨61,11,9,0x403609400184232⟩,
  ⟨61,50,9,0x2d708345800020⟩,
  ⟨73,27,9,0x102910511cc8158921e⟩,
  ⟨73,46,9,0x689c08742990208b7⟩,
  ⟨97,22,8,0x48c6a10ee20ec048a0c90d1⟩,
  ⟨97,75,8,0xc8986600f4438c0a43c8984⟩,
  ⟨109,33,8,0x91e4296cb9112001b511028139⟩,
  ⟨109,76,8,0x1003984a220205d08e599e078c04⟩,
  ⟨157,28,8,0x131188c459102e58094b0c018308015c70045d3c⟩,
  ⟨157,129,8,0xc0aa9a231093924090e248d6301d98000308e0d⟩,
  ⟨421,29,6,0x14b12c7400230b5a478600040ceb00017008c00906584821c880c08a0080d416a694a4c430369d0256d2409e18080035126d838c22⟩,
  ⟨709,613,6,0x11082a00081d504a88be22249081100f8032623885802052000fbb431001018784c20a4950f3c2be086a3905ee83d43e68cc4410048040400a540962000d94586a28780804822d0c15690405a70f36d9a56ce1906188429018⟩,
  ⟨373,269,6,0xca930a02302822244012a008018901a6032d704d154082922131c40a58962024505073ac5ea029316b0ed1ae1a8c0⟩,
  ⟨181,162,8,0x205242988299a396b45148ed01c24c6cb5662430cce2⟩]
def h0 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible0 : g0.all (approved 5 1 11) = true := by decide +kernel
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
private theorem classify0 : Classified 5 1 11 h0 := by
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
theorem result0 : Shut 11 (5,1) := by
  apply finish classify0
  simp [h0]
def g1 : List Gate := [⟨37,6,10,0x8901984ce⟩,
  ⟨37,31,10,0x10a907a430⟩,
  ⟨61,11,9,0x1134020209c1a009⟩,
  ⟨61,50,9,0x94978814461a060⟩,
  ⟨73,27,9,0x99c0240e5a81094456⟩,
  ⟨73,46,9,0x704a464f4408a31409⟩,
  ⟨97,22,8,0x8c98481f22391209c2050a92⟩,
  ⟨97,75,8,0x50159b94c0482582a0c36482⟩,
  ⟨109,33,8,0x72050222b600122274da509e241⟩,
  ⟨109,76,8,0x8a04cc52825688b902921a1e024⟩,
  ⟨157,28,8,0x140c402c29dc48068c0106a90442f7b409812328⟩,
  ⟨157,129,8,0x1090a114e4344ad0213092c20024dca6080d2e54⟩,
  ⟨241,64,7,0x5ca004e045082180123044201008a2e0201050248130104f14126008⟩,
  ⟨613,35,6,0xd4027d11845d06d1c1ca088b2ab6b158403a5a0488949b05c854223a2ad9291042e2304e221361770421862400020c55411400aa8cc6138a210400800042dd622c3428680c8489802b25320⟩,
  ⟨181,162,8,0x7214681ce0489e032080840e0058a088b0d0c8e58a0da⟩,
  ⟨373,269,6,0x92301d8485cfa8eef1584c21b63030e80a27701128d4102c27120e000b04042121ab6410055450008810530242714⟩,
  ⟨181,19,8,0x18343142114800054120031e5a0ae0e574d04014a01444⟩]
def h1 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible1 : g1.all (approved 5 2 11) = true := by decide +kernel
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
private theorem classify1 : Classified 5 2 11 h1 := by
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
theorem result1 : Shut 11 (5,2) := by
  apply finish classify1
  simp [h1]
def g2 : List Gate := [⟨37,6,10,0x53166149⟩,
  ⟨37,31,10,0x166a89010c⟩,
  ⟨61,11,9,0x11b5638209c5a0ad⟩,
  ⟨61,50,9,0xc42081400384253⟩,
  ⟨73,27,9,0x3d024a109c08c9b814⟩,
  ⟨73,46,9,0x902007c8281952709d⟩,
  ⟨97,22,8,0xb00a0451bc04520235aa8c26⟩,
  ⟨97,75,8,0x128a1d5443108c73d04002454⟩,
  ⟨109,33,8,0x82a4aa878c004e6479280111950⟩,
  ⟨109,76,8,0x172f02418801367b0a33218290⟩,
  ⟨157,28,8,0x1a37430d253066686002305e408022150ab088c4⟩,
  ⟨157,129,8,0x43acc1546a308030550a34d0585498840841943⟩,
  ⟨241,64,7,0x97180000005109707600000e0008150d2540025c6d4b0800e1608a450c45⟩,
  ⟨421,392,6,0x902084912828852248194a232aa8a408ed0c0408a109041861326101461184401002002ec0a240d14810ac0853cb04c124050600e⟩,
  ⟨673,615,6,0x1a02401802e801195494d9d9002c11a18c5c8b2500028b0ce3794a8492288034066a7011024924e4596091d8a0006e6aa0625801013484f8b94f02211604304285b1040251c40e4a14c79050a105210477300624c⟩,
  ⟨829,583,5,0x1ca812091188850c288080cd165f402e5ad724c3298884a8c5316310c1646551880071b144412d28064704083801834061044461106c56c884a0655f41817041a2be00c122e004811021787ca9b40d05082004166d5260602c20e24210d25d812f01184b00806815⟩,
  ⟨13,5,11,0xa52⟩]
def h2 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible2 : g2.all (approved 5 3 11) = true := by decide +kernel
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
private theorem classify2 : Classified 5 3 11 h2 := by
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
theorem result2 : Shut 11 (5,3) := by
  apply finish classify2
  simp [h2]
def g3 : List Gate := [⟨37,6,10,0x2804dc3a1⟩,
  ⟨37,31,10,0x4d81019f0⟩,
  ⟨61,11,9,0x30084000241b000⟩,
  ⟨61,50,9,0x425608601900222⟩,
  ⟨73,27,9,0x1c8a990c2611a90b20⟩,
  ⟨73,46,9,0x4c8100711530039f25⟩,
  ⟨97,22,8,0xaa12062080610d495e413ab0⟩,
  ⟨97,75,8,0x420c220916222b2c25a69584⟩,
  ⟨109,33,8,0x80c781e669c42e8101114867002⟩,
  ⟨109,76,8,0x82282da0243380c956750284740⟩,
  ⟨157,28,8,0x1164a05a40efa48015828cc61201a906042382a4⟩,
  ⟨157,129,8,0x1d3011d0048a0c595a0887225a904c910e118188⟩,
  ⟨241,177,7,0x6800a5fe020e14022154d31108c1427032818411508033161a4800001320⟩,
  ⟨13,8,11,0x8a6⟩,
  ⟨853,333,5,0x64d00ce4cba909021a5543b0d800490086fa4e32460d854086a19558001c0020062203594882c848d0228031080d81f080d10c26e098c408a2821345948c82422ced96250e813039e003431082e882a26528041820620a89801b1e4050853807b70211486d4a622e8cd01⟩,
  ⟨13,5,11,0x1c81⟩]
def h3 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible3 : g3.all (approved 5 4 11) = true := by decide +kernel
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
private theorem classify3 : Classified 5 4 11 h3 := by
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
theorem result3 : Shut 11 (5,4) := by
  apply finish classify3
  simp [h3]
def g4 : List Gate := [⟨37,6,10,0x42650a316⟩,
  ⟨37,31,10,0x52b1b54⟩,
  ⟨61,11,9,0x109813014c04008d⟩,
  ⟨61,50,9,0x324840203c1b001⟩,
  ⟨73,27,9,0x1100f1991222290681e⟩,
  ⟨73,46,9,0x9cf4402a3816a960⟩,
  ⟨97,22,8,0xa2c430a9a80849608c5d0261⟩,
  ⟨97,75,8,0x100820280b4b62468508c3799⟩,
  ⟨109,33,8,0x901e16125027445a90528cc8144⟩,
  ⟨109,76,8,0x20002bd0d542c2e5845030e9094⟩,
  ⟨157,28,8,0x1d2ba643180ca741c081c10101206eb5600a0320⟩,
  ⟨157,129,8,0x858f09621048a21c443a2be20920405488e4432⟩,
  ⟨541,52,6,0x10001e60210010bc0e061c900b1ac140328064d5a354099480908c8e844a402118268810108400040080390106408525501814421101a2131030410802a84552404078d⟩,
  ⟨181,19,8,0x4218020909780308ab4310140f0c058ec1563040408d2⟩,
  ⟨421,29,6,0xe971fd248f8285640e9040ca0bc200a11525e350780600386a0889a230863bc5506c9017045662abcb1d730428840445b6110dcb0⟩,
  ⟨313,288,7,0xac0b96d8988019001065909820e10904700c531be1782a161791004130634104b89e17a02c0060⟩,
  ⟨13,5,11,0xf8⟩]
def h4 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible4 : g4.all (approved 5 5 11) = true := by decide +kernel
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
private theorem classify4 : Classified 5 5 11 h4 := by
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
theorem result4 : Shut 11 (5,5) := by
  apply finish classify4
  simp [h4]
def g5 : List Gate := [⟨37,6,10,0x983a0013d⟩,
  ⟨37,31,10,0x983a0013d⟩,
  ⟨61,11,9,0x1000068b043ad00⟩,
  ⟨61,50,9,0x1000068b043ad00⟩,
  ⟨73,27,9,0x1e0582511122663c022⟩,
  ⟨73,46,9,0x1e0582511122663c022⟩,
  ⟨97,22,8,0x4a01a06671cd4a5822018a90⟩,
  ⟨97,75,8,0x4a01a06671cd4a5822018a90⟩,
  ⟨109,33,8,0xea80b5504c0400200cc580b3e72⟩,
  ⟨109,76,8,0xea80b5504c0400200cc580b3e72⟩,
  ⟨157,28,8,0xf2039fc90284288248c2911a0e4e700e0405030⟩,
  ⟨157,129,8,0xf2039fc90284288248c2911a0e4e700e0405030⟩,
  ⟨421,29,6,0x121490940220074802cc8014867b2d0a1002001426810031098088888854d3c320043c682cf2d18003603094299802340605028101⟩,
  ⟨709,96,6,0x191051143a8507088085b250fcbe1e840e0872004506060ac40a90e1d5a396c56d9164208403614093099422bd29000056006074166595d09600c0a250808099872268200aa60065988e7c02010146710a2aa12090c3076800⟩,
  ⟨349,213,7,0x4204e2281c04140497f5542801e344171836ad408201a8c24c01005e46042161e5f6a005b4c2a6230228003⟩,
  ⟨613,35,6,0x425c6238dd24170500aa5c1a0c4d3018407100123cb54f08010c815d40d6480c181d060a080b0803900e9ad404207c395c082a802366988598913ac1d0880403a240e0b507665525014202402⟩]
def h5 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible5 : g5.all (approved 6 0 11) = true := by decide +kernel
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
private theorem classify5 : Classified 6 0 11 h5 := by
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
theorem result5 : Shut 11 (6,0) := by
  apply finish classify5
  simp [h5]
def g6 : List Gate := [⟨37,6,10,0x52b1b54⟩,
  ⟨37,31,10,0x10ac804d43⟩,
  ⟨61,11,9,0x1816188a047a4a4⟩,
  ⟨61,50,9,0x18520a1008284058⟩,
  ⟨73,27,9,0x1342562190c26544e0⟩,
  ⟨73,46,9,0x13590a281201283a4a9⟩,
  ⟨97,22,8,0x1407003254c01a420e00cdd87⟩,
  ⟨97,75,8,0x5ba218b9488814492e814280⟩,
  ⟨109,33,8,0x86c6100206834b8f422024c1aac⟩,
  ⟨109,76,8,0xbc6000144242f78081a0aa54307⟩,
  ⟨157,28,8,0x4a6a2087118040ca3a40222afa348248a954888⟩,
  ⟨157,129,8,0x13089c44a80812411f517088e11448211a43c684⟩,
  ⟨541,489,6,0x448002a0252884680991a0111104b40c13171c681c650100060b058a902479008a1c2050480ca00886c201845010219002a44508284944c48440352e810010209e40001⟩,
  ⟨397,334,6,0x4b8010a09440a26c39a50162066a62c4624aa340c6402318f2871d703d0033082200002a3046586b39c28a2108222656b0⟩,
  ⟨229,107,7,0x18804500082a4563cf208745505960125896118941422893e30008db0c⟩,
  ⟨13,5,11,0x8a6⟩,
  ⟨181,162,8,0x453612008e61600d48000461464302090008bf0dd1234⟩]
def h6 : List (Nat × Nat) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
private theorem admissible6 : g6.all (approved 6 1 11) = true := by decide +kernel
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
private theorem classify6 : Classified 6 1 11 h6 := by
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
theorem result6 : Shut 11 (6,1) := by
  apply finish classify6
  simp [h6]
def points : List (Nat × Nat) := [(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1)]
theorem all : ∀ t ∈ points, Shut 11 t :=
  sector result0 <|
  sector result1 <|
  sector result2 <|
  sector result3 <|
  sector result4 <|
  sector result5 <|
  sector result6 <|
  by simp
end QEG.Part003
