import GemGrid0
import GemGrid1
import GemGrid2
import GemGrid3
namespace Gem
def gs := grid0 ++ grid1 ++ grid2 ++ grid3
theorem validAll : gs.all valid = true := by
  simp only [gs,List.all_append,ok0,ok1,ok2,ok3,Bool.and_true]
def lineB (x : Nat) := spanB (examine gs x) 0 213
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x0 : spanB lineB 0 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x6 : spanB lineB 6 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x12 : spanB lineB 12 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x18 : spanB lineB 18 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x24 : spanB lineB 24 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x30 : spanB lineB 30 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x36 : spanB lineB 36 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x42 : spanB lineB 42 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x48 : spanB lineB 48 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x54 : spanB lineB 54 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x60 : spanB lineB 60 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x66 : spanB lineB 66 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x72 : spanB lineB 72 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x78 : spanB lineB 78 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x84 : spanB lineB 84 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x90 : spanB lineB 90 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x96 : spanB lineB 96 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x102 : spanB lineB 102 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x108 : spanB lineB 108 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x114 : spanB lineB 114 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x120 : spanB lineB 120 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x126 : spanB lineB 126 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x132 : spanB lineB 132 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x138 : spanB lineB 138 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x144 : spanB lineB 144 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x150 : spanB lineB 150 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x156 : spanB lineB 156 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x162 : spanB lineB 162 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x168 : spanB lineB 168 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x174 : spanB lineB 174 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x180 : spanB lineB 180 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x186 : spanB lineB 186 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x192 : spanB lineB 192 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x198 : spanB lineB 198 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x204 : spanB lineB 204 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem x210 : spanB lineB 210 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem allLines : spanB lineB 0 213 = true := by
  have p12 := glue (f:=lineB) (l:=0) (a:=6) (b:=6) x0 x6
  have p18 := glue (f:=lineB) (l:=0) (a:=12) (b:=6) p12 x12
  have p24 := glue (f:=lineB) (l:=0) (a:=18) (b:=6) p18 x18
  have p30 := glue (f:=lineB) (l:=0) (a:=24) (b:=6) p24 x24
  have p36 := glue (f:=lineB) (l:=0) (a:=30) (b:=6) p30 x30
  have p42 := glue (f:=lineB) (l:=0) (a:=36) (b:=6) p36 x36
  have p48 := glue (f:=lineB) (l:=0) (a:=42) (b:=6) p42 x42
  have p54 := glue (f:=lineB) (l:=0) (a:=48) (b:=6) p48 x48
  have p60 := glue (f:=lineB) (l:=0) (a:=54) (b:=6) p54 x54
  have p66 := glue (f:=lineB) (l:=0) (a:=60) (b:=6) p60 x60
  have p72 := glue (f:=lineB) (l:=0) (a:=66) (b:=6) p66 x66
  have p78 := glue (f:=lineB) (l:=0) (a:=72) (b:=6) p72 x72
  have p84 := glue (f:=lineB) (l:=0) (a:=78) (b:=6) p78 x78
  have p90 := glue (f:=lineB) (l:=0) (a:=84) (b:=6) p84 x84
  have p96 := glue (f:=lineB) (l:=0) (a:=90) (b:=6) p90 x90
  have p102 := glue (f:=lineB) (l:=0) (a:=96) (b:=6) p96 x96
  have p108 := glue (f:=lineB) (l:=0) (a:=102) (b:=6) p102 x102
  have p114 := glue (f:=lineB) (l:=0) (a:=108) (b:=6) p108 x108
  have p120 := glue (f:=lineB) (l:=0) (a:=114) (b:=6) p114 x114
  have p126 := glue (f:=lineB) (l:=0) (a:=120) (b:=6) p120 x120
  have p132 := glue (f:=lineB) (l:=0) (a:=126) (b:=6) p126 x126
  have p138 := glue (f:=lineB) (l:=0) (a:=132) (b:=6) p132 x132
  have p144 := glue (f:=lineB) (l:=0) (a:=138) (b:=6) p138 x138
  have p150 := glue (f:=lineB) (l:=0) (a:=144) (b:=6) p144 x144
  have p156 := glue (f:=lineB) (l:=0) (a:=150) (b:=6) p150 x150
  have p162 := glue (f:=lineB) (l:=0) (a:=156) (b:=6) p156 x156
  have p168 := glue (f:=lineB) (l:=0) (a:=162) (b:=6) p162 x162
  have p174 := glue (f:=lineB) (l:=0) (a:=168) (b:=6) p168 x168
  have p180 := glue (f:=lineB) (l:=0) (a:=174) (b:=6) p174 x174
  have p186 := glue (f:=lineB) (l:=0) (a:=180) (b:=6) p180 x180
  have p192 := glue (f:=lineB) (l:=0) (a:=186) (b:=6) p186 x186
  have p198 := glue (f:=lineB) (l:=0) (a:=192) (b:=6) p192 x192
  have p204 := glue (f:=lineB) (l:=0) (a:=198) (b:=6) p198 x198
  have p210 := glue (f:=lineB) (l:=0) (a:=204) (b:=6) p204 x204
  have p213 := glue (f:=lineB) (l:=0) (a:=210) (b:=3) p210 x210
  exact p213
end Gem
