import IsoInitial
import IsoData0
import IsoData1
import IsoData2
import IsoData3
import IsoData4
import IsoData5
import IsoData6
import IsoData7
import IsoData8
import IsoData9
import IsoData10
import IsoData11
import IsoData12
import IsoData13
import IsoData14
import IsoData15
import IsoData16
import IsoData17
import IsoData18
import IsoData19
import IsoData20
import IsoData21
import IsoData22
import IsoData23
import IsoData24
import IsoData25
import IsoData26
import IsoData27
import IsoData28

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 2400

namespace Reverse

def ys0_1 : List Qx := ys0_1_0
def arcs0_1 : List Arc := arcs0_1_0
theorem lev0_1 : Covered .plain 19 ys0_1 := by
  exact larger (es:=arcs0_1) SmallBox.initial0 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev0_1
def ys0_2 : List Qx := ys0_2_0
def arcs0_2 : List Arc := arcs0_2_0
theorem lev0_2 : Covered .plain 20 ys0_2 := by
  exact larger (es:=arcs0_2) lev0_1 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev0_2
def ys0_3 : List Qx := ys0_3_0
def arcs0_3 : List Arc := arcs0_3_0
theorem lev0_3 : Covered .plain 28 ys0_3 := by
  exact larger (es:=arcs0_3) lev0_2 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev0_3
def ys0_4 : List Qx := ys0_4_0 ++ ys0_4_1
def arcs0_4 : List Arc := arcs0_4_0
theorem lev0_4 : Covered .plain 62 ys0_4 := by
  exact larger (es:=arcs0_4) lev0_3 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev0_4
def ys0_5 : List Qx := ys0_5_0 ++ ys0_5_1 ++ ys0_5_2 ++ ys0_5_3 ++ ys0_5_4 ++ ys0_5_5 ++ ys0_5_6
def arcs0_5 : List Arc := arcs0_5_0 ++ arcs0_5_1
theorem lev0_5 : Covered .plain 214 ys0_5 := by
  exact larger (es:=arcs0_5) lev0_4 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev0_5
def ys0_6 : List Qx := ys0_6_0 ++ ys0_6_1 ++ ys0_6_2 ++ ys0_6_3 ++ ys0_6_4 ++ ys0_6_5 ++ ys0_6_6 ++ ys0_6_7 ++ ys0_6_8 ++ ys0_6_9 ++ ys0_6_10 ++ ys0_6_11 ++ ys0_6_12 ++ ys0_6_13 ++ ys0_6_14 ++ ys0_6_15 ++ ys0_6_16 ++ ys0_6_17 ++ ys0_6_18 ++ ys0_6_19 ++ ys0_6_20 ++ ys0_6_21 ++ ys0_6_22 ++ ys0_6_23 ++ ys0_6_24 ++ ys0_6_25 ++ ys0_6_26
def arcs0_6 : List Arc := arcs0_6_0 ++ arcs0_6_1 ++ arcs0_6_2 ++ arcs0_6_3 ++ arcs0_6_4 ++ arcs0_6_5 ++ arcs0_6_6 ++ arcs0_6_7 ++ arcs0_6_8 ++ arcs0_6_9 ++ arcs0_6_10 ++ arcs0_6_11 ++ arcs0_6_12 ++ arcs0_6_13 ++ arcs0_6_14 ++ arcs0_6_15 ++ arcs0_6_16 ++ arcs0_6_17 ++ arcs0_6_18 ++ arcs0_6_19 ++ arcs0_6_20 ++ arcs0_6_21 ++ arcs0_6_22 ++ arcs0_6_23
theorem lev0_6 : Covered .plain 900 ys0_6 := by
  exact larger (es:=arcs0_6) lev0_5 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev0_6
def ys1_1 : List Qx := ys1_1_0
def arcs1_1 : List Arc := arcs1_1_0
theorem lev1_1 : Covered .both 13 ys1_1 := by
  exact larger (es:=arcs1_1) SmallBox.initial1 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev1_1
def ys1_2 : List Qx := ys1_2_0
def arcs1_2 : List Arc := arcs1_2_0
theorem lev1_2 : Covered .both 15 ys1_2 := by
  exact larger (es:=arcs1_2) lev1_1 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev1_2
def ys1_3 : List Qx := ys1_3_0
def arcs1_3 : List Arc := arcs1_3_0
theorem lev1_3 : Covered .both 22 ys1_3 := by
  exact larger (es:=arcs1_3) lev1_2 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev1_3
def ys1_4 : List Qx := ys1_4_0
def arcs1_4 : List Arc := arcs1_4_0
theorem lev1_4 : Covered .both 56 ys1_4 := by
  exact larger (es:=arcs1_4) lev1_3 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev1_4
def ys1_5 : List Qx := ys1_5_0
def arcs1_5 : List Arc := arcs1_5_0
theorem lev1_5 : Covered .both 210 ys1_5 := by
  exact larger (es:=arcs1_5) lev1_4 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev1_5
def ys1_6 : List Qx := ys1_6_0 ++ ys1_6_1
def arcs1_6 : List Arc := arcs1_6_0
theorem lev1_6 : Covered .both 900 ys1_6 := by
  exact larger (es:=arcs1_6) lev1_5 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev1_6
def ys2_1 : List Qx := ys2_1_0
def arcs2_1 : List Arc := arcs2_1_0
theorem lev2_1 : Covered .split 15 ys2_1 := by
  exact larger (es:=arcs2_1) SmallBox.initial2 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev2_1
def ys2_2 : List Qx := ys2_2_0
def arcs2_2 : List Arc := arcs2_2_0
theorem lev2_2 : Covered .split 17 ys2_2 := by
  exact larger (es:=arcs2_2) lev2_1 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev2_2
def ys2_3 : List Qx := ys2_3_0
def arcs2_3 : List Arc := arcs2_3_0
theorem lev2_3 : Covered .split 25 ys2_3 := by
  exact larger (es:=arcs2_3) lev2_2 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev2_3
def ys2_4 : List Qx := ys2_4_0
def arcs2_4 : List Arc := arcs2_4_0
theorem lev2_4 : Covered .split 59 ys2_4 := by
  exact larger (es:=arcs2_4) lev2_3 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev2_4
def ys2_5 : List Qx := ys2_5_0
def arcs2_5 : List Arc := arcs2_5_0
theorem lev2_5 : Covered .split 212 ys2_5 := by
  exact larger (es:=arcs2_5) lev2_4 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev2_5
def ys2_6 : List Qx := ys2_6_0
def arcs2_6 : List Arc := arcs2_6_0
theorem lev2_6 : Covered .split 900 ys2_6 := by
  exact larger (es:=arcs2_6) lev2_5 (by decide) (by decide +kernel) (by decide +kernel)
#print axioms lev2_6

end Reverse
end GB355.Isogeny
