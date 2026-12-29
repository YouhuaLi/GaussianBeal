import IsoBox0
import IsoBox1
import IsoBox2
import IsoBox3

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 2400
namespace SmallBox
def boxes0 : List Data := [bx0_0,bx0_1,bx0_2,bx0_3,bx0_4,bx0_5,bx0_6,bx0_7,bx0_8,bx0_9,bx0_10,bx0_11,bx0_12,bx0_13,bx0_14,bx0_15,bx0_16,bx0_17,bx0_18,bx0_19,bx0_20,bx0_21,bx0_22,bx0_23,bx0_24,bx0_25,bx0_26,bx0_27,bx0_28,bx0_29,bx0_30,bx0_31,bx0_32,bx0_33,bx0_34,bx0_35,bx0_36,bx0_37]
theorem all0 : (boxes0).all (verify .plain 512) = true := by
  simp only [boxes0,List.all_cons,List.all_nil,Bool.and_self,okbx0_0,okbx0_1,okbx0_2,okbx0_3,okbx0_4,okbx0_5,okbx0_6,okbx0_7,okbx0_8,okbx0_9,okbx0_10,okbx0_11,okbx0_12,okbx0_13,okbx0_14,okbx0_15,okbx0_16,okbx0_17,okbx0_18,okbx0_19,okbx0_20,okbx0_21,okbx0_22,okbx0_23,okbx0_24,okbx0_25,okbx0_26,okbx0_27,okbx0_28,okbx0_29,okbx0_30,okbx0_31,okbx0_32,okbx0_33,okbx0_34,okbx0_35,okbx0_36,okbx0_37]
theorem initial0 : Covered .plain 18 (start .plain) := by
  exact final_box (s:=6) (by decide) (by decide) (by decide +kernel) all0
#print axioms initial0

def boxes1 : List Data := [bx1_0,bx1_1,bx1_2,bx1_3,bx1_4,bx1_5,bx1_6,bx1_7,bx1_8,bx1_9,bx1_10,bx1_11,bx1_12,bx1_13,bx1_14,bx1_15,bx1_16,bx1_17,bx1_18,bx1_19,bx1_20]
theorem all1 : (boxes1).all (verify .both 90) = true := by
  simp only [boxes1,List.all_cons,List.all_nil,Bool.and_self,okbx1_0,okbx1_1,okbx1_2,okbx1_3,okbx1_4,okbx1_5,okbx1_6,okbx1_7,okbx1_8,okbx1_9,okbx1_10,okbx1_11,okbx1_12,okbx1_13,okbx1_14,okbx1_15,okbx1_16,okbx1_17,okbx1_18,okbx1_19,okbx1_20]
theorem initial1 : Covered .both 13 (start .both) := by
  exact final_box (s:=4) (by decide) (by decide) (by decide +kernel) all1
#print axioms initial1

def boxes2 : List Data := [bx2_0,bx2_1,bx2_2,bx2_3,bx2_4,bx2_5,bx2_6,bx2_7,bx2_8,bx2_9,bx2_10,bx2_11,bx2_12,bx2_13,bx2_14,bx2_15,bx2_16,bx2_17,bx2_18,bx2_19,bx2_20]
theorem all2 : (boxes2).all (verify .split 181) = true := by
  simp only [boxes2,List.all_cons,List.all_nil,Bool.and_self,okbx2_0,okbx2_1,okbx2_2,okbx2_3,okbx2_4,okbx2_5,okbx2_6,okbx2_7,okbx2_8,okbx2_9,okbx2_10,okbx2_11,okbx2_12,okbx2_13,okbx2_14,okbx2_15,okbx2_16,okbx2_17,okbx2_18,okbx2_19,okbx2_20]
theorem initial2 : Covered .split 15 (start .split) := by
  exact final_box (s:=4) (by decide) (by decide) (by decide +kernel) all2
#print axioms initial2

end SmallBox
end GB355.Isogeny
