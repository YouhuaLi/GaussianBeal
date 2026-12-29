import TwinMatrix0
import TwinMatrix1
import TwinMatrix2
namespace Twin.Tri
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000

def gs := [gate0,gate1,gate2,gate3,gate4,gate5,gate6,gate7]
theorem okAll : gs.all valid = true := by
  simp only [gs,List.all_cons,List.all_nil,gateOK0,gateOK1,gateOK2,gateOK3,gateOK4,gateOK5,gateOK6,gateOK7,Bool.and_true]

theorem clear0 : block0.all (clearLine gs) = true := by decide +kernel
theorem clear1 : block1.all (clearLine gs) = true := by decide +kernel
theorem clear2 : block2.all (clearLine gs) = true := by decide +kernel
theorem clear3 : block3.all (clearLine gs) = true := by decide +kernel
theorem clear4 : block4.all (clearLine gs) = true := by decide +kernel
theorem clear5 : block5.all (clearLine gs) = true := by decide +kernel
theorem clear6 : block6.all (clearLine gs) = true := by decide +kernel
theorem clear7 : block7.all (clearLine gs) = true := by decide +kernel
theorem clear8 : block8.all (clearLine gs) = true := by decide +kernel
theorem clear9 : block9.all (clearLine gs) = true := by decide +kernel
theorem clear10 : block10.all (clearLine gs) = true := by decide +kernel
theorem clear11 : block11.all (clearLine gs) = true := by decide +kernel
theorem clear12 : block12.all (clearLine gs) = true := by decide +kernel
theorem clear13 : block13.all (clearLine gs) = true := by decide +kernel
theorem clear14 : block14.all (clearLine gs) = true := by decide +kernel
theorem clear15 : block15.all (clearLine gs) = true := by decide +kernel
theorem clear16 : block16.all (clearLine gs) = true := by decide +kernel
theorem clear17 : block17.all (clearLine gs) = true := by decide +kernel
theorem clear18 : block18.all (clearLine gs) = true := by decide +kernel
theorem clear19 : block19.all (clearLine gs) = true := by decide +kernel
theorem clear20 : block20.all (clearLine gs) = true := by decide +kernel
theorem clear21 : block21.all (clearLine gs) = true := by decide +kernel
theorem clear22 : block22.all (clearLine gs) = true := by decide +kernel
theorem clear23 : block23.all (clearLine gs) = true := by decide +kernel
theorem clear24 : block24.all (clearLine gs) = true := by decide +kernel
theorem clear25 : block25.all (clearLine gs) = true := by decide +kernel
theorem clear26 : block26.all (clearLine gs) = true := by decide +kernel
theorem clear27 : block27.all (clearLine gs) = true := by decide +kernel
theorem clear28 : block28.all (clearLine gs) = true := by decide +kernel
theorem clear29 : block29.all (clearLine gs) = true := by decide +kernel
theorem clear30 : block30.all (clearLine gs) = true := by decide +kernel

theorem verified : pool.all (clearLine gs) = true := by
  simp only [pool,blocks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,clear13,clear14,clear15,clear16,clear17,clear18,clear19,clear20,clear21,clear22,clear23,clear24,clear25,clear26,clear27,clear28,clear29,clear30,Bool.and_true]

#print axioms verified
end Twin.Tri
