import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work120 : column 120=true := by decide +kernel
theorem work121 : column 121=true := by decide +kernel
theorem work122 : column 122=true := by decide +kernel
theorem work123 : column 123=true := by decide +kernel
theorem work124 : column 124=true := by decide +kernel
theorem work125 : column 125=true := by decide +kernel
theorem work126 : column 126=true := by decide +kernel
theorem work127 : column 127=true := by decide +kernel
theorem work128 : column 128=true := by decide +kernel
theorem work129 : column 129=true := by decide +kernel
theorem work130 : column 130=true := by decide +kernel
theorem work131 : column 131=true := by decide +kernel
theorem work132 : column 132=true := by decide +kernel
theorem work133 : column 133=true := by decide +kernel
theorem work134 : column 134=true := by decide +kernel
theorem work135 : column 135=true := by decide +kernel
theorem work136 : column 136=true := by decide +kernel
theorem work137 : column 137=true := by decide +kernel
theorem work138 : column 138=true := by decide +kernel
theorem work139 : column 139=true := by decide +kernel
theorem work140 : column 140=true := by decide +kernel
theorem work141 : column 141=true := by decide +kernel
theorem work142 : column 142=true := by decide +kernel
theorem work143 : column 143=true := by decide +kernel
theorem batch120 : spanB column 120 24=true := by
  simp only [spanB,Nat.reduceAdd,work120,work121,work122,work123,work124,work125,work126,work127,work128,work129,work130,work131,work132,work133,work134,work135,work136,work137,work138,work139,work140,work141,work142,work143,Bool.and_true]
end Grid335
