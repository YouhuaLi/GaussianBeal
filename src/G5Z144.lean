import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work144 : column 144=true := by decide +kernel
theorem work145 : column 145=true := by decide +kernel
theorem work146 : column 146=true := by decide +kernel
theorem work147 : column 147=true := by decide +kernel
theorem work148 : column 148=true := by decide +kernel
theorem work149 : column 149=true := by decide +kernel
theorem work150 : column 150=true := by decide +kernel
theorem work151 : column 151=true := by decide +kernel
theorem work152 : column 152=true := by decide +kernel
theorem work153 : column 153=true := by decide +kernel
theorem work154 : column 154=true := by decide +kernel
theorem work155 : column 155=true := by decide +kernel
theorem work156 : column 156=true := by decide +kernel
theorem work157 : column 157=true := by decide +kernel
theorem work158 : column 158=true := by decide +kernel
theorem work159 : column 159=true := by decide +kernel
theorem work160 : column 160=true := by decide +kernel
theorem work161 : column 161=true := by decide +kernel
theorem work162 : column 162=true := by decide +kernel
theorem work163 : column 163=true := by decide +kernel
theorem work164 : column 164=true := by decide +kernel
theorem work165 : column 165=true := by decide +kernel
theorem work166 : column 166=true := by decide +kernel
theorem work167 : column 167=true := by decide +kernel
theorem batch144 : spanB column 144 24=true := by
  simp only [spanB,Nat.reduceAdd,work144,work145,work146,work147,work148,work149,work150,work151,work152,work153,work154,work155,work156,work157,work158,work159,work160,work161,work162,work163,work164,work165,work166,work167,Bool.and_true]
end Grid335
