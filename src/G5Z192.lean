import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work192 : column 192=true := by decide +kernel
theorem work193 : column 193=true := by decide +kernel
theorem work194 : column 194=true := by decide +kernel
theorem work195 : column 195=true := by decide +kernel
theorem work196 : column 196=true := by decide +kernel
theorem work197 : column 197=true := by decide +kernel
theorem work198 : column 198=true := by decide +kernel
theorem work199 : column 199=true := by decide +kernel
theorem work200 : column 200=true := by decide +kernel
theorem work201 : column 201=true := by decide +kernel
theorem work202 : column 202=true := by decide +kernel
theorem work203 : column 203=true := by decide +kernel
theorem work204 : column 204=true := by decide +kernel
theorem work205 : column 205=true := by decide +kernel
theorem work206 : column 206=true := by decide +kernel
theorem work207 : column 207=true := by decide +kernel
theorem work208 : column 208=true := by decide +kernel
theorem work209 : column 209=true := by decide +kernel
theorem work210 : column 210=true := by decide +kernel
theorem work211 : column 211=true := by decide +kernel
theorem work212 : column 212=true := by decide +kernel
theorem work213 : column 213=true := by decide +kernel
theorem work214 : column 214=true := by decide +kernel
theorem work215 : column 215=true := by decide +kernel
theorem batch192 : spanB column 192 24=true := by
  simp only [spanB,Nat.reduceAdd,work192,work193,work194,work195,work196,work197,work198,work199,work200,work201,work202,work203,work204,work205,work206,work207,work208,work209,work210,work211,work212,work213,work214,work215,Bool.and_true]
end Grid335
