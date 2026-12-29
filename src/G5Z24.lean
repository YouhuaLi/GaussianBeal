import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work24 : column 24=true := by decide +kernel
theorem work25 : column 25=true := by decide +kernel
theorem work26 : column 26=true := by decide +kernel
theorem work27 : column 27=true := by decide +kernel
theorem work28 : column 28=true := by decide +kernel
theorem work29 : column 29=true := by decide +kernel
theorem work30 : column 30=true := by decide +kernel
theorem work31 : column 31=true := by decide +kernel
theorem work32 : column 32=true := by decide +kernel
theorem work33 : column 33=true := by decide +kernel
theorem work34 : column 34=true := by decide +kernel
theorem work35 : column 35=true := by decide +kernel
theorem work36 : column 36=true := by decide +kernel
theorem work37 : column 37=true := by decide +kernel
theorem work38 : column 38=true := by decide +kernel
theorem work39 : column 39=true := by decide +kernel
theorem work40 : column 40=true := by decide +kernel
theorem work41 : column 41=true := by decide +kernel
theorem work42 : column 42=true := by decide +kernel
theorem work43 : column 43=true := by decide +kernel
theorem work44 : column 44=true := by decide +kernel
theorem work45 : column 45=true := by decide +kernel
theorem work46 : column 46=true := by decide +kernel
theorem work47 : column 47=true := by decide +kernel
theorem batch24 : spanB column 24 24=true := by
  simp only [spanB,Nat.reduceAdd,work24,work25,work26,work27,work28,work29,work30,work31,work32,work33,work34,work35,work36,work37,work38,work39,work40,work41,work42,work43,work44,work45,work46,work47,Bool.and_true]
end Grid335
