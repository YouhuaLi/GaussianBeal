import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work96 : column 96=true := by decide +kernel
theorem work97 : column 97=true := by decide +kernel
theorem work98 : column 98=true := by decide +kernel
theorem work99 : column 99=true := by decide +kernel
theorem work100 : column 100=true := by decide +kernel
theorem work101 : column 101=true := by decide +kernel
theorem work102 : column 102=true := by decide +kernel
theorem work103 : column 103=true := by decide +kernel
theorem work104 : column 104=true := by decide +kernel
theorem work105 : column 105=true := by decide +kernel
theorem work106 : column 106=true := by decide +kernel
theorem work107 : column 107=true := by decide +kernel
theorem work108 : column 108=true := by decide +kernel
theorem work109 : column 109=true := by decide +kernel
theorem work110 : column 110=true := by decide +kernel
theorem work111 : column 111=true := by decide +kernel
theorem work112 : column 112=true := by decide +kernel
theorem work113 : column 113=true := by decide +kernel
theorem work114 : column 114=true := by decide +kernel
theorem work115 : column 115=true := by decide +kernel
theorem work116 : column 116=true := by decide +kernel
theorem work117 : column 117=true := by decide +kernel
theorem work118 : column 118=true := by decide +kernel
theorem work119 : column 119=true := by decide +kernel
theorem batch96 : spanB column 96 24=true := by
  simp only [spanB,Nat.reduceAdd,work96,work97,work98,work99,work100,work101,work102,work103,work104,work105,work106,work107,work108,work109,work110,work111,work112,work113,work114,work115,work116,work117,work118,work119,Bool.and_true]
end Grid335
