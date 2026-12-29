import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work48 : column 48=true := by decide +kernel
theorem work49 : column 49=true := by decide +kernel
theorem work50 : column 50=true := by decide +kernel
theorem work51 : column 51=true := by decide +kernel
theorem work52 : column 52=true := by decide +kernel
theorem work53 : column 53=true := by decide +kernel
theorem work54 : column 54=true := by decide +kernel
theorem work55 : column 55=true := by decide +kernel
theorem work56 : column 56=true := by decide +kernel
theorem work57 : column 57=true := by decide +kernel
theorem work58 : column 58=true := by decide +kernel
theorem work59 : column 59=true := by decide +kernel
theorem work60 : column 60=true := by decide +kernel
theorem work61 : column 61=true := by decide +kernel
theorem work62 : column 62=true := by decide +kernel
theorem work63 : column 63=true := by decide +kernel
theorem work64 : column 64=true := by decide +kernel
theorem work65 : column 65=true := by decide +kernel
theorem work66 : column 66=true := by decide +kernel
theorem work67 : column 67=true := by decide +kernel
theorem work68 : column 68=true := by decide +kernel
theorem work69 : column 69=true := by decide +kernel
theorem work70 : column 70=true := by decide +kernel
theorem work71 : column 71=true := by decide +kernel
theorem batch48 : spanB column 48 24=true := by
  simp only [spanB,Nat.reduceAdd,work48,work49,work50,work51,work52,work53,work54,work55,work56,work57,work58,work59,work60,work61,work62,work63,work64,work65,work66,work67,work68,work69,work70,work71,Bool.and_true]
end Grid335
