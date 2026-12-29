import Q5Ray
import G5Field241
namespace Grid335
open Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem powers241 : powers field241=true := by decide +kernel
theorem test241I0 : spanB (rowOk field241) 0 22=true := by decide +kernel
theorem test241I22 : spanB (rowOk field241) 22 22=true := by decide +kernel
theorem test241I44 : spanB (rowOk field241) 44 22=true := by decide +kernel
theorem test241I66 : spanB (rowOk field241) 66 22=true := by decide +kernel
theorem test241I88 : spanB (rowOk field241) 88 22=true := by decide +kernel
theorem test241I110 : spanB (rowOk field241) 110 22=true := by decide +kernel
theorem test241I132 : spanB (rowOk field241) 132 22=true := by decide +kernel
theorem test241I154 : spanB (rowOk field241) 154 22=true := by decide +kernel
theorem test241I176 : spanB (rowOk field241) 176 22=true := by decide +kernel
theorem test241I198 : spanB (rowOk field241) 198 22=true := by decide +kernel
theorem test241I220 : spanB (rowOk field241) 220 21=true := by decide +kernel
theorem audit241 : audited field241 := ⟨powers241,(mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan test241I0 test241I22) test241I44) test241I66) test241I88) test241I110) test241I132) test241I154) test241I176) test241I198) test241I220)⟩
end Grid335
