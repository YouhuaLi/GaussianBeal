import Q5Ray
import G5Field281
namespace Grid335
open Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem powers281 : powers field281=true := by decide +kernel
theorem test281I0 : spanB (rowOk field281) 0 19=true := by decide +kernel
theorem test281I19 : spanB (rowOk field281) 19 19=true := by decide +kernel
theorem test281I38 : spanB (rowOk field281) 38 19=true := by decide +kernel
theorem test281I57 : spanB (rowOk field281) 57 19=true := by decide +kernel
theorem test281I76 : spanB (rowOk field281) 76 19=true := by decide +kernel
theorem test281I95 : spanB (rowOk field281) 95 19=true := by decide +kernel
theorem test281I114 : spanB (rowOk field281) 114 19=true := by decide +kernel
theorem test281I133 : spanB (rowOk field281) 133 19=true := by decide +kernel
theorem test281I152 : spanB (rowOk field281) 152 19=true := by decide +kernel
theorem test281I171 : spanB (rowOk field281) 171 19=true := by decide +kernel
theorem test281I190 : spanB (rowOk field281) 190 19=true := by decide +kernel
theorem test281I209 : spanB (rowOk field281) 209 19=true := by decide +kernel
theorem test281I228 : spanB (rowOk field281) 228 19=true := by decide +kernel
theorem test281I247 : spanB (rowOk field281) 247 19=true := by decide +kernel
theorem test281I266 : spanB (rowOk field281) 266 15=true := by decide +kernel
theorem audit281 : audited field281 := ⟨powers281,(mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan test281I0 test281I19) test281I38) test281I57) test281I76) test281I95) test281I114) test281I133) test281I152) test281I171) test281I190) test281I209) test281I228) test281I247) test281I266)⟩
end Grid335
