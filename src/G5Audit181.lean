import Q5Ray
import G5Field181
namespace Grid335
open Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem powers181 : powers field181=true := by decide +kernel
theorem test181I0 : spanB (rowOk field181) 0 30=true := by decide +kernel
theorem test181I30 : spanB (rowOk field181) 30 30=true := by decide +kernel
theorem test181I60 : spanB (rowOk field181) 60 30=true := by decide +kernel
theorem test181I90 : spanB (rowOk field181) 90 30=true := by decide +kernel
theorem test181I120 : spanB (rowOk field181) 120 30=true := by decide +kernel
theorem test181I150 : spanB (rowOk field181) 150 30=true := by decide +kernel
theorem test181I180 : spanB (rowOk field181) 180 1=true := by decide +kernel
theorem audit181 : audited field181 := ⟨powers181,(mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan (mergeSpan test181I0 test181I30) test181I60) test181I90) test181I120) test181I150) test181I180)⟩
end Grid335
