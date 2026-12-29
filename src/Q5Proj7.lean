import Mathlib.Tactic.IntervalCases
import Q5Ray
import Q5Pad7
namespace Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem edge7 : edge pad7 7 = true := by decide +kernel
theorem face7J0L0 : spanB (fun c => plane pad7 7 c 0 1) 0 7 = true := by decide +kernel
theorem slab7J0 : slab pad7 7 0 1=true := face7J0L0
theorem face7J1L0 : spanB (fun c => plane pad7 7 c 1 1) 0 7 = true := by decide +kernel
theorem slab7J1 : slab pad7 7 1 1=true := face7J1L0
theorem face7J2L0 : spanB (fun c => plane pad7 7 c 2 1) 0 7 = true := by decide +kernel
theorem slab7J2 : slab pad7 7 2 1=true := face7J2L0
theorem face7J3L0 : spanB (fun c => plane pad7 7 c 3 1) 0 7 = true := by decide +kernel
theorem slab7J3 : slab pad7 7 3 1=true := face7J3L0
theorem face7J4L0 : spanB (fun c => plane pad7 7 c 4 1) 0 7 = true := by decide +kernel
theorem slab7J4 : slab pad7 7 4 1=true := face7J4L0
theorem face7J5L0 : spanB (fun c => plane pad7 7 c 5 1) 0 7 = true := by decide +kernel
theorem slab7J5 : slab pad7 7 5 1=true := face7J5L0
theorem face7J6L0 : spanB (fun c => plane pad7 7 c 6 1) 0 7 = true := by decide +kernel
theorem slab7J6 : slab pad7 7 6 1=true := face7J6L0
theorem face7J7L0 : spanB (fun c => plane pad7 7 c 1 0) 0 7 = true := by decide +kernel
theorem slab7J7 : slab pad7 7 1 0=true := face7J7L0
theorem proj7 : projective pad7 7=true := by
  rw [projective,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨?_,slab7J7⟩,edge7⟩
  apply bySpan
  intro i hi
  interval_cases i
  · exact slab7J0
  · exact slab7J1
  · exact slab7J2
  · exact slab7J3
  · exact slab7J4
  · exact slab7J5
  · exact slab7J6
end Sieve335
