import Mathlib.Tactic.IntervalCases
import Q5Ray
import Q5Pad13
namespace Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem edge13 : edge pad13 13 = true := by decide +kernel
theorem face13J0L0 : spanB (fun c => plane pad13 13 c 0 1) 0 4 = true := by decide +kernel
theorem face13J0L4 : spanB (fun c => plane pad13 13 c 0 1) 4 4 = true := by decide +kernel
theorem face13J0L8 : spanB (fun c => plane pad13 13 c 0 1) 8 4 = true := by decide +kernel
theorem face13J0L12 : spanB (fun c => plane pad13 13 c 0 1) 12 1 = true := by decide +kernel
theorem slab13J0 : slab pad13 13 0 1=true := (mergeSpan (mergeSpan (mergeSpan face13J0L0 face13J0L4) face13J0L8) face13J0L12)
theorem face13J1L0 : spanB (fun c => plane pad13 13 c 1 1) 0 4 = true := by decide +kernel
theorem face13J1L4 : spanB (fun c => plane pad13 13 c 1 1) 4 4 = true := by decide +kernel
theorem face13J1L8 : spanB (fun c => plane pad13 13 c 1 1) 8 4 = true := by decide +kernel
theorem face13J1L12 : spanB (fun c => plane pad13 13 c 1 1) 12 1 = true := by decide +kernel
theorem slab13J1 : slab pad13 13 1 1=true := (mergeSpan (mergeSpan (mergeSpan face13J1L0 face13J1L4) face13J1L8) face13J1L12)
theorem face13J2L0 : spanB (fun c => plane pad13 13 c 2 1) 0 4 = true := by decide +kernel
theorem face13J2L4 : spanB (fun c => plane pad13 13 c 2 1) 4 4 = true := by decide +kernel
theorem face13J2L8 : spanB (fun c => plane pad13 13 c 2 1) 8 4 = true := by decide +kernel
theorem face13J2L12 : spanB (fun c => plane pad13 13 c 2 1) 12 1 = true := by decide +kernel
theorem slab13J2 : slab pad13 13 2 1=true := (mergeSpan (mergeSpan (mergeSpan face13J2L0 face13J2L4) face13J2L8) face13J2L12)
theorem face13J3L0 : spanB (fun c => plane pad13 13 c 3 1) 0 4 = true := by decide +kernel
theorem face13J3L4 : spanB (fun c => plane pad13 13 c 3 1) 4 4 = true := by decide +kernel
theorem face13J3L8 : spanB (fun c => plane pad13 13 c 3 1) 8 4 = true := by decide +kernel
theorem face13J3L12 : spanB (fun c => plane pad13 13 c 3 1) 12 1 = true := by decide +kernel
theorem slab13J3 : slab pad13 13 3 1=true := (mergeSpan (mergeSpan (mergeSpan face13J3L0 face13J3L4) face13J3L8) face13J3L12)
theorem face13J4L0 : spanB (fun c => plane pad13 13 c 4 1) 0 4 = true := by decide +kernel
theorem face13J4L4 : spanB (fun c => plane pad13 13 c 4 1) 4 4 = true := by decide +kernel
theorem face13J4L8 : spanB (fun c => plane pad13 13 c 4 1) 8 4 = true := by decide +kernel
theorem face13J4L12 : spanB (fun c => plane pad13 13 c 4 1) 12 1 = true := by decide +kernel
theorem slab13J4 : slab pad13 13 4 1=true := (mergeSpan (mergeSpan (mergeSpan face13J4L0 face13J4L4) face13J4L8) face13J4L12)
theorem face13J5L0 : spanB (fun c => plane pad13 13 c 5 1) 0 4 = true := by decide +kernel
theorem face13J5L4 : spanB (fun c => plane pad13 13 c 5 1) 4 4 = true := by decide +kernel
theorem face13J5L8 : spanB (fun c => plane pad13 13 c 5 1) 8 4 = true := by decide +kernel
theorem face13J5L12 : spanB (fun c => plane pad13 13 c 5 1) 12 1 = true := by decide +kernel
theorem slab13J5 : slab pad13 13 5 1=true := (mergeSpan (mergeSpan (mergeSpan face13J5L0 face13J5L4) face13J5L8) face13J5L12)
theorem face13J6L0 : spanB (fun c => plane pad13 13 c 6 1) 0 4 = true := by decide +kernel
theorem face13J6L4 : spanB (fun c => plane pad13 13 c 6 1) 4 4 = true := by decide +kernel
theorem face13J6L8 : spanB (fun c => plane pad13 13 c 6 1) 8 4 = true := by decide +kernel
theorem face13J6L12 : spanB (fun c => plane pad13 13 c 6 1) 12 1 = true := by decide +kernel
theorem slab13J6 : slab pad13 13 6 1=true := (mergeSpan (mergeSpan (mergeSpan face13J6L0 face13J6L4) face13J6L8) face13J6L12)
theorem face13J7L0 : spanB (fun c => plane pad13 13 c 7 1) 0 4 = true := by decide +kernel
theorem face13J7L4 : spanB (fun c => plane pad13 13 c 7 1) 4 4 = true := by decide +kernel
theorem face13J7L8 : spanB (fun c => plane pad13 13 c 7 1) 8 4 = true := by decide +kernel
theorem face13J7L12 : spanB (fun c => plane pad13 13 c 7 1) 12 1 = true := by decide +kernel
theorem slab13J7 : slab pad13 13 7 1=true := (mergeSpan (mergeSpan (mergeSpan face13J7L0 face13J7L4) face13J7L8) face13J7L12)
theorem face13J8L0 : spanB (fun c => plane pad13 13 c 8 1) 0 4 = true := by decide +kernel
theorem face13J8L4 : spanB (fun c => plane pad13 13 c 8 1) 4 4 = true := by decide +kernel
theorem face13J8L8 : spanB (fun c => plane pad13 13 c 8 1) 8 4 = true := by decide +kernel
theorem face13J8L12 : spanB (fun c => plane pad13 13 c 8 1) 12 1 = true := by decide +kernel
theorem slab13J8 : slab pad13 13 8 1=true := (mergeSpan (mergeSpan (mergeSpan face13J8L0 face13J8L4) face13J8L8) face13J8L12)
theorem face13J9L0 : spanB (fun c => plane pad13 13 c 9 1) 0 4 = true := by decide +kernel
theorem face13J9L4 : spanB (fun c => plane pad13 13 c 9 1) 4 4 = true := by decide +kernel
theorem face13J9L8 : spanB (fun c => plane pad13 13 c 9 1) 8 4 = true := by decide +kernel
theorem face13J9L12 : spanB (fun c => plane pad13 13 c 9 1) 12 1 = true := by decide +kernel
theorem slab13J9 : slab pad13 13 9 1=true := (mergeSpan (mergeSpan (mergeSpan face13J9L0 face13J9L4) face13J9L8) face13J9L12)
theorem face13J10L0 : spanB (fun c => plane pad13 13 c 10 1) 0 4 = true := by decide +kernel
theorem face13J10L4 : spanB (fun c => plane pad13 13 c 10 1) 4 4 = true := by decide +kernel
theorem face13J10L8 : spanB (fun c => plane pad13 13 c 10 1) 8 4 = true := by decide +kernel
theorem face13J10L12 : spanB (fun c => plane pad13 13 c 10 1) 12 1 = true := by decide +kernel
theorem slab13J10 : slab pad13 13 10 1=true := (mergeSpan (mergeSpan (mergeSpan face13J10L0 face13J10L4) face13J10L8) face13J10L12)
theorem face13J11L0 : spanB (fun c => plane pad13 13 c 11 1) 0 4 = true := by decide +kernel
theorem face13J11L4 : spanB (fun c => plane pad13 13 c 11 1) 4 4 = true := by decide +kernel
theorem face13J11L8 : spanB (fun c => plane pad13 13 c 11 1) 8 4 = true := by decide +kernel
theorem face13J11L12 : spanB (fun c => plane pad13 13 c 11 1) 12 1 = true := by decide +kernel
theorem slab13J11 : slab pad13 13 11 1=true := (mergeSpan (mergeSpan (mergeSpan face13J11L0 face13J11L4) face13J11L8) face13J11L12)
theorem face13J12L0 : spanB (fun c => plane pad13 13 c 12 1) 0 4 = true := by decide +kernel
theorem face13J12L4 : spanB (fun c => plane pad13 13 c 12 1) 4 4 = true := by decide +kernel
theorem face13J12L8 : spanB (fun c => plane pad13 13 c 12 1) 8 4 = true := by decide +kernel
theorem face13J12L12 : spanB (fun c => plane pad13 13 c 12 1) 12 1 = true := by decide +kernel
theorem slab13J12 : slab pad13 13 12 1=true := (mergeSpan (mergeSpan (mergeSpan face13J12L0 face13J12L4) face13J12L8) face13J12L12)
theorem face13J13L0 : spanB (fun c => plane pad13 13 c 1 0) 0 4 = true := by decide +kernel
theorem face13J13L4 : spanB (fun c => plane pad13 13 c 1 0) 4 4 = true := by decide +kernel
theorem face13J13L8 : spanB (fun c => plane pad13 13 c 1 0) 8 4 = true := by decide +kernel
theorem face13J13L12 : spanB (fun c => plane pad13 13 c 1 0) 12 1 = true := by decide +kernel
theorem slab13J13 : slab pad13 13 1 0=true := (mergeSpan (mergeSpan (mergeSpan face13J13L0 face13J13L4) face13J13L8) face13J13L12)
theorem proj13 : projective pad13 13=true := by
  rw [projective,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨?_,slab13J13⟩,edge13⟩
  apply bySpan
  intro i hi
  interval_cases i
  · exact slab13J0
  · exact slab13J1
  · exact slab13J2
  · exact slab13J3
  · exact slab13J4
  · exact slab13J5
  · exact slab13J6
  · exact slab13J7
  · exact slab13J8
  · exact slab13J9
  · exact slab13J10
  · exact slab13J11
  · exact slab13J12
end Sieve335
