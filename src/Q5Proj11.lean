import Mathlib.Tactic.IntervalCases
import Q5Ray
import Q5Pad11
namespace Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem edge11 : edge pad11 11 = true := by decide +kernel
theorem face11J0L0 : spanB (fun c => plane pad11 11 c 0 1) 0 5 = true := by decide +kernel
theorem face11J0L5 : spanB (fun c => plane pad11 11 c 0 1) 5 5 = true := by decide +kernel
theorem face11J0L10 : spanB (fun c => plane pad11 11 c 0 1) 10 1 = true := by decide +kernel
theorem slab11J0 : slab pad11 11 0 1=true := (mergeSpan (mergeSpan face11J0L0 face11J0L5) face11J0L10)
theorem face11J1L0 : spanB (fun c => plane pad11 11 c 1 1) 0 5 = true := by decide +kernel
theorem face11J1L5 : spanB (fun c => plane pad11 11 c 1 1) 5 5 = true := by decide +kernel
theorem face11J1L10 : spanB (fun c => plane pad11 11 c 1 1) 10 1 = true := by decide +kernel
theorem slab11J1 : slab pad11 11 1 1=true := (mergeSpan (mergeSpan face11J1L0 face11J1L5) face11J1L10)
theorem face11J2L0 : spanB (fun c => plane pad11 11 c 2 1) 0 5 = true := by decide +kernel
theorem face11J2L5 : spanB (fun c => plane pad11 11 c 2 1) 5 5 = true := by decide +kernel
theorem face11J2L10 : spanB (fun c => plane pad11 11 c 2 1) 10 1 = true := by decide +kernel
theorem slab11J2 : slab pad11 11 2 1=true := (mergeSpan (mergeSpan face11J2L0 face11J2L5) face11J2L10)
theorem face11J3L0 : spanB (fun c => plane pad11 11 c 3 1) 0 5 = true := by decide +kernel
theorem face11J3L5 : spanB (fun c => plane pad11 11 c 3 1) 5 5 = true := by decide +kernel
theorem face11J3L10 : spanB (fun c => plane pad11 11 c 3 1) 10 1 = true := by decide +kernel
theorem slab11J3 : slab pad11 11 3 1=true := (mergeSpan (mergeSpan face11J3L0 face11J3L5) face11J3L10)
theorem face11J4L0 : spanB (fun c => plane pad11 11 c 4 1) 0 5 = true := by decide +kernel
theorem face11J4L5 : spanB (fun c => plane pad11 11 c 4 1) 5 5 = true := by decide +kernel
theorem face11J4L10 : spanB (fun c => plane pad11 11 c 4 1) 10 1 = true := by decide +kernel
theorem slab11J4 : slab pad11 11 4 1=true := (mergeSpan (mergeSpan face11J4L0 face11J4L5) face11J4L10)
theorem face11J5L0 : spanB (fun c => plane pad11 11 c 5 1) 0 5 = true := by decide +kernel
theorem face11J5L5 : spanB (fun c => plane pad11 11 c 5 1) 5 5 = true := by decide +kernel
theorem face11J5L10 : spanB (fun c => plane pad11 11 c 5 1) 10 1 = true := by decide +kernel
theorem slab11J5 : slab pad11 11 5 1=true := (mergeSpan (mergeSpan face11J5L0 face11J5L5) face11J5L10)
theorem face11J6L0 : spanB (fun c => plane pad11 11 c 6 1) 0 5 = true := by decide +kernel
theorem face11J6L5 : spanB (fun c => plane pad11 11 c 6 1) 5 5 = true := by decide +kernel
theorem face11J6L10 : spanB (fun c => plane pad11 11 c 6 1) 10 1 = true := by decide +kernel
theorem slab11J6 : slab pad11 11 6 1=true := (mergeSpan (mergeSpan face11J6L0 face11J6L5) face11J6L10)
theorem face11J7L0 : spanB (fun c => plane pad11 11 c 7 1) 0 5 = true := by decide +kernel
theorem face11J7L5 : spanB (fun c => plane pad11 11 c 7 1) 5 5 = true := by decide +kernel
theorem face11J7L10 : spanB (fun c => plane pad11 11 c 7 1) 10 1 = true := by decide +kernel
theorem slab11J7 : slab pad11 11 7 1=true := (mergeSpan (mergeSpan face11J7L0 face11J7L5) face11J7L10)
theorem face11J8L0 : spanB (fun c => plane pad11 11 c 8 1) 0 5 = true := by decide +kernel
theorem face11J8L5 : spanB (fun c => plane pad11 11 c 8 1) 5 5 = true := by decide +kernel
theorem face11J8L10 : spanB (fun c => plane pad11 11 c 8 1) 10 1 = true := by decide +kernel
theorem slab11J8 : slab pad11 11 8 1=true := (mergeSpan (mergeSpan face11J8L0 face11J8L5) face11J8L10)
theorem face11J9L0 : spanB (fun c => plane pad11 11 c 9 1) 0 5 = true := by decide +kernel
theorem face11J9L5 : spanB (fun c => plane pad11 11 c 9 1) 5 5 = true := by decide +kernel
theorem face11J9L10 : spanB (fun c => plane pad11 11 c 9 1) 10 1 = true := by decide +kernel
theorem slab11J9 : slab pad11 11 9 1=true := (mergeSpan (mergeSpan face11J9L0 face11J9L5) face11J9L10)
theorem face11J10L0 : spanB (fun c => plane pad11 11 c 10 1) 0 5 = true := by decide +kernel
theorem face11J10L5 : spanB (fun c => plane pad11 11 c 10 1) 5 5 = true := by decide +kernel
theorem face11J10L10 : spanB (fun c => plane pad11 11 c 10 1) 10 1 = true := by decide +kernel
theorem slab11J10 : slab pad11 11 10 1=true := (mergeSpan (mergeSpan face11J10L0 face11J10L5) face11J10L10)
theorem face11J11L0 : spanB (fun c => plane pad11 11 c 1 0) 0 5 = true := by decide +kernel
theorem face11J11L5 : spanB (fun c => plane pad11 11 c 1 0) 5 5 = true := by decide +kernel
theorem face11J11L10 : spanB (fun c => plane pad11 11 c 1 0) 10 1 = true := by decide +kernel
theorem slab11J11 : slab pad11 11 1 0=true := (mergeSpan (mergeSpan face11J11L0 face11J11L5) face11J11L10)
theorem proj11 : projective pad11 11=true := by
  rw [projective,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨?_,slab11J11⟩,edge11⟩
  apply bySpan
  intro i hi
  interval_cases i
  · exact slab11J0
  · exact slab11J1
  · exact slab11J2
  · exact slab11J3
  · exact slab11J4
  · exact slab11J5
  · exact slab11J6
  · exact slab11J7
  · exact slab11J8
  · exact slab11J9
  · exact slab11J10
end Sieve335
