import Q5Set
import Mathlib.Tactic.IntervalCases
namespace Sieve335
open QuinticScan
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem coarse : (grid 3).all (fun u => !seed u || more3.contains u)=true := by decide +kernel
theorem check4A0 : goodRow (more4 ++ more4.map opp) 4 0=true := by decide +kernel
theorem check4A1 : goodRow (more4 ++ more4.map opp) 4 1=true := by decide +kernel
theorem check4A2 : goodRow (more4 ++ more4.map opp) 4 2=true := by decide +kernel
theorem check4A3 : goodRow (more4 ++ more4.map opp) 4 3=true := by decide +kernel
theorem check4 (a : Nat) (ha : a<4) : goodRow (more4 ++ more4.map opp) 4 a=true := by
  interval_cases a
  · exact check4A0
  · exact check4A1
  · exact check4A2
  · exact check4A3
theorem check5A0 : goodRow more5 5 0=true := by decide +kernel
theorem check5A1 : goodRow more5 5 1=true := by decide +kernel
theorem check5A2 : goodRow more5 5 2=true := by decide +kernel
theorem check5A3 : goodRow more5 5 3=true := by decide +kernel
theorem check5A4 : goodRow more5 5 4=true := by decide +kernel
theorem check5 (a : Nat) (ha : a<5) : goodRow more5 5 a=true := by
  interval_cases a
  · exact check5A0
  · exact check5A1
  · exact check5A2
  · exact check5A3
  · exact check5A4
theorem checkLift0 : goodLift (0,1,1,0,0) more9=true := by decide +kernel
theorem checkLift1 : goodLift (0,2,2,0,0) more9=true := by decide +kernel
theorem checkLift2 : goodLift (1,0,1,2,1) more9=true := by decide +kernel
theorem checkLift3 : goodLift (1,1,2,2,1) more9=true := by decide +kernel
theorem checkLift4 : goodLift (2,0,2,1,2) more9=true := by decide +kernel
theorem checkLift5 : goodLift (2,2,1,1,2) more9=true := by decide +kernel
theorem check9 {u : P} (hu : u∈more3) : goodLift u more9=true := by
  simp only [more3,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkLift0
  · exact checkLift1
  · exact checkLift2
  · exact checkLift3
  · exact checkLift4
  · exact checkLift5
end Sieve335
