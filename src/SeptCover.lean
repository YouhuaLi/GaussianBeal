import SeptL0
import SeptL1
import SeptL2
import SeptL3
namespace Sept

def groups := [L0.bs,L1.bs,L2.bs,L3.bs]

def covers (m : Nat) :=
  !eligible m || spanB (fun x => spanB (fun y =>
    let v := x*x+y*y
    decide (v < 2) || decide (2^88 ≤ v^m) ||
      groups.any (fun s => (flags m s).testBit (80*x+y))) 0 (x+1)) 0 80

def enough (n : Nat) :=
  !eligible n || (decide (radius n ≤ 80) && decide (2^88 ≤ (radius n+1)^(2*n)))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem coversAll : spanB covers 0 88 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem complete : spanB enough 0 88 = true := by decide +kernel
end Sept
