import GBLong

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false

def radius (t : ℕ) : ℕ := if 2 ∣ t then 5792 else 9912

def exponents : List ℕ := (List.range 107).filter (fun n => decide (17 ≤ n ∧ n.Prime))

def gate (n t : ℕ) : Bool :=
  decide (2 ≤ t) && (if 2 ∣ t then decide (t^n < 2^106) else decide (t^n < 2^108))

def targets := catalogue exponents 9 gate

end GBCrowdBits.Wide
