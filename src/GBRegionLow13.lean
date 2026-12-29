import GBLow13

namespace GBCrowdBits.Low13
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000

theorem region {a b c : GaussianInt}
    (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (upper : max (b.norm.natAbs^5) (c.norm.natAbs^13) ≤ 2^90)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    a^3 + b^5 ≠ c^13 := by
  obtain ⟨bb0,cc0⟩ := max_le_iff.mp upper
  have bb : b.norm.natAbs ≤ 262144 := by
    by_contra! h
    exact (by decide +kernel : 2^90 < 262145^5).not_ge ((Nat.pow_le_pow_left h 5).trans bb0)
  have cc : c.norm.natAbs ≤ 121 := by
    by_contra! h
    exact (by decide +kernel : 2^90 < 122^13).not_ge ((Nat.pow_le_pow_left h 13).trans cc0)
  have base := hc
  obtain ⟨x,y,rfl,hy,eq⟩ := repr_sector sec
  have xsmall : x ≤ 11 := by
    have h := (GBCrowdBounds.coordinates (gauss x y) cc (by decide : 121 < (11+1)^2)).1
    simpa [gauss] using h
  rw [eq] at base cc
  have ok : gate 13 (norm x y) = true := decide_eq_true ⟨base,cc⟩
  have mem : (13,x,y) ∈ targets := inside (ns:=exponents) (gate:=gate)
    (by simp [exponents]) xsmall hy ok
  have sb : b.norm.natAbs < (radius (norm x y)+1)^2 :=
    lt_of_le_of_lt bb (by decide +kernel : 262144 < (512+1)^2)
  exact exclude mem sb hc bc

#print axioms region
end GBCrowdBits.Low13
