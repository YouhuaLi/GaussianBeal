import GBInner11

namespace GBCrowdBits.Inner11
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000

theorem region {a b c : GaussianInt}
    (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (upper : 2^90 < max (b.norm.natAbs^5) (c.norm.natAbs^11))
    (bb : b.norm.natAbs ≤ 32767) (cc : c.norm.natAbs ≤ 1237)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    a^3 + b^5 ≠ c^11 := by
  have base : 291 ≤ c.norm.natAbs := by
    by_contra! h
    apply upper.not_ge
    exact max_le ((Nat.pow_le_pow_left bb 5).trans (by decide +kernel))
      ((Nat.pow_le_pow_left (show c.norm.natAbs ≤ 290 by omega) 11).trans (by decide +kernel))
  obtain ⟨x,y,rfl,hy,eq⟩ := repr_sector sec
  have xsmall : x ≤ 35 := by
    have h := (GBCrowdBounds.coordinates (gauss x y) cc (by decide : 1237 < (35+1)^2)).1
    simpa [gauss] using h
  rw [eq] at base cc
  have ok : gate 11 (norm x y) = true := decide_eq_true ⟨base,cc⟩
  have mem : (11,x,y) ∈ targets := inside (ns:=exponents) (gate:=gate)
    (by simp [exponents]) xsmall hy ok
  have sb : b.norm.natAbs < (radius (norm x y)+1)^2 :=
    lt_of_le_of_lt bb (by decide +kernel : 32767 < (181+1)^2)
  exact exclude mem sb hc bc

#print axioms region
end GBCrowdBits.Inner11
