import GBInner13

namespace GBCrowdBits.Inner13
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000

theorem region {a b c : GaussianInt}
    (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (upper : 2^90 < max (b.norm.natAbs^5) (c.norm.natAbs^13))
    (bb : b.norm.natAbs ≤ 10809) (cc : c.norm.natAbs ≤ 242)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    a^3 + b^5 ≠ c^13 := by
  have base : 122 ≤ c.norm.natAbs := by
    by_contra! h
    apply upper.not_ge
    exact max_le ((Nat.pow_le_pow_left bb 5).trans (by decide +kernel))
      ((Nat.pow_le_pow_left (show c.norm.natAbs ≤ 121 by omega) 13).trans (by decide +kernel))
  obtain ⟨x,y,rfl,hy,eq⟩ := repr_sector sec
  have xsmall : x ≤ 15 := by
    have h := (GBCrowdBounds.coordinates (gauss x y) cc (by decide : 242 < (15+1)^2)).1
    simpa [gauss] using h
  rw [eq] at base cc
  have ok : gate 13 (norm x y) = true := decide_eq_true ⟨base,cc⟩
  have mem : (13,x,y) ∈ targets := inside (ns:=exponents) (gate:=gate)
    (by simp [exponents]) xsmall hy ok
  have sb : b.norm.natAbs < (radius (norm x y)+1)^2 :=
    lt_of_le_of_lt bb (by decide +kernel : 10809 < (103+1)^2)
  exact exclude mem sb hc bc

#print axioms region
end GBCrowdBits.Inner13
