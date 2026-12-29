import GBRegionLow13

/- Exact, unconditional proof of L-gaussian-beal-quintic-thirteen-low. -/
theorem Conjectures.GaussianBeal.QuinticThirteenLow : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    max (N b ^ 5) (N c ^ 13) ≤ 2 ^ 90 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 13) := by
  intro a b c N _ _ hc _ _ bc h sec
  exact GBCrowdBits.Low13.region hc bc h sec

#print axioms Conjectures.GaussianBeal.QuinticThirteenLow
