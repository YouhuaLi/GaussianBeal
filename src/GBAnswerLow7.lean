import GBRegionLow7

/- Exact, unconditional proof of L-gaussian-beal-quintic-seven-low. -/
theorem Conjectures.GaussianBeal.QuinticSevenLow : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    max (N b ^ 5) (N c ^ 7) ≤ 2 ^ 85 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 7) := by
  intro a b c N _ _ hc _ _ bc h sec
  exact GBCrowdBits.Low7.region hc bc h sec

#print axioms Conjectures.GaussianBeal.QuinticSevenLow
