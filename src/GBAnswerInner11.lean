import GBRegionInner11

/- Exact, unconditional proof of L-gaussian-beal-quintic-eleven-inner. -/
theorem Conjectures.GaussianBeal.QuinticElevenInner : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 11) →
    N b ≤ 32767 →
    N c ≤ 1237 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 11) := by
  intro a b c N _ _ hc _ _ bc h bb cc sec
  exact GBCrowdBits.Inner11.region hc bc h bb cc sec

#print axioms Conjectures.GaussianBeal.QuinticElevenInner
