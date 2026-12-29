import GBRegionInner13

/- Exact, unconditional proof of L-gaussian-beal-quintic-thirteen-inner. -/
theorem Conjectures.GaussianBeal.QuinticThirteenInner : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 13) →
    N b ≤ 10809 →
    N c ≤ 242 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 13) := by
  intro a b c N _ _ hc _ _ bc h bb cc sec
  exact GBCrowdBits.Inner13.region hc bc h bb cc sec

#print axioms Conjectures.GaussianBeal.QuinticThirteenInner
