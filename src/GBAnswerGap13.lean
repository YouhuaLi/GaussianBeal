import GBGap13

/- Exact proof of L-gaussian-beal-quintic-thirteen-gap. -/
theorem Conjectures.GaussianBeal.QuinticThirteenGap : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 13) →
    2 ^ 10 * N c ^ 13 < N b ^ 5 →
    N b ≤ 134217727 →
    N c ≤ 436 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 13) := by
  intro a b c N ha hb hc ab ac bc _ difference _ _ sec
  have gt : c.norm.natAbs^13 < b.norm.natAbs^5 := by
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^10)) difference
  exact GaussCloser.thirteen_left ha hb hc ab ac bc sec gt

#print axioms Conjectures.GaussianBeal.QuinticThirteenGap
