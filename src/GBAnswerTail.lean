import GBAllK

/- Exact proof of L-gaussian-beal-quintic-tail. -/
theorem Conjectures.GaussianBeal.QuinticTail : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 23 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    r < 133 →
    N b ≤ 177101353 →
    N c ^ r < 2 ^ 133 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ r) := by
  intro r a b c N hp hn ha hb hc ab ac bc _ _ _ sec
  exact GaussCloser.prime_sector hp (by omega) ha hb hc ab ac bc sec

#print axioms Conjectures.GaussianBeal.QuinticTail
