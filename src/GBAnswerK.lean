import GBAllK

/- Exact proof of L-gaussian-beal-residual-seventeen. -/
theorem Conjectures.GaussianBeal.ResidualSeventeen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ≤ 177101353 →
    N c ≤ 226 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    (∀ e : ℤ, 25 ∣ e ^ 2 + 1 →
      let f := fun z : GaussianInt => z.re + e * z.im
      (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧ (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ 17) := by
  intro a b c N ha hb hc ab ac bc _ _ sec _
  exact GaussCloser.prime_sector (n:=17) (by decide +kernel) (by decide) ha hb hc ab ac bc sec

#print axioms Conjectures.GaussianBeal.ResidualSeventeen

/- Exact proof of L-gaussian-beal-residual-nineteen. -/
theorem Conjectures.GaussianBeal.ResidualNineteen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ≤ 177101353 →
    N c ≤ 127 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    (∀ e : ℤ, 25 ∣ e ^ 2 + 1 →
      let f := fun z : GaussianInt => z.re + e * z.im
      (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧ (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ 19) := by
  intro a b c N ha hb hc ab ac bc _ _ sec _
  exact GaussCloser.prime_sector (n:=19) (by decide +kernel) (by decide) ha hb hc ab ac bc sec

#print axioms Conjectures.GaussianBeal.ResidualNineteen
