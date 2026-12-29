import CEFinal
import CECompose

theorem Conjectures.GaussianBeal.QuarticEleven : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 11 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 11) :=
  FourthEleven.noEleven FourthEleven.total

#print axioms Conjectures.GaussianBeal.QuarticEleven
