import IsoReduce
import IsoStopCert

theorem Conjectures.GaussianBeal.CubeFiveFive : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 5 ≠ c ^ 5) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc eq
  exact GB355.Isogeny.solve GB355.Isogeny.Reverse.allEnd ha hb hc ab ac bc eq
#print axioms Conjectures.GaussianBeal.CubeFiveFive
