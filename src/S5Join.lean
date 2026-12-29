import Q5Finish
import G5Closed
namespace GB33
theorem no335 {a b c : G} (w : Solution a b c 3 3 5) : False := by
  obtain ⟨r,s,t⟩ := Golden.last_targets (Quintic.only_untwisted w)
  exact Golden.no_targets t
#print axioms no335
end GB33

theorem Conjectures.GaussianBeal.CubesFive : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 5) := by
  intro a b c
  dsimp only
  intro ha hb hc ab ac bc e
  exact GB33.no335 (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by decide,by decide,by decide,ab,ac,bc,e⟩

#print axioms Conjectures.GaussianBeal.CubesFive
