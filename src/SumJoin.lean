import DiffFactor
import QuartHeight
import SumCover

namespace QuartSum
open GaussianBealOdd
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {a b c : G} {p : ℕ}

theorem solve (s : Solution a b c 4 4 p) (hp : Nat.Prime p) (hl : 5 ≤ p) : False := by
  obtain ⟨ha,hb,_⟩ := QuarticBound.addition s hl
  obtain ⟨x,y,r⟩ := roots s hp hl ha hb
  exact small r hp hl (limit_exp r s.ha)

#print axioms solve
end QuartSum

theorem Conjectures.GaussianBeal.FourthSum : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 5 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 4 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro hp hl ha hb hc ab ac bc eq
  exact QuartSum.solve (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by decide,by decide,by omega,ab,ac,bc,eq⟩ hp hl
#print axioms Conjectures.GaussianBeal.FourthSum
