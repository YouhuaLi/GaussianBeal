import DiffFactor
import QuartHeight
import DiffTable
import DiffCover
import DiffReduce

namespace QuartDiff
open GaussianBealOdd
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
variable {a b c : G} {p : ℕ}

theorem certificates (hp : Nat.Prime p) (hl : 5 ≤ p) (hu : p < 21) :
    ∃ gs, good p gs = true := by
  have h : ∀ i : Fin 21, Nat.Prime i.val → 5 ≤ i.val →
      i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
  have k : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := h ⟨p,hu⟩ hp hl
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,cert5⟩
  · exact ⟨_,cert7⟩
  · exact ⟨_,cert11⟩
  · exact ⟨_,cert13⟩
  · exact ⟨_,cert17⟩
  · exact ⟨_,cert19⟩

theorem solve (s : Solution a b c p 4 4) (hp : Nat.Prime p) (hl : 5 ≤ p) : False := by
  obtain ⟨_,hb,hc⟩ := QuarticBound.difference s hl
  exact eliminate s hp hl hb hc (certificates hp hl)

#print axioms solve
end QuartDiff

theorem Conjectures.GaussianBeal.FourthDifference : (by
  classical
  exact ∀ p : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime p → 5 ≤ p →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ p + b ^ 4 ≠ c ^ 4) := by
  intro p a b c
  dsimp only
  intro hp hl ha hb hc ab ac bc eq
  exact QuartDiff.solve (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by omega,by decide,by decide,ab,ac,bc,eq⟩ hp hl
#print axioms Conjectures.GaussianBeal.FourthDifference
