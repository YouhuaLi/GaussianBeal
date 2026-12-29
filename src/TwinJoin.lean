import TwinLarge
import TwinUpper
import TwinCheck

namespace Twin
open GaussianBealOdd
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
variable {a b c : G} {r : ℕ}

theorem diagonal (s : Solution a b c 5 5 5) (ha : N a^5 < 2^152)
    (hb : N b^5 < 2^152) (hc : N c^5 < 2^152) : False := by
  have t : Solution b (-c) (-a) 5 5 5 :=
    ⟨s.hb,by simpa using s.hc,by simpa using s.ha,s.hy,s.hz,s.hx,
      s.bc.neg_right,s.ab.symm.neg_right,s.ac.symm.neg_left.neg_right,by linear_combination s.eqn⟩
  have u : Solution (-c) a (-b) 5 5 5 :=
    ⟨by simpa using s.hc,s.ha,by simpa using s.hb,s.hz,s.hx,s.hy,
      s.ac.symm.neg_left,s.bc.symm.neg_left.neg_right,s.ab.neg_right,by linear_combination s.eqn⟩
  obtain ⟨x,hx,ex⟩ := Tri.mem s ha hb
  obtain ⟨y,hy,ey⟩ := Tri.mem t hb (by simpa using hc)
  obtain ⟨z,hz,ez⟩ := Tri.mem u (by simpa using hc) ha
  apply Tri.done hx hy hz Tri.okAll Tri.verified
  unfold Tri.eqn
  rw [←ex,←ey,←ez]
  linear_combination 32*s.eqn

theorem solve (hp : Nat.Prime r) (hr : 5 ≤ r) (s : Solution a b c 5 5 r) : False := by
  obtain ⟨ha,hb,hc⟩ := TwinDepth.fifth_height s hr
  by_cases h : 7 ≤ r
  · exact large hp h s ha hb hc
  have e : r = 5 := by
    have hn : r ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
    omega
  subst r
  exact diagonal s ha hb hc

#print axioms solve
end Twin

theorem Conjectures.GaussianBeal.FiveFivePrime : (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 5 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ 5 ≠ c ^ r) := by
  intro r a b c
  dsimp only
  intro hp hr ha hb hc ab ac bc eq
  exact Twin.solve (a:=a) (b:=b) (c:=c) hp hr
    ⟨ha,hb,hc,by decide,by decide,by omega,ab,ac,bc,eq⟩
#print axioms Conjectures.GaussianBeal.FiveFivePrime
