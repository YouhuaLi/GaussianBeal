import IsoOrigin
import I27Bound

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2400

theorem solve (done : ∀ j, Final j) {a b c : G} (ha : 2≤N a) (hb : 2≤N b) (hc : 2≤N c)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c) (eq : a^3+b^5=c^5) : False := by
  obtain ⟨b1,c1⟩ := IsoThree.bounded ha hb hc ab ac eq
  have bn : N (-b)≤2^418 := by rw [N_neg]; exact b1
  have b2 : 2≤N (-b) := by rw [N_neg]; exact hb
  have cp := bc.symm.neg_right
  rcases small_comparable done c1 bn cp ((nontrivial_iff _).mp ha).1
    (by linear_combination -eq) with t|t
  · exact ((nontrivial_iff _).mp hc).2 (cp.isUnit_of_dvd' dvd_rfl t)
  exact ((nontrivial_iff _).mp b2).2 (cp.isUnit_of_dvd' t dvd_rfl)

#print axioms solve
end GB355.Isogeny
