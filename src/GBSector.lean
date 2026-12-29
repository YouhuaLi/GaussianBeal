import GBPrelude

/- Normalize only the last base. No relation between the three rational
   norms is assumed. The proof works for every natural last exponent. -/
namespace GaussianBeal.Crowd
open Zsqrtd
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable {a b c : G} {n : ℕ}

private theorem normConj (z : G) : N (star z) = N z := by
  apply Int.ofNat_inj.mp
  rw [N_cast, N_cast, re_star, im_star, neg_sq]

theorem conjugateFifth (s : Solution a b c 3 5 n) :
    Solution (star a) (star b) (star c) 3 5 n := by
  refine ⟨by rw [normConj]; exact s.ha, by rw [normConj]; exact s.hb,
    by rw [normConj]; exact s.hc, s.hx, s.hy, s.hz,
    s.ab.map (starRingEnd G), s.ac.map (starRingEnd G), s.bc.map (starRingEnd G), ?_⟩
  rw [← star_pow, ← star_pow, ← star_pow, ← star_add, s.eqn]

theorem rotateFifth (s : Solution a b c 3 5 n) (u : G) (hu : N u = 1) (four : u^4=1) :
    Solution ((u^n)^3*a) (u^n*b) (u*c) 3 5 n := by
  have unit : IsUnit u := norm_eq_one_iff.mp hu
  have v : (u^n)^4 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, four, one_pow]
  have x : ((u^n)^3)^3 = u^n := by
    calc
      _ = (u^n)^4*(u^n)^4*(u^n) := by ring
      _ = _ := by rw [v, one_mul, one_mul]
  have y : (u^n)^5 = u^n := by rw [pow_succ, v, one_mul]
  refine ⟨by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.ha,
    by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.hb,
    by simpa only [N_mul,hu,one_mul] using s.hc, s.hx, s.hy, s.hz,
    (isCoprime_mul_units_left ((unit.pow n).pow 3) (unit.pow n) _ _).mpr s.ab,
    (isCoprime_mul_units_left ((unit.pow n).pow 3) unit _ _).mpr s.ac,
    (isCoprime_mul_units_left (unit.pow n) unit _ _).mpr s.bc, ?_⟩
  rw [mul_pow, mul_pow (u^n) b, mul_pow u c, x, y, ← mul_add, s.eqn]

theorem sectorFifth (s : Solution a b c 3 5 n) :
    ∃ a' b' c' : G, Solution a' b' c' 3 5 n ∧ 0 ≤ c'.im ∧ c'.im ≤ c'.re := by
  rcases c with ⟨x,y⟩
  have q : (0 ≤ y ∧ y ≤ x) ∨
      (0 ≤ -y ∧ -y ≤ x) ∨ (0 ≤ -y ∧ -y ≤ -x) ∨
      (0 ≤ y ∧ y ≤ -x) ∨ (0 ≤ -x ∧ -x ≤ y) ∨
      (0 ≤ -x ∧ -x ≤ -y) ∨ (0 ≤ x ∧ x ≤ -y) ∨
      (0 ≤ x ∧ x ≤ y) := by omega
  rcases q with h|h|h|h|h|h|h|h
  · exact ⟨_,_,_,s,h⟩
  · exact ⟨_,_,_,conjugateFifth s,h⟩
  · refine ⟨_,_,_,rotateFifth s (-1) (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotateFifth (conjugateFifth s) (-1) (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotateFifth s ⟨0,-1⟩ (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotateFifth (conjugateFifth s) ⟨0,-1⟩ (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotateFifth s ⟨0,1⟩ (by decide) (by decide), ?_⟩
    simpa using h
  · refine ⟨_,_,_,rotateFifth (conjugateFifth s) ⟨0,1⟩ (by decide) (by decide), ?_⟩
    simpa using h

#print axioms sectorFifth
end GaussianBeal.Crowd
