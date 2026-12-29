import GBLineCore
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity


namespace Gem
open GaussianBealOdd
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem coord_bound (a : G) (m : ℤ) (h : (N a : ℤ) ≤ m^2) (hm : 0 ≤ m) :
    (-m ≤ a.re ∧ a.re ≤ m) ∧ (-m ≤ a.im ∧ a.im ≤ m) := by
  rw [N_cast] at h
  constructor
  · exact abs_le.mp (le_trans (sq_le_sq.mp (show a.re ^ 2 ≤ m ^ 2 by
      linarith [sq_nonneg a.im])) (le_of_eq (abs_of_nonneg hm)))
  · exact abs_le.mp (le_trans (sq_le_sq.mp (show a.im ^ 2 ≤ m ^ 2 by
      linarith [sq_nonneg a.re])) (le_of_eq (abs_of_nonneg hm)))

private theorem unit_four (a : G) (ha : N a = 1) : a^4 = 1 := by
  obtain ⟨⟨r,s⟩,⟨t,u⟩⟩ := coord_bound a 1 (by omega) (by decide)
  rcases a with ⟨a,b⟩
  change -1 ≤ a at r
  change a ≤ 1 at s
  change -1 ≤ b at t
  change b ≤ 1 at u
  revert ha
  interval_cases a <;> interval_cases b <;> decide

variable {a b c : G}
theorem gauss_factor (h : IsCoprime a b) (eq : a*b=c^3) :
    ∃ r : G, a=r^3 := by
  obtain ⟨x,e,hx⟩ := exists_associated_pow_of_mul_eq_pow' h eq
  have ue : N (e:G) = 1 := Zsqrtd.norm_eq_one_iff.mpr e.isUnit
  refine ⟨x*(e:G)^3,?_⟩
  rw [mul_pow,show ((e:G)^3)^3=(e:G)*((e:G)^4)^2 by ring,unit_four e ue,one_pow,mul_one,hx]


lemma prime7 : Prime (7:G) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 7).mpr (by decide)

def cofactor (b d : G) := 21*b^5+35*b^4*d+35*b^3*d^2+21*b^2*d^3+7*b*d^4+d^5

theorem splitDifference (s : Solution a b c 3 7 7) :
    ∃ t : G, c-b=t^3 ∨ c-b=49*t^3 := by
  let d := c-b
  have cp : IsCoprime d b := by
    simpa [d,sub_eq_add_neg] using s.bc.symm.add_mul_left_left (-1)
  let M := cofactor b d
  have eq : d*(7*b^6+d*M)=a^3 := by
    unfold M cofactor d
    linear_combination -s.eqn
  by_cases h : (7:G) ∣ d
  · obtain ⟨u,hu⟩ := h
    have hb : IsCoprime (7:G) b := cp.of_isCoprime_of_dvd_left ⟨u,hu⟩
    have ub : IsCoprime u b := cp.of_isCoprime_of_dvd_left ⟨7, by rw [hu,mul_comm]⟩
    let F := b^6+u*M
    have vf : IsCoprime (7:G) F := by
      rw [show F = b^6 + 7*(u*(3*b^5+5*b^4*d+5*b^3*d^2+3*b^2*d^3+b*d^4+u*d^4)) by
        unfold F M cofactor; rw [hu]; ring]
      exact hb.pow_right.add_mul_left_right _
    have uf : IsCoprime u F := ub.pow_right.add_mul_left_right _
    rw [hu] at eq
    obtain ⟨A,hA⟩ := prime7.dvd_of_dvd_pow (show (7:G) ∣ a^3 by
      rw [←eq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have red : u*F=7*A^3 := by
      apply mul_left_cancel₀ (by decide : (49:G) ≠ 0)
      unfold F
      rw [hA] at eq
      linear_combination eq
    obtain ⟨v,hv⟩ := vf.dvd_of_dvd_mul_right (show (7:G) ∣ u*F from ⟨_,red⟩)
    have pf : IsCoprime v F := uf.of_isCoprime_of_dvd_left ⟨7, by rw [hv,mul_comm]⟩
    have re : v*F=A^3 := by
      apply mul_left_cancel₀ prime7.ne_zero
      rw [←mul_assoc,←hv,red]
    obtain ⟨t,ht⟩ := gauss_factor pf re
    refine ⟨t,.inr ?_⟩
    change d=_
    rw [hu,hv,ht]; ring
  · have co : IsCoprime d (7*b^6+d*M) :=
      ((prime7.coprime_iff_not_dvd.mpr h).symm.mul_right cp.pow_right).add_mul_left_right _
    obtain ⟨t,ht⟩ := gauss_factor co eq
    exact ⟨t,.inl ht⟩

theorem size {a b c : G} (s : Solution a b c 3 7 7)
    (hb : N b ^ 7 < 2^94) (hc : N c ^ 7 < 2^135) : 0 < N (c-b) ∧ N (c-b) ≤ 1600000 := by
  have nb : N b < 11236 := by
    by_contra! h
    exact (Nat.not_le_of_lt hb) ((by decide : 2^94 ≤ (11236:Nat)^7).trans (Nat.pow_le_pow_left h 7))
  have nc : N c < 700000 := by
    by_contra! h
    exact (Nat.not_le_of_lt hc) ((by decide : 2^135 ≤ (700000:Nat)^7).trans (Nat.pow_le_pow_left h 7))
  have sum : N (c+b)+N (c-b) = 2*(N c + N b) := by
    suffices h : (N (c+b) : ℤ) + N (c-b) = 2*((N c:ℤ) + N b) by exact_mod_cast h
    simp only [N_cast,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub]
    ring
  refine ⟨?_,by omega⟩
  have ne : c-b ≠ 0 := by
    intro h
    exact ((nontrivial_iff b).mp s.hb).2 (s.bc.isUnit_of_dvd (by rw [sub_eq_zero.mp h]))
  unfold N
  rw [Int.natAbs_pos]
  exact mt GaussianInt.norm_eq_zero.mp ne
#print axioms splitDifference
end Gem
