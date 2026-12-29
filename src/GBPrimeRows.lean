/-
Combines the three independent proofs at 13 with the unrestricted prime tail.
The final corollary also applies when the original exponents are composite.
-/
import GBResources
import GBAllK
import GBAnswerGap13
import GBAnswerLow13
import GBAnswerInner13

namespace GaussianBeal.Crowd
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

theorem all_thirteen : Ban 3 5 13 := by
  intro a b c s
  obtain ⟨a,b,c,s,sec⟩ := sectorFifth s
  rcases le_or_gt (max (N b^5) (N c^13)) (2^90) with h|h
  · exact Conjectures.GaussianBeal.QuinticThirteenLow a b c
      s.ha s.hb s.hc s.ab s.ac s.bc h sec s.eqn
  rcases inputs.thirteen s h with ⟨l,u⟩|⟨g,l,u⟩
  · exact Conjectures.GaussianBeal.QuinticThirteenInner a b c
      s.ha s.hb s.hc s.ab s.ac s.bc h l u sec s.eqn
  exact Conjectures.GaussianBeal.QuinticThirteenGap a b c
    s.ha s.hb s.hc s.ab s.ac s.bc h g l u sec s.eqn

theorem all_primes_from_thirteen {p : ℕ} (hp : p.Prime) (l : 13 ≤ p) : Ban 3 5 p := by
  by_cases hi : 17 ≤ p
  · intro a b c s
    exact GaussCloser.prime_tail hp hi s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  have endp : p ≤ 16 := by omega
  interval_cases p <;> first | exact all_thirteen | exact (absurd hp (by decide +kernel))

/-- If the exponents in three distinct positions are divisible by 3, 5, and
    a prime at least 13 respectively, all six arrangements are impossible. -/
theorem ban_multiples {x y z p : ℕ} (hp : p.Prime) (l : 13 ≤ p)
    (hx : 3 ∣ x) (hy : 5 ∣ y) (hz : p ∣ z) : ¬Row x y z := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨k,rfl⟩ := hz
  rw [Nat.mul_comm 3 i,Nat.mul_comm 5 j,Nat.mul_comm p k]
  intro h
  have small : Row 3 5 p := by
    obtain ⟨a,b,c,s|s|s⟩ := h
    · have ki : 0 < k := by
        by_contra! e
        have v := s.hz
        rw [show k = 0 by omega,zero_mul] at v
        omega
      exact ⟨a^i,b^j,c^k,.inl (s.lower (by have := s.hx; omega)
        (by have := s.hy; omega) ki le_rfl (by decide) (by omega))⟩
    · have ki : 0 < k := by
        by_contra! e
        have v := s.hy
        rw [show k = 0 by omega,zero_mul] at v
        omega
      exact ⟨a^i,b^j,c^k,.inr (.inl (s.lower (by have := s.hx; omega)
        ki (by have := s.hz; omega) (by decide) (by omega) le_rfl))⟩
    · have ki : 0 < k := by
        by_contra! e
        have v := s.hx
        rw [show k = 0 by omega,zero_mul] at v
        omega
      exact ⟨a^i,b^j,c^k,.inr (.inr (s.lower ki (by have := s.hy; omega)
        (by have := s.hz; omega) (by omega) le_rfl (by decide)))⟩
  obtain ⟨u,v,w,s⟩ := orient small (.inl ⟨1,by decide⟩) (hp.odd_of_ne_two (by omega))
  exact all_primes_from_thirteen hp l _ _ _ s

/-- Write out all six orders. This also covers ties between exponents. -/
theorem all_six_orders {x y z p : ℕ} (hp : p.Prime) (l : 13 ≤ p)
    (hx : 3 ∣ x) (hy : 5 ∣ y) (hz : p ∣ z) :
    Ban x y z ∧ Ban y x z ∧ Ban y z x ∧ Ban z y x ∧ Ban z x y ∧ Ban x z y := by
  have h := ban_multiples hp l hx hy hz
  have u : Ban x y z := fun a b c s => h ⟨a,b,c,.inl s⟩
  have v : Ban y z x := fun a b c s => h ⟨c,a,b,.inr (.inl s)⟩
  have w : Ban z x y := fun a b c s => h ⟨b,c,a,.inr (.inr s)⟩
  exact ⟨u,fun a b c s => u b a c s.swap,
    v,fun a b c s => v b a c s.swap,
    w,fun a b c s => w b a c s.swap⟩

/-- Restrict the third exponent itself, including composite exponents. -/
theorem small_prime_divisors {x y z : ℕ} (hx : 3 ∣ x) (hy : 5 ∣ y)
    (h : Row x y z) : ∀ p : ℕ, p.Prime → p ∣ z →
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  intro p hp hz
  have lo := hp.two_le
  have hi : p ≤ 12 := by
    by_contra! k
    exact ban_multiples hp (by omega) hx hy hz h
  interval_cases p <;> first | omega | exact absurd hp (by decide +kernel)

#print axioms all_six_orders
#print axioms small_prime_divisors
#print axioms all_thirteen
#print axioms all_primes_from_thirteen
#print axioms ban_multiples
end GaussianBeal.Crowd
