import Q5Units
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid

/-- Outside the chosen support, x has the same prime multiplicities
    as a fifth power. -/
def Away {R : Type} [CommRing R] (s x : R) : Prop :=
  ∃ d : R, ∃ n : ℕ, x∣s^n*d^5 ∧ d^5∣s^n*x

theorem multiplicative_test {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {s x : R} (hs : s≠0) (hx : x≠0) (H : Away s x)
    (P : R → Prop)
    (un : ∀ a : R, IsUnit a → P a)
    (mul : ∀ a b, P a → P b → P (a*b))
    (power : ∀ a : R, a≠0 → P (a^5))
    (bad : ∀ p : R, Prime p → p∣x → p∣s → P p) : P x := by
  classical
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=R)
  obtain ⟨d,n,u,v⟩ := H
  have ns := pow_ne_zero n hs
  have nd := ne_zero_of_dvd_ne_zero (mul_ne_zero ns hx) v
  have count {p : R} (a : ¬p∣s) :
      (normalizedFactors x).count p=5*(normalizedFactors d).count p := by
    have z : (normalizedFactors s).count p=0 := Multiset.count_eq_zero.mpr
      (fun h => a (dvd_of_mem_normalizedFactors h))
    have l := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors hx (mul_ne_zero ns nd)).mp u) p
    have r := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors nd (mul_ne_zero ns hx)).mp v) p
    rw [normalizedFactors_mul ns nd,normalizedFactors_pow,normalizedFactors_pow,
      Multiset.count_add,Multiset.count_nsmul,Multiset.count_nsmul,z] at l
    rw [normalizedFactors_mul ns hx,normalizedFactors_pow,normalizedFactors_pow,
      Multiset.count_add,Multiset.count_nsmul,Multiset.count_nsmul,z] at r
    omega
  have closure (p : R) (h : P p) (i : ℕ) : P (p^i) := by
    induction i with
    | zero => rw [pow_zero];exact un 1 isUnit_one
    | succ i ih => rw [pow_succ];exact mul _ _ ih h
  have each {p : R} (hp : p ∈ normalizedFactors x) :
      P (p^(normalizedFactors x).count p) := by
    have pr := prime_of_normalized_factor p hp
    by_cases e : p∣s
    · exact closure p (bad p pr (dvd_of_mem_normalizedFactors hp) e) _
    rw [count e,mul_comm,pow_mul]
    exact power _ (pow_ne_zero _ pr.ne_zero)
  have all (T : Finset R) (k : ∀ p∈T, p ∈ normalizedFactors x) :
      P (∏ p∈T, p^(normalizedFactors x).count p) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty];exact un _ isUnit_one
    | @insert a T na ih =>
      rw [Finset.prod_insert na]
      exact mul _ _ (each (k _ (Finset.mem_insert_self ..)))
        (ih fun p h => k _ (Finset.mem_insert_of_mem h))
  obtain ⟨u,hu⟩ := prod_normalizedFactors hx
  rw [←hu,Finset.prod_multiset_count]
  exact mul _ _ (all _ fun _ h => Multiset.mem_toFinset.mp h) (un _ u.isUnit)

end GB33.Quintic
