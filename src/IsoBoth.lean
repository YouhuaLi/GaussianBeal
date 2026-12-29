import IsoUnits
import IsoExtract
import I27GoldenUnits

namespace GB355.Isogeny
open Golden
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem s_units (x : S) (h : size x=1) : Classes φ ψ x := by
  by_cases e : energy x≤2
  · have f := elementary e
    have g : N x.re=1 := by
      have a : size (inc x.re)=1 := by rw [←f,h]
      rw [size,QuadraticAlgebra.norm_algebraMap,N_pow,sq] at a
      exact Nat.eq_one_of_dvd_one ⟨_,a.symm⟩
    exact ⟨inc (x.re^3),.inl (by rw [←map_pow,unit_cube (Zsqrtd.norm_eq_one_iff.mp g),←f])⟩
  rcases smaller h (by omega) with a|a
  · exact rotate inverse inverse (.inl ⟨rfl,rfl⟩)
      (s_units _ (by rw [size_mul,h,show size φ=1 by decide,one_mul]))
  exact rotate inverse invφ (.inr ⟨rfl,rfl⟩)
    (s_units _ (by rw [size_mul,h,show size ψ=1 by decide,one_mul]))
termination_by (energy x).toNat
decreasing_by all_goals have := energy_nonneg (φ*x);have := energy_nonneg (ψ*x);omega

theorem s_classes (x : S) (h : IsUnit x) : Classes φ ψ x := s_units x (size_unit h)

theorem s_two : ClassTwo S := by
  intro I hI
  obtain ⟨x,hx⟩ := (IsPrincipalIdealRing.principal I).principal
  change I=Ideal.span {x} at hx
  rw [hx] at hI ⊢
  have n := mt Ideal.span_singleton_eq_bot.mpr hI
  exact ⟨x^2,pow_ne_zero _ n,line_pow x 2⟩

end GB355.Isogeny
