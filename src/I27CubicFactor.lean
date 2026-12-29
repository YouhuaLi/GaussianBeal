import I27CubicPID
import I27CubicUnit
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace GB355.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {a b c t T : G}

theorem prime3 : Prime (3:G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr (by decide)

theorem gauss_factor (h : IsCoprime a b) (eq : a*b=c^3) :
    ∃ r : G, a=r^3 := by
  obtain ⟨x,e,hx⟩ := exists_associated_pow_of_mul_eq_pow' h eq
  have ue : N (e:G) = 1 := Zsqrtd.norm_eq_one_iff.mpr e.isUnit
  refine ⟨x*(e:G)^3,?_⟩
  rw [mul_pow,show ((e:G)^3)^3=(e:G)*((e:G)^4)^2 by ring,gauss_unit e ue,one_pow,mul_one,hx]

private theorem primary_factor {z x : R} (h : IsCoprime z x)
    (eq : z*x=(ι c)^3) (p : Primary z) (nd : IsCoprime (3:G) z.norm) :
    ∃ r : R, z=r^3 := by
  let _ : IsDomain R := domain
  let _ : IsPrincipalIdealRing R := principal
  obtain ⟨y,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' h eq
  have n : IsCoprime (3:G) (y^3).norm := by
    apply nd.of_isCoprime_of_dvd_right
    rw [←hu,map_mul]
    exact dvd_mul_right _ _
  have pu : Primary (u:R) := by
    have t := p.mul (Primary.cube y).conj
    rw [←hu,mul_right_comm,← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at t
    unfold Primary at t ⊢
    have e : (ι (y^3).norm * (u:R)).im=(y^3).norm * (u:R).im := by
      generalize (y^3).norm=s
      simp [ι]
    exact n.dvd_of_dvd_mul_left (by rw [←e];exact t)
  have un : size (u:R)=1 :=
    Zsqrtd.norm_eq_one_iff.mpr (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit)
  obtain ⟨v,hv⟩ := unit_cube u un pu
  exact ⟨y*v,by rw [mul_pow,←hv,hu]⟩

/-- Divide the factor ωa+ω²b by 1+2ω, using a+b=3t. -/
def factor (t b : G) : R := ⟨2*t-b,t⟩

theorem factor_norm (t b : G) : (factor t b).norm=3*t^2-3*t*b+b^2 := by
  rw [QuadraticAlgebra.norm_def]
  unfold factor
  ring

private theorem factor_rel (t b : G) :
    factor t b-star (factor t b)=ι t*rho := by
  rw [show rho=(⟨1,2⟩:R) by decide]
  ext1 <;> simp [factor,ι]
  ring

theorem factor_pair (ct : IsCoprime t (factor t b).norm)
    (cp : IsCoprime (3:G) (factor t b).norm) :
    IsCoprime (factor t b) (star (factor t b)) ∧ IsCoprime (factor t b) (ι t) := by
  let _ : IsPrincipalIdealRing R := principal
  let _ : IsDomain R := domain
  let z := factor t b
  have dvd : z ∣ ι z.norm := ⟨star z,QuadraticAlgebra.algebraMap_norm_eq_mul_star _⟩
  have zt : IsCoprime z (ι t) := (ct.symm.map ι).of_isCoprime_of_dvd_left dvd
  have zr : IsCoprime z rho := by
    have hit : IsCoprime z (ι 3) := (cp.symm.map ι).of_isCoprime_of_dvd_left dvd
    apply hit.of_isCoprime_of_dvd_right
    exact ⟨-rho, by rw [map_ofNat,mul_neg,←sq,rho_sq,neg_neg]⟩
  have co : IsCoprime z (star z) := by
    apply isRelPrime_iff_isCoprime.mp
    intro d dz ds
    exact (zt.mul_right zr).isUnit_of_dvd' dz (by rw [←factor_rel];exact dvd_sub dz ds)
  exact ⟨co,zt⟩

theorem split_factor (ct : IsCoprime t (factor t b).norm)
    (cp : IsCoprime (3:G) (factor t b).norm)
    (ht : t=3*T) (eq : T*(factor t b).norm=c^3) :
    ∃ r : R, factor t b=r^3 := by
  let z := factor t b
  obtain ⟨co,zt⟩ := factor_pair ct cp
  have zT : IsCoprime z (ι T) := zt.of_isCoprime_of_dvd_right
    (map_dvd ι (show T ∣ t from ⟨3,by rw [ht,mul_comm]⟩))
  apply primary_factor (c:=c) (co.mul_right zT) _ (show Primary z from ⟨T,ht⟩) cp
  rw [←mul_assoc,←QuadraticAlgebra.algebraMap_norm_eq_mul_star,←map_mul,
    mul_comm _ T,←map_pow]
  exact congrArg ι eq

#print axioms split_factor
end GB355.Cubic
