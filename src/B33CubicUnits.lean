import B33CubicFactor

namespace GB33.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- A unit of relative norm -i and its inverse. -/
def eps : R := ⟨1,⟨0,1⟩⟩
private def rev : R := ⟨⟨1,1⟩,1⟩

private theorem step_unit (z : R) (hz : size z=1) (h : energy z ≠ 1) :
    energy (z*eps) < energy z ∨ energy (z*rev) < energy z := by
  have plus : energy (z*eps) = 2*energy z + 3*det z := by
    rw [show eps=(⟨⟨1,0⟩,⟨0,1⟩⟩:R) by decide]
    simp [energy,form,det]
    ring
  have minus : energy (z*rev) = 2*energy z - 3*det z := by
    rw [show rev=(⟨⟨1,1⟩,⟨1,0⟩⟩:R) by decide]
    simp [energy,form,det]
    ring
  rw [plus,minus]
  have rel := pell z
  rw [hz,Nat.cast_one] at rel
  have pos := energy_nonneg z
  have lo : 2 ≤ energy z := by
    have : energy z ≠ 0 := by intro e;rw [e] at rel;nlinarith [sq_nonneg (det z)]
    omega
  by_contra! he
  have a : 0 ≤ energy z + 3*det z := by omega
  have b : 0 ≤ energy z - 3*det z := by omega
  nlinarith [mul_nonneg a b]

/-- A bounded representative for every unit modulo n-th powers. -/
theorem unit_rep (n : ℕ) (hn : 0<n) (z : R) (hz : size z=1) :
    ∃ (δ : R) (m : ℕ) (x : R), energy δ=1 ∧ size δ=1 ∧ m<n ∧
      z=δ*eps^m*x^n := by
  by_cases h : energy z=1
  · exact ⟨z,0,1,h,hz,hn,by simp⟩
  obtain ⟨d,u,k,lt,sd,id⟩ : ∃ (d u : R) (k : ℕ), energy (z*d)<energy z ∧
      size d=1 ∧ d*(eps^k*u^n)=1 := by
    rcases step_unit z hz h with l|l
    · refine ⟨eps,rev,n-1,l,by decide,?_⟩
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hn,←mul_pow,show eps*rev=1 by decide,one_pow]
    exact ⟨rev,1,1,l,by decide,by rw [one_pow,pow_one,mul_one];decide⟩
  obtain ⟨δ,m,x,he,hs,_,eq⟩ := unit_rep n hn (z*d) (by rw [size_mul,hz,sd,one_mul])
  refine ⟨δ,(m+k)%n,eps^((m+k)/n)*(x*u),he,hs,Nat.mod_lt _ hn,?_⟩
  calc
    z = (z*d)*(eps^k*u^n) := by rw [mul_assoc,id,mul_one]
    _ = δ*eps^(m+k)*(x*u)^n := by rw [eq,pow_add,mul_pow]; ring
    _ = _ := by
      have hp : eps^(m+k)=eps^((m+k)%n)*(eps^((m+k)/n))^n := by
        rw [←pow_mul,←pow_add,mul_comm _ n,Nat.mod_add_div]
      rw [hp,mul_pow (eps^_)]
      ring
termination_by (energy z).toNat
decreasing_by
  have := energy_nonneg (z*d)
  omega

theorem rep_finite {δ : R} (h : energy δ=1) :
    N δ.re + N δ.im + N (δ.re-δ.im) = 2 := by
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_add,Nat.cast_add,N_cast,N_cast,N_cast,Zsqrtd.re_sub,Zsqrtd.im_sub]
  norm_num
  unfold energy form at h
  linear_combination 2*h

/-- Extract a power, retaining a bounded unit coefficient. -/
theorem bounded_factor {a b c : R} {n : ℕ} (hn : 0<n)
    (cp : IsCoprime a b) (eq : a*b=c^n) :
    ∃ (δ : R) (m : ℕ) (v : R), energy δ=1 ∧ size δ=1 ∧ m<n ∧
      a=δ*eps^m*v^n := by
  let _ : IsDomain R := domain
  let _ : IsPrincipalIdealRing R := principal
  obtain ⟨x,e,he⟩ := exists_associated_pow_of_mul_eq_pow' cp eq
  have un : size (e:R)=1 :=
    Zsqrtd.norm_eq_one_iff.mpr (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp e.isUnit)
  obtain ⟨δ,m,y,ha,hb,hm,hy⟩ := unit_rep n hn _ un
  exact ⟨δ,m,y*x,ha,hb,hm,by rw [←he,hy,mul_pow];ring⟩

#print axioms bounded_factor
end GB33.Cubic
