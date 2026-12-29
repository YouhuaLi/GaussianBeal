import I27CubicNorm

namespace GB355.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def Primary (z : R) := (3:G) ∣ z.im

theorem cube_im (z : R) : (z^3).im=3*(z.re*z.im*(z.re-z.im)) := by
  rw [show z^3=z*z*z by ring]
  simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul]
  ring

theorem Primary.cube (z : R) : Primary (z^3) := ⟨_,cube_im z⟩

theorem Primary.mul {x y : R} (a : Primary x) (b : Primary y) : Primary (x*y) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨x.re*q+p*y.re-3*p*q,?_⟩
  rw [QuadraticAlgebra.im_mul,hp,hq]
  ring

theorem Primary.conj {x : R} (h : Primary x) : Primary (star x) := by
  unfold Primary
  rw [QuadraticAlgebra.im_star]
  exact dvd_neg.mpr h

theorem gauss_unit (a : G) (ha : N a = 1) : a^4 = 1 := by
  obtain ⟨⟨r,s⟩,⟨t,u⟩⟩ := coord_bound a 1 (by omega) (by decide)
  rcases a with ⟨a,b⟩
  change -1 ≤ a at r
  change a ≤ 1 at s
  change -1 ≤ b at t
  change b ≤ 1 at u
  revert ha
  interval_cases a <;> interval_cases b <;> decide

private def e : R := ⟨1,⟨0,1⟩⟩
private def f : R := ⟨⟨1,1⟩,1⟩

private theorem change_e (z : R) :
    energy (z*e^3) = 26*energy z + 45*det z := by
  rw [show e^3=(⟨⟨4,-1⟩,⟨3,3⟩⟩:R) by decide]
  simp [energy,form,det,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

private theorem change_f (z : R) :
    energy (z*f^3) = 26*energy z - 45*det z := by
  rw [show f^3=(⟨⟨-4,-1⟩,⟨-3,3⟩⟩:R) by decide]
  simp [energy,form,det,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

private theorem reduce_energy (z : R) (hz : size z=1) (hp : Primary z) (ne : z.im ≠ 0) :
    ∃ u v : R, u*v=1 ∧ size (u^3)=1 ∧ energy (z*u^3) < energy z := by
  by_cases h : energy (z*e^3) < energy z
  · exact ⟨e,f,by decide,by decide,h⟩
  by_cases k : energy (z*f^3) < energy z
  · exact ⟨f,e,by decide,by decide,k⟩
  rw [change_e] at h
  rw [change_f] at k
  have hi : energy z ≤ 3 := by
    have rel := pell z
    rw [hz,Nat.cast_one] at rel
    have a : 0 ≤ 5*energy z + 9*det z := by omega
    have b : 0 ≤ 5*energy z - 9*det z := by omega
    by_contra! big
    have lo : 4 ≤ energy z := by omega
    nlinarith [mul_nonneg a b]
  have bound : 3*(N z.im:ℤ) ≤ 4*energy z := by
    rw [N_cast]
    unfold energy form
    nlinarith [sq_nonneg (2*z.re.re-z.im.re),sq_nonneg (2*z.re.im-z.im.im)]
  obtain ⟨w,hw⟩ := hp
  have wn : w ≠ 0 := by intro hz; exact ne (by rw [hw,hz,mul_zero])
  have pos : N w ≠ 0 := by simpa [N,GaussianInt.norm_eq_zero] using wn
  rw [hw,N_mul,show N (3:G)=9 by decide] at bound
  omega

/-- Primary units are cubes. The proof uses neither a classification of
all units nor a choice of fundamental unit from a number field library. -/
theorem unit_cube (z : R) (hz : size z=1) (hp : Primary z) :
    ∃ x : R, z=x^3 := by
  by_cases h : z.im=0
  · have eq : z=ι z.re := QuadraticAlgebra.ext rfl h
    have hn : N z.re=1 := by
      suffices hsq : N z.re ^ 2=1 by nlinarith
      rw [←N_pow,←QuadraticAlgebra.norm_algebraMap (a:=(-1:G)) (b:=(-1:G))]
      change size (ι z.re) = 1
      exact (congrArg size eq).symm.trans hz
    refine ⟨ι (z.re^3),?_⟩
    rw [← map_pow,show (z.re^3)^3=z.re*(z.re^4)^2 by ring,gauss_unit z.re hn,one_pow,mul_one]
    exact eq
  obtain ⟨u,v,hu,un,lt⟩ := reduce_energy z hz hp h
  obtain ⟨w,hw⟩ := unit_cube (z*u^3) (by rw [size_mul,un,hz,mul_one]) (hp.mul (.cube u))
  exact ⟨w*v,by rw [mul_pow,←hw,mul_assoc,←mul_pow,hu,one_pow,mul_one]⟩
termination_by (energy z).toNat
decreasing_by
  have := energy_nonneg (z*u^3)
  omega

#print axioms unit_cube
end GB355.Cubic
