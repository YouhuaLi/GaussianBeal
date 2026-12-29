import I27Cyclotomic
import Mathlib.RingTheory.PrincipalIdealDomain

namespace GB355.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Absolute norm of an Eisenstein integer with Gaussian coefficients. -/
def size (z : R) : ℕ := N z.norm
def form (x y : ℤ) := x^2-x*y+y^2
def energy (z : R) : ℤ :=
  form z.re.re z.im.re + form z.re.im z.im.im
def det (z : R) : ℤ := z.re.re*z.im.im-z.re.im*z.im.re

theorem size_mul (x y : R) : size (x*y)=size x*size y := by
  unfold size
  rw [map_mul,N_mul]

theorem pell (z : R) : energy z ^ 2 - 3*det z ^ 2 = (size z : ℤ) := by
  unfold energy det form size
  rw [N_cast,QuadraticAlgebra.norm_def]
  simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add,
    Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_one,Zsqrtd.im_one]
  ring

theorem form_nonneg (x y : ℤ) : 0 ≤ form x y := by
  unfold form
  nlinarith [sq_nonneg (x-y)]

theorem energy_nonneg (z : R) : 0 ≤ energy z :=
  add_nonneg (form_nonneg ..) (form_nonneg ..)

private theorem zero_form {x y : ℤ} (h : form x y=0) : x=0 ∧ y=0 := by
  unfold form at h
  constructor <;> nlinarith [sq_nonneg (x-y)]

private theorem nonsq (m n : ℤ) (eq : m^2=3*n^2) : m=0 := by
  by_cases hz : m=0
  · exact hz
  have hp : Prime (3:ℤ) := by norm_num; decide
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow (n:=2) (show (3:ℤ) ∣ m^2 from ⟨n^2,eq⟩)
  have f : n^2=3*u^2 := by rw [hu] at eq; linarith
  obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow (n:=2) (show (3:ℤ) ∣ n^2 from ⟨u^2,f⟩)
  have e : u^2=3*v^2 := by rw [hv] at f; linarith
  have z := nonsq u v e
  omega
termination_by m.natAbs
decreasing_by omega

theorem size_zero {z : R} (h : size z=0) : z=0 := by
  have he := pell z
  rw [h,Nat.cast_zero] at he
  have hz := nonsq _ _ (sub_eq_zero.mp he)
  unfold energy at hz
  have r := form_nonneg z.re.re z.im.re
  have i := form_nonneg z.re.im z.im.im
  have hr := zero_form (show form z.re.re z.im.re=0 by omega)
  have hi := zero_form (show form z.re.im z.im.im=0 by omega)
  exact QuadraticAlgebra.ext (Zsqrtd.ext hr.1 hi.1) (Zsqrtd.ext hr.2 hi.2)

theorem size_pos {z : R} (h : z ≠ 0) : 0 < size z :=
  Nat.pos_of_ne_zero (fun e => h (size_zero e))

theorem domain : IsDomain R := by
  let : NoZeroDivisors R := ⟨by
    intro a b eq
    have h := size_mul a b
    rw [eq,show size 0=0 by decide] at h
    exact (mul_eq_zero.mp h.symm).imp size_zero size_zero⟩
  exact NoZeroDivisors.to_isDomain R

end GB355.Cubic
