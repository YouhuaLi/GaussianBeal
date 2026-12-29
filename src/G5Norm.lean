import B33CubicCanonical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
abbrev S := QuadraticAlgebra G 1 1
abbrev inc : G →+* S := algebraMap G S
def φ : S := QuadraticAlgebra.omega
def ψ : S := φ-1
theorem inverse : φ*ψ=1 := by decide
theorem invφ : ψ*φ=1 := by decide

def size (z : S) : ℕ := N z.norm
def form (x y : ℤ) := 2*x^2+2*x*y+3*y^2
def energy (z : S) := form z.re.re z.im.re+form z.re.im z.im.im
def cross (z : S) := 2*(z.re.re*z.im.re+z.re.im*z.im.im)+z.im.re^2+z.im.im^2

theorem size_mul (x y : S) : size (x*y)=size x*size y := by
  unfold size
  rw [map_mul,N_mul]
theorem size_pow (x : S) (n : ℕ) : size (x^n)=size x^n := by
  rw [size,map_pow,N_pow];rfl

theorem pell (z : S) : energy z ^ 2 - 5*cross z ^ 2 = 4*(size z : ℤ) := by
  unfold energy cross form size
  rw [N_cast,QuadraticAlgebra.norm_def]
  simp
  ring

theorem form_nonneg (x y : ℤ) : 0 ≤ form x y := by
  unfold form
  nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem energy_nonneg (z : S) : 0 ≤ energy z :=
  add_nonneg (form_nonneg ..) (form_nonneg ..)

theorem energy_as (z : S) :
    2*energy z=(N (2*z.re+z.im):ℤ)+5*(N z.im:ℤ) := by
  rw [N_cast,N_cast]
  simp [energy,form,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
  ring

private theorem zero_form {x y : ℤ} (h : form x y=0) : x=0 ∧ y=0 := by
  unfold form at h
  constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

private theorem nonsq (m n : ℤ) (eq : m^2=5*n^2) : m=0 := by
  by_cases hz : m=0
  · exact hz
  have hp : Prime (5:ℤ) := by norm_num; decide
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow (n:=2) (show (5:ℤ) ∣ m^2 from ⟨n^2,eq⟩)
  have f : n^2=5*u^2 := by rw [hu] at eq; linarith
  obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow (n:=2) (show (5:ℤ) ∣ n^2 from ⟨u^2,f⟩)
  have e : u^2=5*v^2 := by rw [hv] at f; linarith
  have z := nonsq u v e
  omega
termination_by m.natAbs
decreasing_by omega

theorem size_zero {z : S} (h : size z=0) : z=0 := by
  have he := pell z
  rw [h,Nat.cast_zero,mul_zero] at he
  have hz := nonsq _ _ (sub_eq_zero.mp he)
  unfold energy at hz
  have r := form_nonneg z.re.re z.im.re
  have i := form_nonneg z.re.im z.im.im
  have hr := zero_form (show form z.re.re z.im.re=0 by omega)
  have hi := zero_form (show form z.re.im z.im.im=0 by omega)
  exact QuadraticAlgebra.ext (Zsqrtd.ext hr.1 hi.1) (Zsqrtd.ext hr.2 hi.2)

theorem size_pos {z : S} (h : z ≠ 0) : 0 < size z :=
  Nat.pos_of_ne_zero (fun e => h (size_zero e))

theorem domain : IsDomain S := by
  let : NoZeroDivisors S := ⟨by
    intro a b eq
    have h := size_mul a b
    rw [eq,show size 0=0 by decide] at h
    exact (mul_eq_zero.mp h.symm).imp size_zero size_zero⟩
  exact NoZeroDivisors.to_isDomain S

end GB33.Golden
