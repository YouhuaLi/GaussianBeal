import Mathlib.RingTheory.Int.Basic
import IsoRound
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

abbrev T := QuadraticAlgebra G (-4) 1
namespace T
abbrev inc : G →+* T := algebraMap G T
def w : T := QuadraticAlgebra.omega
def rad : T := 2*w-1
def eps : T := 4-inc ii*rad
def inv : T := 4+inc ii*rad

theorem eps_inv : eps*inv=1 := by decide
theorem inv_eps : inv*eps=1 := by decide
theorem rad_sq : rad^2= -15 := by decide
theorem w_sq : w^2=w-4 := by decide

def size (z : T) : ℕ := N z.norm
def energy (z : T) : ℤ :=
  2*(N z.re:ℤ)+2*(z.re.re*z.im.re+z.re.im*z.im.im)+8*(N z.im:ℤ)
def cross (z : T) : ℤ := 2*(z.re.re*z.im.im-z.re.im*z.im.re)

theorem size_mul (x y : T) : size (x*y)=size x*size y := by
  unfold size
  rw [map_mul,N_mul]
theorem pell (z : T) : energy z ^ 2 - 15*cross z ^ 2 = 4*(size z : ℤ) := by
  unfold energy cross size
  rw [N_cast,N_cast,N_cast,QuadraticAlgebra.norm_def]
  simp
  ring

theorem energy_as (z : T) :
    2*energy z=(N (2*z.re+z.im):ℤ)+15*(N z.im:ℤ) := by
  unfold energy
  simp [N_cast,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
  ring

theorem energy_nonneg (z : T) : 0 ≤ energy z := by have := energy_as z;omega

private theorem nonsq (m n : ℤ) (eq : m^2=15*n^2) : m=0 := by
  by_cases hz : m=0
  · exact hz
  have hp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow (n:=2) (show (3:ℤ) ∣ m^2 from ⟨5*n^2,by linarith⟩)
  have f : 5*n^2=3*u^2 := by rw [hu] at eq; linarith
  obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow (n:=2) ((hp.dvd_or_dvd (show (3:ℤ)∣5*n^2 from
    ⟨u^2,f⟩)).resolve_left (by decide))
  have e : u^2=15*v^2 := by rw [hv] at f; linarith
  have z := nonsq u v e
  omega
termination_by m.natAbs
decreasing_by omega

theorem size_zero {z : T} (h : size z=0) : z=0 := by
  have he := pell z
  rw [h,Nat.cast_zero,mul_zero] at he
  have hz := nonsq _ _ (sub_eq_zero.mp he)
  have e := energy_as z
  have a : z.im=0 := by
    simpa [N,GaussianInt.norm_eq_zero] using (show N z.im=0 by omega)
  rw [a,add_zero,N_mul,show N 2=4 by decide] at e
  have b : z.re=0 := by
    simpa [N,GaussianInt.norm_eq_zero] using (show N z.re=0 by omega)
  exact QuadraticAlgebra.ext b a

theorem size_pos {z : T} (h : z ≠ 0) : 0 < size z :=
  Nat.pos_of_ne_zero (fun e => h (size_zero e))

theorem domain : IsDomain T := by
  let : NoZeroDivisors T := ⟨by
    intro a b eq
    have h := size_mul a b
    rw [eq,show size 0=0 by decide] at h
    exact (mul_eq_zero.mp h.symm).imp size_zero size_zero⟩
  exact NoZeroDivisors.to_isDomain T

scoped instance : IsDomain T := domain
end T
end GB355.Isogeny
