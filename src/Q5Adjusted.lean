import Q5Small

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

variable {x y : 𝓞 K}

/-- A rational scalar times a unit times a fifth power. -/
def Basic (x : 𝓞 K) := ∃ a : ℤ, ∃ u : (𝓞 K)ˣ, ∃ z : 𝓞 K, x=a*(u : 𝓞 K)*z^5

omit [NumberField K] in
theorem Basic.integer (a : ℤ) : Basic (a : 𝓞 K) :=
  ⟨a,1,1,by simp⟩
omit [NumberField K] in
theorem Basic.unit (h : IsUnit x) : Basic x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨1,u,1,by simp⟩
omit [NumberField K] in
theorem Basic.fifth (a : 𝓞 K) : Basic (a^5) := ⟨1,1,a,by simp⟩

omit [NumberField K] in
theorem Basic.mul (h : Basic x) (k : Basic y) : Basic (x*y) := by
  obtain ⟨a,u,z,rfl⟩ := h
  obtain ⟨b,v,w,rfl⟩ := k
  exact ⟨a*b,u*v,z*w,by rw [Int.cast_mul,Units.val_mul,mul_pow];ring⟩

namespace Model
variable (m : Model K)

/-- At a prime p=2 or 3 the two residue degrees are 1 and 2.
    The factor with residue degree two has ramification index two.
    The indicated multiple of the norm valuation removes both
    exponents modulo scalars and fifth powers. -/
def adjust (x : 𝓞 K) :=
  x*m.pi4^(2*(mag x).factorization 2)*m.pi9^(2*(mag x).factorization 3)

def Fits (x : 𝓞 K) := x≠0 ∧ Basic (m.adjust x)

theorem fits_unit (h : IsUnit x) : m.Fits x := by
  exact ⟨h.ne_zero,by simpa [adjust,mag_unit.mp h] using Basic.unit h⟩

theorem fits_mul (h : m.Fits x) (k : m.Fits y) : m.Fits (x*y) := by
  refine ⟨mul_ne_zero h.1 k.1,?_⟩
  have e : m.adjust (x*y)=m.adjust x*m.adjust y := by
    simp only [adjust,mag_mul,Nat.factorization_mul (mag_ne.mpr h.1) (mag_ne.mpr k.1),
      Finsupp.add_apply,mul_add,pow_add]
    ring
  rw [e];exact h.2.mul k.2

theorem fits_pow (n : x≠0) : m.Fits (x^5) := by
  refine ⟨pow_ne_zero _ n,?_⟩
  have e : m.adjust (x^5)=(m.adjust x)^5 := by
    simp only [adjust,mag_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_pow,←pow_mul]
    ring
  rw [e];exact Basic.fifth _

theorem fits2 : m.Fits m.pi2 := by
  refine ⟨m.pi2_irred.ne_zero,?_⟩
  rw [adjust,m.mag2,Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),mul_one,mul_zero,pow_zero,mul_one,m.p2_factor]
  exact_mod_cast (Basic.integer (K:=K) 2)

theorem fits3 : m.Fits m.pi3 := by
  refine ⟨m.pi3_irred.ne_zero,?_⟩
  rw [adjust,m.mag3,Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣3),mul_one,mul_zero,pow_zero,mul_one,m.p3_factor]
  exact (show Basic (3:𝓞 K) by exact_mod_cast (Basic.integer (K:=K) 3)).mul (Basic.unit m.u3_unit)

theorem fits4 : m.Fits m.pi4 := by
  refine ⟨m.pi4_irred.ne_zero,?_⟩
  rw [adjust,m.mag4,show Nat.factorization 4 2=2 from Nat.factorization_pow_self (n:=2) Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣4),mul_zero,pow_zero,mul_one,←pow_succ']
  exact Basic.fifth _

theorem fits9 : m.Fits m.pi9 := by
  refine ⟨m.pi9_irred.ne_zero,?_⟩
  rw [adjust,m.mag9,show Nat.factorization 9 3=2 from Nat.factorization_pow_self (n:=2) Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣9),mul_zero,pow_zero,mul_one,←pow_succ']
  exact Basic.fifth _

theorem fits_bad (hx : ¬5∣mag x) {p : 𝓞 K} (hp : Prime p)
    (d : p∣x) (g : p∣30) : m.Fits p := by
  have lift {y : 𝓞 K} (hy : Irreducible y) (f : m.Fits y) (e : p∣y) : m.Fits p := by
    obtain ⟨u,k⟩ := (hp.irreducible.associated_of_dvd hy e).symm
    rw [←k]
    exact m.fits_mul f (m.fits_unit u.isUnit)
  rw [show (30:𝓞 K)=2*(3*5) by ring] at g
  rcases hp.dvd_or_dvd g with a|a
  · rw [←m.p2_factor] at a
    rcases hp.dvd_or_dvd a with h|h
    · exact lift m.pi2_irred m.fits2 h
    exact lift m.pi4_irred m.fits4 (hp.dvd_of_dvd_pow h)
  rcases hp.dvd_or_dvd a with a|a
  · have e := dvd_mul_of_dvd_left a m.u3
    rw [←m.p3_factor] at e
    rcases hp.dvd_or_dvd e with h|h
    · exact lift m.pi3_irred m.fits3 h
    exact lift m.pi9_irred m.fits9 (hp.dvd_of_dvd_pow h)
  have e := dvd_mul_of_dvd_left a (m.t^4+3*m.t^3+2*m.t^2+1)
  rw [←m.over_five] at e
  obtain ⟨u,h⟩ := (hp.irreducible.associated_of_dvd m.pi5_irred (hp.dvd_of_dvd_pow e)).symm
  rw [←h] at d
  obtain ⟨y,k⟩ := dvd_trans (dvd_mul_right ..) d
  apply False.elim
  apply hx
  rw [k,mag_mul,m.mag5]
  exact dvd_mul_right ..

theorem adjusted (h : Away 30 x) (hx : ¬5∣mag x) : Basic (m.adjust x) := by
  let _ := m.principal
  have nz : x≠0 := mag_ne.mp (by intro e;apply hx;rw [e];simp)
  exact (multiplicative_test (by norm_num : (30:𝓞 K)≠0) nz h m.Fits
    (fun _ => m.fits_unit) (fun _ _ => m.fits_mul) (fun _ => m.fits_pow)
    (fun _ a b c => m.fits_bad hx a b c)).2

end Model
end GB33.Quintic
