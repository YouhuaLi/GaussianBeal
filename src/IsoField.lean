import IsoMark
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option maxRecDepth 4600

abbrev K := FractionRing G
def g : G →+* K := algebraMap G K
theorem inj : Function.Injective g := IsFractionRing.injective G K
@[simp] theorem gz {a : G} : g a=0 ↔ a=0 := (map_eq_zero_iff g inj)
theorem gn {a : G} (n : a≠0) : g a≠0 := mt gz.mp n

theorem ratio (x : K) : ∃ a b : G, b≠0 ∧ IsCoprime a b ∧ x=g a/g b := by
  obtain ⟨u,v,n,e⟩ := IsFractionRing.div_surjective G x
  have nv : v≠0 := mem_nonZeroDivisors_iff_ne_zero.mp n
  obtain ⟨s,a,b,rfl,rfl,h⟩ := split_gcd (a:=u) nv
  obtain ⟨ns,nb⟩ := mul_ne_zero_iff.mp nv
  refine ⟨a,b,nb,h,e.symm.trans ?_⟩
  change g (s*a)/g (s*b)=g a/g b
  rw [map_mul,map_mul,mul_div_mul_left _ _ (gn ns)]

theorem power_int {x : K} {a : G} {n : ℕ} (hn : n≠0) (h : x^n=g a) :
    ∃ b : G, x=g b := by
  obtain ⟨u,v,nv,cp,e⟩ := ratio x
  rw [e,div_pow,div_eq_iff (pow_ne_zero _ (gn nv)),←map_pow,←map_pow,←map_mul] at h
  have d : v∣u^n := by rw [inj h];exact dvd_mul_of_dvd_right (dvd_pow_self _ hn) _
  obtain ⟨w,hw⟩ := cp.symm.pow_right.isUnit_of_dvd' dvd_rfl d
  refine ⟨u*(↑w⁻¹:G),?_⟩
  rw [e,←hw,map_mul]
  apply (div_eq_iff (gn (by rwa [hw]))).mpr
  rw [mul_assoc,←map_mul,Units.inv_mul,map_one,mul_one]

theorem cube_injective {x y : K} (h : x^3=y^3) : x=y := by
  by_cases ny : y=0
  · rw [ny,zero_pow (by decide)] at h
    exact (eq_zero_of_pow_eq_zero h).trans ny.symm
  have f : (x/y)^3=g 1 := by rw [div_pow,h,div_self (pow_ne_zero _ ny),map_one]
  obtain ⟨u,hu⟩ := power_int (by decide : 3≠0) f
  rw [hu,←map_pow] at f
  have j := inj f
  have g4 := Cubic.gauss_unit u (Zsqrtd.norm_eq_one_iff.mpr (isUnit_of_dvd_one
    (show u∣1 by rw [←j];exact dvd_pow_self _ (by decide))))
  have un : u=1 := by rw [pow_succ u 3,j,one_mul] at g4;exact g4
  exact (div_eq_one_iff_eq ny).mp (hu.trans (by rw [un,map_one]))

theorem no_square {d : G} (s : Squarefree d) (n : ¬IsUnit d) (x : K) : x^2≠g d := by
  intro h
  obtain ⟨u,hu⟩ := power_int (by decide : 2≠0) h
  rw [hu,←map_pow] at h
  have f := inj h
  have w := s u (by rw [←sq,f])
  exact n (f ▸ w.pow 2)

def On (k : K) (x y : K) : Prop := y^2=x^3+k

theorem nonzero_x {x y : K} {d a : G} (s : Squarefree d) (n : ¬IsUnit d) (p : a≠0)
    (h : On (g (a^2*d)) x y) : x≠0 := by
  rintro rfl
  apply no_square s n (y/g a)
  unfold On at h
  rw [zero_pow (by decide),zero_add,map_mul,map_pow] at h
  rw [div_pow,h,mul_div_cancel_left₀ _ (pow_ne_zero _ (gn p))]

variable {j : Case} {x y : K}

theorem first_ne (h : On (g j.k) x y) : x≠0 := by
  rw [show j.k=(4*j.δ)^2*5 by cases j <;> decide] at h
  exact nonzero_x five_sf (fun e => absurd (Zsqrtd.norm_eq_one_iff.mpr e) (by decide))
    (by cases j <;> decide) h

theorem second_ne (h : On (g j.dual) x y) : x≠0 := by
  rw [show j.dual=(12*j.δ)^2*disc (-4) by cases j <;> decide] at h
  exact nonzero_x fifteen_sf (fun e => absurd (Zsqrtd.norm_eq_one_iff.mpr e) (by decide))
    (by cases j <;> decide) h

end GB355.Isogeny
