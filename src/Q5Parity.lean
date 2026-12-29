import Q5Quarter

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic NumberField
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {m j : ℕ} {v z : R}
variable {K : Type} [Field K] [NumberField K]

def aboveTwo : G →+* ZMod 2 := Zsqrtd.lift ⟨1,by decide⟩

theorem parity (h : Good j (twist j v)) : ∃ k : ℤ, lengthQ v+area v-1=2*k := by
  have nz : ¬(aboveTwo v.re=0 ∧ aboveTwo v.im=0) := by
    obtain ⟨a,b,e⟩ := coords h
    rintro ⟨f,g⟩
    have w := congrArg aboveTwo e
    rw [map_add,map_mul,map_mul,f,g,mul_zero,mul_zero,add_zero,map_one] at w
    exact zero_ne_one w
  have table : ∀ a b c d : ZMod 2, ¬(a+b*1=0 ∧ c+d*1=0) →
      a*a+b*b-(a*c+b*d)+(c*c+d*d)+(b*c-a*d)-1=0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simp only [lengthQ,area,dot,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_one]
  exact table _ _ _ _ nz

namespace Model
variable (m : Model K)
theorem pi4_exp : m.pi4=1-m.t-m.t^2 := by
  simp [pi4,value,over2]
  ring
theorem divides_two : m.pi4∣(2:𝓞 K) :=
  ⟨m.pi2*m.pi4,by rw [←m.p2_factor];ring⟩

theorem no_pi4 (d : ℤ) : ¬m.pi4∣(d:𝓞 K)-m.t := by
  intro h
  have k : (2:ℤ)∣d+d^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_add,Int.cast_pow]
    exact (by decide : ∀ a : ZMod 2, a+a^2=0) _
  obtain ⟨u,hu⟩ := k
  have e : (d:𝓞 K)+d^2=2*u := by exact_mod_cast hu
  have z := dvd_add (dvd_sub (dvd_refl m.pi4) (dvd_mul_of_dvd_left h (1+d+m.t)))
      (dvd_mul_of_dvd_right m.divides_two (u : 𝓞 K))
  apply m.pi4_irred.not_isUnit
  exact isUnit_of_dvd_one (show m.pi4∣1 by
    convert z using 1
    rw [m.pi4_exp]
    linear_combination e)

theorem quarter_odd (h : Good j (twist j v)) : ¬m.pi4∣quarter m v := by
  obtain ⟨k,hk⟩ := parity h
  have he : (lengthQ v:𝓞 K)+area v-1=2*k := by exact_mod_cast hk
  intro d
  apply m.no_pi4 (lengthB v+1)
  have g : quarter m v=((lengthB v:𝓞 K)+1-m.t) +
      m.pi4*((4-m.t)*area v-1)+2*(m.t*area v+k*m.t^2-2*lengthB v) := by
    simp [quarter,param,value,m.pi4_exp]
    linear_combination m.t^2*he
  rw [g] at d
  rw [Int.cast_add,Int.cast_one]
  have sub := dvd_sub d (dvd_mul_of_dvd_left m.divides_two
    (m.t*area v+k*m.t^2-2*lengthB v))
  rw [add_sub_cancel_right] at sub
  simpa using dvd_sub sub (dvd_mul_right m.pi4 ((4-m.t)*area v-1))

end Model
end GB33.Quintic
