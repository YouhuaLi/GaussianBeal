import Q5Power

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

open Model
def phase : Coef := ![25,-41,12,32,-15]
def axis : Coef := ![-2,3,4,0,-1]
def fixed : Labels := (4,2)

namespace Model
variable (m : Model K)

theorem phase_eq : value m.t phase * (m.first : 𝓞 K)=(m.second:𝓞 K)^2 := by
  change value m.t phase * value m.t unit1=(value m.t unit2)^2
  simp [phase,value,unit1,unit2]
  linear_combination (-4*m.t^3+m.t^2+4*m.t-4)*m.equation

theorem image_diag (h : Diagonal v) (b : Bool) :
    m.image b (zed v) (kay v)=m.chart.f (view b (zed v))*out (value m.t axis) := by
  have e := (binary_five h).1 b
  have c : view b (kay v)= -view b (zed v) := eq_neg_of_add_eq_zero_right e
  have d : value m.t axis=m.t-bet m.t := by simp [value,axis,bet];ring
  rw [image,c,map_neg,d,map_sub]
  ring

theorem diag_label (h : Diagonal v) {l : Labels} {ξ : 𝓞 K}
    (he : quarter m v=(m.units l:𝓞 K)*ξ^5) : l=fixed := by
  have nz (b : Bool) : view b (zed v)≠0 := by
    intro g
    have t := (binary_five h).1 b
    rw [g,zero_add] at t
    exact viewed h.2.1 b ⟨g,t⟩
  let a := view true (zed v)*view false (zed v)
  have na : a≠0 := mul_ne_zero (nz true) (nz false)
  obtain ⟨b,hb⟩ := m.scalar_fifth ξ
  have c : out (value m.t axis)^2=m.chart.eval (code fixed)*m.chart.f 4 := by
    rw [m.reduced,←m.chart.pow,←m.chart.scalar,←m.chart.mul]
    exact congrArg m.chart.eval (by decide +kernel)
  have e := m.yval_image (zed v) (kay v)
  rw [quarter_eq,he,map_mul,map_mul,m.units_mod,hb,m.image_diag h,m.image_diag h,
    map_ofNat,←map_ofNat m.chart.f] at e
  have z : m.chart.eval (code fixed)*m.chart.f 4*m.chart.f a=
      m.chart.eval (code l)*m.chart.f b*m.chart.f 4 := by
    rw [←c,show a=view true (zed v)*view false (zed v) from rfl,map_mul]
    linear_combination -e
  have ni : (4:F)*a≠0 := mul_ne_zero (by decide) na
  have i : m.chart.f 4*m.chart.f a*m.chart.f ((4*a)⁻¹)=1 := by
    rw [←map_mul,←map_mul,mul_inv_cancel₀ ni,map_one]
  symm
  apply codes_separate (a:=b*4*(4*a)⁻¹)
  apply m.chart.inj
  rw [m.chart.mul,m.chart.scalar,map_mul,map_mul]
  linear_combination m.chart.f ((4*a)⁻¹)*z - m.chart.eval (code fixed)*i

theorem rigid (h : Diagonal v) :
    ∃ ξ : 𝓞 K, quarter m v=value m.t phase*ξ^5 := by
  obtain ⟨l,y,g⟩ := m.quarter_power h
  have f := m.diag_label h g
  rw [f,fixed,units,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at g
  change quarter m v=(m.first:𝓞 K)^4*(m.second:𝓞 K)^2*y^5 at g
  refine ⟨(m.first:𝓞 K)*y,?_⟩
  rw [g,←m.phase_eq]
  ring
end Model
end GB33.Quintic
