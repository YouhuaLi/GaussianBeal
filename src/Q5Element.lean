import Q5Factor

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def liftG {S : Type} [CommRing S] : G →+* Ext S :=
  Zsqrtd.lift ⟨ii,by
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext1 <;> simp <;> rfl⟩

def primitive (x y : G) := ∃ a b : G, a*x+b*y=6

namespace Model
variable (m : Model K)
def element (x y : G) := linear (inc m.t) (liftG x) (liftG y)
theorem element_norm (x y : G) : (m.element x y).norm=m.yval x y := by
  have eq : m.element x y=⟨m.t*x.re+bet m.t*y.re,m.t*x.im+bet m.t*y.im⟩ := by
    have e : bet (inc m.t)=inc (bet m.t) := by simp [bet,map_ofNat]
    rw [element,linear,e]
    ext1 <;> simp [liftG,Zsqrtd.lift_apply_apply,inc,ii]
  rw [eq,QuadraticAlgebra.norm_def,yval]
  ring

theorem yval_away {x y c u : G} (cp : primitive x y) (dc : c∣30)
    (e : binary x y=c*u^5) : Away 30 (m.yval x y) := by
  let _ := m.principal
  let f : G →+* Ext (𝓞 K) := liftG
  let t := inc m.t
  have ht : t^5-5*t^3+5*t-4=0 := by
    simpa only [t,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg inc m.equation
  obtain ⟨a,b,h⟩ := cp
  have cp' : f a*f x+f b*f y=6 := by rw [←map_mul,←map_mul,←map_add,h,map_ofNat]
  let w := linear t (f x) (f y)
  let q := other w (f x) (f y)
  have ef : w*q=f c*(f u)^5 := by
    rw [show w*q=binary (f x) (f y) from binary_factor ht _ _]
    simpa only [binary,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg f e
  rw [←m.element_norm]
  apply relative_fifth (w:=w) (u:=f u) (q:=q) _ _ (coprime_other ht cp')
  · obtain ⟨d,hd⟩ := dc
    have df : (30:Ext (𝓞 K))=f c*f d := by rw [←map_mul,←hd,map_ofNat]
    exact ⟨q*f d,by rw [df];linear_combination -(f d)*ef⟩
  · rw [ef];exact dvd_mul_left _ _

end Model
end GB33.Quintic
