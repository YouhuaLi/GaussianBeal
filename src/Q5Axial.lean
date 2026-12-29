import Q5Projections

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

namespace Model
variable (m : Model K)
def image (b : Bool) (x y : G) : Mod K :=
  out m.t * m.chart.f (view b x) + out (bet m.t) * m.chart.f (view b y)

theorem yval_image (x y : G) :
    out (m.yval x y)=m.image true x y*m.image false x y := by
  simp only [yval,image,vplus,vminus,map_pow,map_add,map_sub,map_mul,map_ofNat,map_intCast]
  have h : (5:Mod K)=0 := five_zero
  linear_combination (out m.t*(x.im:Mod K)+out (bet m.t)*(y.im:Mod K))^2*h

theorem branch0 : value m.t (branch false)=m.t := by simp [value,branch]
theorem branch1 : value m.t (branch true)=bet m.t := by
  simp [value,branch,beta,bet];ring

theorem axial_image {x y u : G} (cp : primitive x y) (e : binary x y=3*u^5) (b : Bool) :
    ∃ j : Bool, ∃ a : F, a≠0 ∧ m.image b x y=m.chart.f a*out (value m.t (branch j)) := by
  rcases (projected cp e b).1 with h|h
  · refine ⟨true,view b y,fun t => viewed cp b ⟨h,t⟩,?_⟩
    rw [image,h,map_zero,mul_zero,zero_add,m.branch1,mul_comm]
  refine ⟨false,view b x,fun t => viewed cp b ⟨t,h⟩,?_⟩
  rw [image,h,map_zero,mul_zero,add_zero,m.branch0,mul_comm]

include m in
theorem rule_out {x y u : G} (cp : primitive x y) (e : binary x y=3*u^5) : False := by
  have a := m.yval_away cp (by exact ⟨10,by decide⟩ : (3:G)∣30) e
  have p : ¬5∣mag (m.yval x y) := by
    rw [m.yval_mag];exact regular (fun b => (projected cp e b).2)
  have n : mag (m.yval x y)=9*(N u)^5 := by
    rw [m.yval_mag,e,N_mul,N_pow,show N 3=9 by decide]
  obtain ⟨j,s,hs,f⟩ := m.axial_image cp e true
  obtain ⟨k,t,ht,g⟩ := m.axial_image cp e false
  apply m.obstruction a p n j k (mul_ne_zero hs ht)
  rw [m.yval_image,f,g,map_mul]
  ring
end Model

/-- No primitive solution in the second unit class at the ramified cubic branch. -/
theorem no_axial {x y u : G} (cp : primitive x y) (e : binary x y=3*u^5) : False :=
  realize (fun _ _ _ m => m.rule_out cp e)
end GB33.Quintic
