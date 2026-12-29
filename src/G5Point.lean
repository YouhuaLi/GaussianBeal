import G5Forms

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

structure Point (j : ℕ) (x y : G) (d : S) : Prop where
  range : j≤1
  nx : x≠0
  nd : d.norm≠0
  two : IsCoprime d.norm (2:G)
  three : IsCoprime d.norm (3:G)
  base : ∃ a b : G, a*x+b*y=2
  H : proj d=coef j*x^2
  B : d.im=side j*y^2
  pow : ∃ u : G, fac j*x*d.norm=u^5
  neq : j=0 → x^2≠y^2

theorem norm_id (d : S) :
    16*d.norm=(proj d)^2+10*(proj d)*d.im+5*d.im^2 := by
  simp [proj,QuadraticAlgebra.norm_def]
  ring

theorem cp_three (h : Quintic.Good j (rho^j*v^5)) :
    IsCoprime (D j v).norm (3:G) := by
  apply IsCoprime.symm
  apply Cubic.prime3.coprime_iff_not_dvd.mpr
  intro e
  have g := dvd_mul_of_dvd_right e 16
  rw [norm_id,first_coeff,other_coeff] at g
  have t := zed_three h
  apply t
  apply Cubic.prime3.dvd_of_dvd_pow (n:=4)
  obtain ⟨a,ha⟩ := g
  by_cases r : j=0
  · simp [coef,side,X,Y,r] at ha
    refine ⟨a+10*(Quintic.zed v)^2*v.im^2-15*v.im^4,?_⟩
    linear_combination ha
  simp [coef,side,X,Y,r] at ha
  refine ⟨2*a-6*v.im^4+20*v.im^2*(Quintic.zed v)^2-3*(Quintic.zed v)^4,?_⟩
  linear_combination 2*ha

theorem point (g : j≤1) (h : Quintic.Good j (rho^j*v^5)) :
    Point j (X j v) (Y j v) (D j v) := by
  have t := h.nz
  have n : X j v≠0 ∧ (D j v).norm≠0 := by
    interval_cases j
    · rw [tr0,neg_ne_zero] at t
      exact mul_ne_zero_iff.mp t
    rw [tr1] at t
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul t),right_ne_zero_of_mul t⟩
  refine ⟨g,n.1,n.2,cp_two h,cp_three h,?_,first_coeff ..,other_coeff ..,?_,?_⟩
  · obtain ⟨a,b,e⟩ := Quintic.coords h
    have r : a*Quintic.zed v+(a+2*b)*v.im=2 := by
      rw [Quintic.zed]
      linear_combination 2*e
    by_cases hj : j=0
    · exact ⟨a,a+2*b,by simpa [X,Y,hj] using r⟩
    exact ⟨a+2*b,a,by simpa [X,Y,hj,add_comm] using r⟩
  · obtain ⟨u,e⟩ := h.pow
    interval_cases j
    · rw [tr0] at e
      exact ⟨-u,by simp [fac];linear_combination -e⟩
    rw [tr1] at e
    exact ⟨u,e⟩
  rintro rfl
  exact nontriv h

namespace Point
variable (h : Point j x y d)
include h

theorem norm_eq : 16*d.norm=(coef j)^2*x^4+10*coef j*side j*x^2*y^2+5*side j^2*y^4 := by
  rw [norm_id,h.H,h.B];ring

theorem formula : (4:S)*d=inc (coef j*x^2)+f*inc (side j*y^2) := by
  rw [←h.H,←h.B,proj,f_val]
  ext1 <;> simp [inc,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]

theorem common {A : Type} [CommRing A] (g : G →+* A) {p : A}
    (px : p∣g x) (py : p∣g y) : p∣2 := by
  obtain ⟨a,b,e⟩ := h.base
  rw [←map_ofNat g,←e,map_add,map_mul,map_mul]
  exact dvd_add (dvd_mul_of_dvd_right px _) (dvd_mul_of_dvd_right py _)

end Point
end GB33.Golden
