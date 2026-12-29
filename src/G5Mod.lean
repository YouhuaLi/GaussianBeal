import G5Extract

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

open scoped Quintic
open Quintic (L F red view hit)
def val0 {A : Type} [CommRing A] (x y : A) :=
  11*x*(x^4-30*x^2*y^2+45*y^4)
def val1 {A : Type} [CommRing A] (x y : A) :=
  99*x*(9*x^4-30*x^2*y^2+5*y^4)

set_option maxHeartbeats 10000000 in
theorem mod25 : ∀ x y : L,
    (hit (val0 x y) → (red x)^2=(red y)^2 ∨ red x=0) ∧
    (hit (val1 x y) → red x=0) := by decide +kernel

namespace Point
variable (h : Point j x y d)
include h
theorem projected (b : Bool) :
    view b x=0 ∨ (j=0 ∧ view b x^2=view b y^2) := by
  let g := Quintic.proj b
  have n := congrArg g h.norm_eq
  obtain ⟨u,r⟩ := h.pow
  have o := congrArg g r
  have fl : hit (g (fac j)*g x*g d.norm) := by
    rw [map_mul,map_mul,map_pow] at o
    rw [o];exact Quintic.hits _
  have k := mod25 (g x) (g y)
  have e := h.range
  interval_cases j
  · have q : 16*g d.norm=(g x)^4-30*(g x)^2*(g y)^2+45*(g y)^4 := by
      simp [coef,side,map_ofNat] at n
      linear_combination n
    have z : val0 (g x) (g y)=g (fac 0)*g x*g d.norm := by
      rw [val0,←q,fac];norm_num
      rw [show (11:L)*g x*(16*g d.norm)=(11*16:L)*g x*g d.norm by ring,
        show (11:L)*16=1 by decide,one_mul]
    rw [←z] at fl
    exact (k.1 fl).symm.imp_right (fun m => ⟨rfl,m⟩)
  have q : 16*g d.norm=9*(g x)^4-30*(g x)^2*(g y)^2+5*(g y)^4 := by
    simp [coef,side,map_ofNat] at n
    linear_combination n
  have z : val1 (g x) (g y)=g (fac 1)*g x*g d.norm := by
    rw [val1,←q,show fac 1=9 by decide,map_ofNat,
      show (99:L)*g x*(16*g d.norm)=(99*16:L)*g x*g d.norm by ring,
      show (99:L)*16=9 by decide]
  rw [←z] at fl
  exact .inl (k.2 fl)

theorem nonzero (b : Bool) : view b y≠0 := by
  intro e
  have z : view b x=0 := by
    rcases h.projected b with a|⟨_,a⟩
    · exact a
    rw [e,zero_pow (by decide : 2≠0)] at a
    exact eq_zero_of_pow_eq_zero a
  obtain ⟨s,t,g⟩ := h.base
  have u := congrArg (view b) g
  rw [map_add,map_mul,map_mul,z,e,mul_zero,mul_zero,add_zero,map_ofNat] at u
  exact (by decide : (0:F)≠2) u

end Point
end GB33.Golden
