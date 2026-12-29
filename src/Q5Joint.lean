import Q5Obstruction

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

/-- Norm of a linear form with coefficients t and β. -/
def binary {A : Type} [CommRing A] (x y : A) :=
  4*x^5-30*x^4*y+120*x^3*y^2-180*x^2*y^3+180*x*y^4-54*y^5

def gramCoeff (r s u : ℤ) : Coef :=
  ![8*s-12*u,-6*s,r-4*s+3*u,2*s,0]

def joint (r s u : ℤ) :=
  16*r^5 - 240*r^4*s - 60*r^4*u + 1920*r^3*s^2 - 2880*r^3*s*u + 5040*r^3*u^2
  - 5760*r^2*s^3 + 10080*r^2*s^2*u - 12960*r^2*s*u^2 - 7560*r^2*u^3
  + 11520*r*s^4 - 34560*r*s^3*u + 60480*r*s^2*u^2 - 25920*r*s*u^3 + 12960*r*u^4
  - 6912*s^5 + 25920*s^4*u - 51840*s^3*u^2 + 38880*s^2*u^3 - 19440*s*u^4 + 2916*u^5

set_option maxHeartbeats 14000000 in
theorem joint_eq (r s u : ℤ) : nm (gramCoeff r s u)=joint r s u := by
  norm_num [nm,d5,d4,d3,minor,matrix,Fin.succAbove,Function.iterate_succ,shiftT,gramCoeff,joint]
  ring

def dot (x y : G) := x.re*y.re+x.im*y.im
set_option maxHeartbeats 14000000 in
theorem joint_binary (x y : G) : joint (dot x x) (dot x y) (dot y y)=(N (binary x y):ℤ) := by
  rw [N_cast]
  norm_num [binary,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul,dot,joint]
  ring


def bet {A : Type} [CommRing A] (t : A) := t^4-4*t^2-2*t+2
theorem bet_sq {A : Type} [CommRing A] {t : A} (h : t^5-5*t^3+5*t-4=0) :
    bet t^2=3*t^2-12 := by
  unfold bet
  linear_combination (t^3-3*t-4)*h

namespace Model
variable (m : Model K)
def yval (x y : G) :=
  (m.t*x.re+bet m.t*y.re)^2+(m.t*x.im+bet m.t*y.im)^2

theorem yval_eq (x y : G) :
    m.yval x y=value m.t (gramCoeff (dot x x) (dot x y) (dot y y)) := by
  have a : m.t*bet m.t=m.t^3-2*m.t^2-3*m.t+4 := by
    unfold bet
    linear_combination m.equation
  simp [yval,gramCoeff,dot,value]
  linear_combination ((y.re:𝓞 K)^2+(y.im:𝓞 K)^2)*(bet_sq m.equation)
    + (2*(x.re:𝓞 K)*y.re+2*(x.im:𝓞 K)*y.im)*a

theorem yval_mag (x y : G) : mag (m.yval x y)=N (binary x y) := by
  rw [mag,m.yval_eq,m.norm,joint_eq,joint_binary,Int.natAbs_natCast]
end Model
end GB33.Quintic
