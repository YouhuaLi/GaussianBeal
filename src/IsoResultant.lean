import IsoChord
import IsoLift

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

/-- Compatibility of the dual map with the second shift. -/
theorem psi_shift {x z : K} (nx : x≠0) (nz : z≠0) (h : B (-27*2000) x z 15=0) :
    B 2000 (psi 2000 x) (psi 2000 z) (-105)=0 := by
  let p := x^4*z^4 + 1920*x^4*z^3 + 950400*x^4*z^2 + 27648000*x^4*z + 207360000*x^4 +
    1920*x^3*z^4 - 1670400*x^3*z^3 - 27216000*x^3*z^2 - 414720000*x^3*z + 192844800000*x^3 +
    950400*x^2*z^4 - 27216000*x^2*z^3 + 1866240000*x^2*z^2 - 205286400000*x^2*z -
    2939328000000*x^2 + 27648000*x*z^4 - 414720000*x*z^3 - 205286400000*x*z^2 +
    6065280000000*x*z - 44789760000000*x + 207360000*z^4 + 192844800000*z^3 -
    2939328000000*z^2 - 44789760000000*z + 671846400000000
  have q : 9^4*x^4*z^4*B 2000 (psi 2000 x) (psi 2000 z) (-105)=p*B (-27*2000) x z 15 := by
    unfold p B psi phi
    field_simp
    ring
  rw [h,mul_zero] at q
  exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ nx)) (pow_ne_zero _ nz))

def Res (a b c d e f : K) := (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

theorem resultant {a b c d e f y : K} (p : a*y^2+b*y+c=0) (q : d*y^2+e*y+f=0) :
    Res a b c d e f=0 := by
  have u : a*f-c*d= -(a*e-b*d)*y := by linear_combination a*q-d*p
  have v : b*f-c*e=(a*e-b*d)*y^2 := by linear_combination b*q-e*p
  rw [Res,u,v]
  ring

def ca (x r : K) := (x-r)^2
def cb (k x r : K) := -2*(x*r*(x+r)+2*k)
def cc (k x r : K) := x^2*r^2-4*k*(x+r)

theorem expand_B (k x y r : K) : B k x y r=ca x r*y^2+cb k x r*y+cc k x r := by
  unfold B ca cb cc
  ring

def symprod (a b c s p : K) := a^2*p^2+a*b*p*s+a*c*(s^2-2*p)+b^2*p+b*c*s+c^2

theorem pair_B (k x z r t : K) :
    B k x z r*B k x z t=symprod (ca x z) (cb k x z) (cc k x z) (r+t) (r*t) := by
  rw [B.rotate k x r z,B.rotate k x t z,expand_B,expand_B,symprod]
  ring

theorem combine {x y z r t : K} (p : B 2000 x y 20=0) (q : B 2000 y z (-105)=0)
    (hs : r+t=584/25) (hp : r*t=8144/25) :
    B 2000 x z r=0 ∨ B 2000 x z t=0 := by
  rw [expand_B] at p
  rw [B.swap,expand_B] at q
  have h := resultant p q
  apply mul_eq_zero.mp
  rw [pair_B,hs,hp]
  unfold symprod ca cb cc
  unfold Res ca cb cc at h
  linear_combination h/125^4

end GB355.Isogeny
