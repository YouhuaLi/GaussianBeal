import Q5Joint
import Q5Relative

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

section
variable {A : Type} [CommRing A]
def linear (t x y : A) := t*x+bet t*y
def other (w x y : A) := w^4-5*w^2*(x^2-3*y^2)+5*(x^2-3*y^2)^2

set_option maxHeartbeats 7000000 in
theorem binary_factor {t : A} (h : t^5-5*t^3+5*t-4=0) (x y : A) :
    linear t x y*other (linear t x y) x y=binary x y := by
  unfold linear bet other binary
  linear_combination (y^5*(t^15 - 15*t^13 - 10*t^12 + 90*t^11 + 114*t^10 - 235*t^9 - 480*t^8 + 150*t^7 + 830*t^6 + 297*t^5 - 480*t^4 - 215*t^3 + 210*t^2 + 60*t - 74)
      + x^5
      + x^4*(5*y*t^3 - 10*y*t - 10*y)
      + x^3*(10*y^2*t^6 - 45*y^2*t^4 - 40*y^2*t^3 + 45*y^2*t^2 + 60*y^2*t + 30*y^2)
      + x^2*(10*y^3*t^9 - 75*y^3*t^7 - 60*y^3*t^6 + 175*y^3*t^5 + 250*y^3*t^4 - 20*y^3*t^3 - 190*y^3*t^2 - 70*y^3*t - 20*y^3)
      + x*(5*y^4*t^12 - 55*y^4*t^10 - 40*y^4*t^9 + 220*y^4*t^8 + 300*y^4*t^7 - 265*y^4*t^6 - 680*y^4*t^5 - 180*y^4*t^4 + 300*y^4*t^3 + 145*y^4*t^2 - 20*y^4*t + 45*y^4))*h

lemma impossible [IsDomain A] {t x y b u v : A}
    (nt : (30:A)≠0) (h : b^2=3*t^2-12) (hw : t*x+b*y=0)
    (hq : 5*(x^2-3*y^2)^2=0) (cp : u*x+v*y=6) : False := by
  have a : (6:A)≠0 ∧ (5:A)≠0 :=
    mul_ne_zero_iff.mp (show (6:A)*5≠0 by rw [show (6:A)*5=30 by ring];exact nt)
  have g : (2:A)≠0 :=
    left_ne_zero_of_mul (show (2:A)*3≠0 by rw [show (2:A)*3=6 by ring];exact a.1)
  have d : (12:A)≠0 := by rw [show (12:A)=2*6 by ring];exact mul_ne_zero g a.1
  have hn := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq).resolve_left a.2)
  have e : 12*y^2=0 := by
    linear_combination (t*x-b*y)*hw + y^2*h - t^2*hn
  have ny := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left d)
  rw [ny] at hn
  ring_nf at hn
  have nx := eq_zero_of_pow_eq_zero hn
  rw [ny,nx,mul_zero,mul_zero,add_zero] at cp
  exact a.1 cp.symm

theorem coprime_other {t x y u v : A} (ht : t^5-5*t^3+5*t-4=0)
    (cp : u*x+v*y=6) :
    (30:A)∈(Ideal.span {(linear t x y)^4,other (linear t x y) x y}).radical := by
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro P ⟨hp,pr⟩
  have : P.IsPrime := pr
  have a : linear t x y∈P := pr.mem_of_pow_mem 4 (hp (Ideal.subset_span (by simp)))
  have q : other (linear t x y) x y∈P := hp (Ideal.subset_span (by simp))
  let f := Ideal.Quotient.mk P
  have af : f (linear t x y)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr a
  have qf : f (other (linear t x y) x y)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr q
  simp [other,af,map_ofNat] at qf
  have hf := congrArg f (bet_sq ht)
  have cf := congrArg f cp
  simp only [linear,map_mul,map_add,map_ofNat,map_sub,map_pow] at af hf cf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_ofNat]
  by_contra nt
  exact impossible nt hf af (by simpa using qf) cf

end
end GB33.Quintic
