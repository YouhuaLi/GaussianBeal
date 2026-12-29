import IsoMark
import Mathlib.Data.ZMod.Basic

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

variable {a b e u v h : G} {j : Case}

abbrev Nine := QuadraticAlgebra (ZMod 9) (-1) 0
def modulo : G →+* Nine := Zsqrtd.lift ⟨QuadraticAlgebra.omega,by
  rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
  ext1 <;> simp <;> rfl⟩

theorem residue (j : Case) (a b : ZMod 9) (t : 8*modulo j.δ+5*(⟨a,b⟩:Nine)^3=0) :
    j=Case.plain := by
  have l : ∀ a b : ZMod 9, 8*modulo Case.both.δ+5*(⟨a,b⟩:Nine)^3≠0 := by decide +kernel
  have r : ∀ a b : ZMod 9, 8*modulo Case.split.δ+5*(⟨a,b⟩:Nine)^3≠0 := by decide +kernel
  cases j
  · rfl
  · exact (l _ _ t).elim
  exact (r _ _ t).elim

theorem local_nine (cb : IsCoprime b 3) (dv : (9:G)∣8*j.δ*b^3+5*v^3) :
    j=Case.plain := by
  obtain ⟨r,s,k⟩ := (show IsCoprime b 9 by rw [show (9:G)=3^2 by decide];exact cb.pow_right)
  have f : (9:G)∣8*j.δ+5*(v*r)^3 := by
    obtain ⟨d,hd⟩ := dv
    refine ⟨d*r^3+8*j.δ*s*((r*b)^2+r*b+1),?_⟩
    linear_combination r^3*hd-8*j.δ*((r*b)^2+r*b+1)*k
  obtain ⟨w,hw⟩ := f
  have g := congrArg modulo hw
  simp only [map_add,map_mul,map_pow,map_ofNat,show (9:Nine)=0 by decide,zero_mul] at g
  generalize modulo v * modulo r=x at g
  exact residue j x.re x.im g

theorem obstruction (ce : IsCoprime e b) (hu : IsUnit h)
    (real : 8*e=4*(u^3-45*u*v^2)-15*h*(3*u^2*v-15*v^3))
    (imag : 96*j.δ*b^3=h*(u^3-45*u*v^2)+4*(3*u^2*v-15*v^3)) : j=Case.plain := by
  have du : (3:G)∣h*u^3 := by
    refine ⟨32*j.δ*b^3+15*h*u*v^2-4*u^2*v+20*v^3,?_⟩
    linear_combination -imag
  obtain ⟨t,rfl⟩ := Cubic.prime3.dvd_of_dvd_pow (n:=3) (hu.dvd_mul_left.mp du)
  have de : (3:G)∣8*e := by
    exact ⟨4*(9*t^3-45*t*v^2)-5*h*(3*(3*t)^2*v-15*v^3),by linear_combination real⟩
  have de' := (Cubic.prime3.dvd_or_dvd de).resolve_left (by
    intro l
    obtain ⟨d,f⟩ := l
    have a := congrArg Zsqrtd.re f
    simp [Zsqrtd.re_ofNat,Zsqrtd.im_ofNat] at a
    omega)
  have c : IsCoprime b 3 := ce.symm.of_isCoprime_of_dvd_right de'
  apply local_nine (v:=v) c
  have k : (27:G)∣12*(8*j.δ*b^3+5*v^3) := by
    exact ⟨h*(t^3-5*t*v^2)+4*t^2*v,by linear_combination imag⟩
  have w : (9:G)∣4*(8*j.δ*b^3+5*v^3) := by
    obtain ⟨z,l⟩ := k
    refine ⟨z,mul_left_cancel₀ (by decide : (3:G)≠0) ?_⟩
    linear_combination l
  exact (show IsCoprime (9:G) 4 from ⟨1,-2,by decide⟩).dvd_of_dvd_mul_left w

def tag (h : G) : T := ⟨4-h,2*h⟩

theorem tag_re (h : G) (r : T) :
    8*(tag h*r^3).re+4*(tag h*r^3).im=
      4*(tr r^3-45*tr r*r.im^2)-15*h*(3*tr r^2*r.im-15*r.im^3) := by
  rw [show r^3=r*r*r by ring]
  simp [tag,tr]
  ring

theorem tag_im (h : G) (r : T) :
    4*(tag h*r^3).im=h*(tr r^3-45*tr r*r.im^2)+4*(3*tr r^2*r.im-15*r.im^3) := by
  rw [show r^3=r*r*r by ring]
  simp [tag,tr]
  ring

theorem from_tag (p : Raw j.dual a b e) (u : IsUnit h) {r : T}
    (f : second j b e=tag h*r^3) : j=Case.plain := by
  apply obstruction (u:=tr r) (v:=r.im) p.ecp u
  · rw [←tag_re,←f]
    simp [second,mark]
    ring
  rw [←tag_im,←f]
  simp [second,mark]
  ring

theorem raw_other (p : Raw j.dual a b e) (n : j ≠ Case.plain) :
    ∃ r : T, second j b e=r^3 := by
  obtain ⟨r,f|f|f⟩ := extend_classes T.classes p.secondary
  · exact ⟨_,f⟩
  · rw [show T.eps=tag (-ii) by decide] at f
    exact (n (from_tag p ii_unit.neg f)).elim
  rw [show T.inv=tag ii by decide] at f
  exact (n (from_tag p ii_unit f)).elim

end GB355.Isogeny
