import IsoNorm
import Mathlib.Tactic.NormNum
import I27CubicUnit

namespace GB355.Isogeny.T
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

theorem pos_step (x : T) : energy (eps*x)=31*energy x-120*cross x := by
  rw [show eps=⟨⟨4,1⟩,⟨0,-2⟩⟩ by decide]
  simp [energy,cross,N_cast]
  ring

theorem neg_step (x : T) : energy (inv*x)=31*energy x+120*cross x := by
  rw [show inv=⟨⟨4,-1⟩,⟨0,2⟩⟩ by decide]
  simp [energy,cross,N_cast]
  ring

theorem cross_bound (x : T) :
    cross x^2≤(N (2*x.re+x.im):ℤ)*(N x.im:ℤ) := by
  simp [N_cast,cross,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
  nlinarith only [sq_nonneg ((2*x.re.re+x.im.re)*x.im.re+(2*x.re.im+x.im.im)*x.im.im)]

variable {x : T}

theorem elementary (h : size x=1) (a : energy x≤energy (eps*x)) (b : energy x≤energy (inv*x)) :
    x=inc x.re := by
  rw [pos_step] at a
  rw [neg_step] at b
  have q : 0≤energy x-4*cross x := by linarith
  have r : 0≤energy x+4*cross x := by linarith
  have z := pell x
  rw [h,Nat.cast_one] at z
  have le : energy x≤8 := by nlinarith [mul_nonneg q r]
  have g := energy_as x
  have f : N x.im=0 := by
    by_contra t
    have k : N x.im=1 := by omega
    have p := cross_bound x
    rw [k,Nat.cast_one,mul_one] at p
    have : energy x=8 := by omega
    rw [this] at z
    omega
  have t : x.im=0 := by simpa [N,GaussianInt.norm_eq_zero] using f
  ext1 <;> simp [inc,t]

end GB355.Isogeny.T

namespace GB355.Isogeny
variable {R : Type*} [CommRing R] {e d z : R}

def Classes (e d z : R) := ∃ u : R, z=u^3 ∨ z=e*u^3 ∨ z=d*u^3

lemma rotate {a b : R} (eps_inv : e*d=1) (ab : a*b=1) (opt : a=e ∧ b=d ∨ a=d ∧ b=e)
    (h : Classes e d (a*z)) : Classes e d z := by
  obtain ⟨u,g⟩ := h
  have k : b*(a*z)=z := by rw [←mul_assoc,mul_comm b,ab,one_mul]
  have inv_eps : d*e=1 := (mul_comm _ _).trans eps_inv
  rcases opt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with g|g|g
  · exact ⟨u,.inr (.inr (by rw [←g,k]))⟩
  · exact ⟨u,.inl (by rw [g,←mul_assoc,inv_eps,one_mul] at k;exact k.symm)⟩
  · refine ⟨b*u,.inr (.inl ?_)⟩
    rw [g] at k
    rw [←k]
    linear_combination -(b^2*u^3)*ab
  · exact ⟨u,.inr (.inl (by rw [←g,k]))⟩
  · refine ⟨b*u,.inr (.inr ?_)⟩
    rw [g] at k
    rw [←k]
    linear_combination -(b^2*u^3)*ab
  exact ⟨u,.inl (by rw [g,←mul_assoc,eps_inv,one_mul] at k;exact k.symm)⟩


theorem unit_cube {a : G} (u : IsUnit a) : (a^3)^3=a := by
  have e := Cubic.gauss_unit a (Zsqrtd.norm_eq_one_iff.mpr u)
  rw [show (a^3)^3=a*(a^4)^2 by ring,e];ring

namespace T

theorem units (x : T) (h : size x=1) : Classes eps inv x := by
  by_cases a : energy (eps*x)<energy x
  · exact rotate eps_inv eps_inv (.inl ⟨rfl,rfl⟩)
      (units _ (by rw [size_mul,h,show size eps=1 by decide,one_mul]))
  by_cases b : energy (inv*x)<energy x
  · exact rotate eps_inv inv_eps (.inr ⟨rfl,rfl⟩)
      (units _ (by rw [size_mul,h,show size inv=1 by decide,one_mul]))
  have f := elementary h (le_of_not_gt a) (le_of_not_gt b)
  have g : N x.re=1 := by
    have a : size (inc x.re)=1 := by rw [←f,h]
    rw [size,QuadraticAlgebra.norm_algebraMap,N_pow,sq] at a
    exact Nat.eq_one_of_dvd_one ⟨_,a.symm⟩
  exact ⟨inc (x.re^3),.inl (by rw [←map_pow,unit_cube (Zsqrtd.norm_eq_one_iff.mp g),←f])⟩
termination_by (energy x).toNat
decreasing_by all_goals have := energy_nonneg (eps*x);have := energy_nonneg (inv*x);omega

theorem classes (x : T) (h : IsUnit x) : Classes eps inv x :=
  units x (Zsqrtd.norm_eq_one_iff.mpr (h.map QuadraticAlgebra.norm))

end T
end GB355.Isogeny
