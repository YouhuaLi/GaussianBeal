import G5Classify

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

open scoped Quintic
open Quintic (L F red view)

theorem cp_five (h : ∀ b, view b x≠0) : IsCoprime (5:G) x := by
  have c := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (Quintic.regular h)
  have k : IsCoprime (5:G) (N x:G) := c.cast
  have e : (N x:G)=x*star x := by
    rw [←Zsqrtd.norm_eq_mul_conj]
    unfold N
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (GaussianInt.norm_nonneg _)]
  rw [e] at k
  exact k.of_isCoprime_of_dvd_right (dvd_mul_right ..)

theorem five_of_proj (h : ∀ b, view b x=0) : (5:G)∣x := by
  have a := h true
  have b := h false
  rw [Quintic.vplus] at a
  rw [Quintic.vminus] at b
  have k := (by decide +kernel : ∀ u w : F, u+2*w=0 → u-2*w=0 → u=0 ∧ w=0) _ _ a b
  rw [←show ((5:ℤ):G)=5 by norm_num,Zsqrtd.intCast_dvd]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp k.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp k.2⟩

namespace Point
variable (h : Point j x y d) {γ : S}
include h

theorem f_unit (e : d=f*γ^5) :
    IsCoprime (5:G) γ.norm ∧ IsCoprime (5:G) (R4 γ.re γ.im) := by
  have q (b : Bool) : view b γ.norm≠0 ∧ view b (R4 γ.re γ.im)≠0 := by
    have a : view b d.im≠0 := by
      rw [h.B,map_mul,map_pow]
      apply mul_ne_zero _ (pow_ne_zero _ (h.nonzero b))
      by_cases z : j=0 <;> simp [side,z,map_ofNat]
      decide
    have i : d.im=4*P γ.re γ.im+7*Q γ.re γ.im := by
      rw [e,f_val,fifth]
      simp;ring
    rw [i] at a
    simp only [P,Q,R4,map_mul,map_add,map_pow,map_ofNat] at a
    have g := (by decide +kernel : ∀ a b : F, 4*P a b+7*Q a b≠0 →
      a*a+a*b-b*b≠0 ∧ R4 a b≠0) (view b γ.re) (view b γ.im)
    rw [QuadraticAlgebra.norm_def]
    simp only [R4,map_mul,map_add,map_pow,map_sub,map_ofNat,one_mul]
    exact g a
  exact ⟨cp_five (fun b => (q b).1),cp_five (fun b => (q b).2)⟩

theorem x_four (e : d=f*γ^5) : (5:G)^4∣x := by
  obtain ⟨w,t⟩ := h.pow
  rw [e,map_mul,map_pow,show f.norm=5 by decide] at t
  have z : (5:G)∣w := by
    apply five_of_proj
    intro b
    apply eq_zero_of_pow_eq_zero (n:=5)
    rw [←map_pow,←t,map_mul,map_mul (view b) 5,map_ofNat,show (5:F)=0 by decide,zero_mul,mul_zero]
  have c : IsCoprime (5:G) (fac j) := by
    apply cp_five
    intro b
    by_cases k : j=0 <;> simp [fac,k,map_ofNat]
    decide
  have p : IsCoprime (5:G) (fac j*γ.norm^5) :=
    c.mul_right ((h.f_unit e).1.pow_right)
  have a := pow_dvd_pow_of_dvd z 5
  rw [←t,show fac j*x*(5*γ.norm^5)=5*(x*(fac j*γ.norm^5)) by ring,pow_succ' (5:G) 4] at a
  exact (p.pow_left (m:=4)).dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (by decide : (5:G)≠0)).mp a)

theorem deep (e : d=f*γ^5) : (5:G)^6∣γ.im ∧ γ.im≠0 := by
  have a : coef j*x^2= -25*(γ.im*R4 γ.re γ.im) := by
    rw [←h.H,e,half_proj,fifth]
    simp [proj,f_val,Q];ring
  have c := pow_dvd_pow_of_dvd (h.x_four e) 2
  have t := dvd_mul_of_dvd_right c (coef j)
  rw [a,←pow_mul,show (5:G)^(4*2)=(-25)*(-(5^6)) by ring] at t
  have r := (mul_dvd_mul_iff_left (by decide : (-25:G)≠0)).mp t
  rw [neg_dvd] at r
  refine ⟨((h.f_unit e).2.pow_left (m:=6)).dvd_of_dvd_mul_right r,?_⟩
  intro z
  rw [z,zero_mul,mul_zero] at a
  have n : coef j≠0 := by by_cases k : j=0 <;> simp [coef,k]
  exact mul_ne_zero n (pow_ne_zero 2 h.nx) a

end Point
end GB33.Golden
