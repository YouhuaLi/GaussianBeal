import G5Bound

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

theorem x_fifth (h : Point 0 x y d) (cp : IsCoprime (5:G) x) : ∃ w : G, x=w^5 := by
  have l : IsCoprime x d.norm := by
    apply isCoprime_of_prime_dvd (fun g => h.nx g.1)
    intro p pr a b
    have s := dvd_mul_of_dvd_right b 16
    rw [h.norm_eq] at s
    have w : p∣5*side 0^2*y^4 := by
      have r := dvd_add (dvd_mul_of_dvd_right (dvd_pow a (by decide : 4≠0)) ((coef 0)^2))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow a (by decide : 2≠0))
          (10*coef 0*side 0)) (y^2))
      simpa using dvd_sub s r
    rcases pr.dvd_or_dvd w with c|c
    · rcases pr.dvd_or_dvd c with q|q
      · exact pr.not_isUnit (cp.isUnit_of_dvd' q a)
      have z := pr.dvd_of_dvd_pow q
      rw [show side 0= -3 by rfl,dvd_neg] at z
      exact pr.not_isUnit (h.three.isUnit_of_dvd' b z)
    have k : p∣2 := h.common (RingHom.id G) a (pr.dvd_of_dvd_pow c)
    exact pr.not_isUnit (h.two.isUnit_of_dvd' b k)
  obtain ⟨u,e⟩ := h.pow
  rw [show fac 0=1 by rfl,one_mul] at e
  obtain ⟨z,t,g⟩ := exists_associated_pow_of_mul_eq_pow' l e
  exact ⟨z*(t:G),by rw [mul_pow,Quintic.unit_five (show N (t:G)=1 from
    Zsqrtd.norm_eq_one_iff.mpr t.isUnit),g]⟩

def H {A : Type} [CommRing A] (r s : A) := 4*Q r s-7*P r s

structure Targets (r s : G) : Prop where
  first : ∃ y : G, P r s= -3*y^2
  second : ∃ w : G, H r s=w^10 ∧ IsCoprime (5:G) w
  nr : r≠0
  smallR : N r≤624000
  smallS : N s≤416000

theorem last_targets (narrow : ∃ j v, j≤1 ∧ Quintic.Narrow j (rho^j*v^5)) : ∃ r s, Targets r s := by
  obtain ⟨x,y,d,k,c,γ,e,g⟩ := last_form narrow
  have u : P γ.re γ.im= -3*y^2 := by
    have r := k.B
    rw [e,fifth,show ψ=⟨-1,1⟩ by decide] at r
    simpa [side] using r
  have t : H γ.re γ.im=x^2 := by
    have z := k.H
    rw [e,fifth,show ψ=⟨-1,1⟩ by decide] at z
    simp [proj,coef] at z
    rw [H]
    linear_combination z
  refine ⟨γ.re,γ.im,⟨y,u⟩,?_,?_,?_,?_⟩
  · obtain ⟨w,z⟩ := x_fifth k c
    exact ⟨w,by rw [t,z,←pow_mul],c.of_isCoprime_of_dvd_right
      (by rw [z];exact dvd_pow_self _ (by decide))⟩
  · intro z
    apply k.neq rfl
    rw [H,z,P,Q,R4] at t
    rw [z,P] at u
    apply mul_left_cancel₀ (show (3:G)≠0 by decide)
    linear_combination -3*t-u
  · have r := length γ
    omega
  have q := energy_as γ
  omega

end GB33.Golden
