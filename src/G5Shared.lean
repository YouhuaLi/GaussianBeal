import G5Split

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

namespace Point
variable (h : Point j x y d) {p : S}

include h
theorem small (pr : Prime p) (pd : p∣d) : ¬p∣2 ∧ ¬p∣3 := by
  have n : p∣inc d.norm := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact dvd_mul_of_dvd_left pd _
  have a := h.two.map inc
  have b := h.three.map inc
  rw [map_ofNat] at a b
  exact ⟨fun e => pr.not_isUnit (a.isUnit_of_dvd' n e),fun e => pr.not_isUnit (b.isUnit_of_dvd' n e)⟩

theorem avoid (pr : Prime p) (pd : p∣d) :
    ¬p∣inc (coef j) ∧ ¬p∣inc (side j) ∧ ¬p∣inc (fac j) := by
  have k := (h.small pr pd).2
  have z : ¬p∣1 := fun t => pr.not_isUnit (isUnit_of_dvd_one t)
  have a : ¬p∣9 := by
    rw [show (9:S)=3^2 by ring];exact fun t => k (pr.dvd_of_dvd_pow t)
  by_cases e : j=0 <;> simp [coef,side,fac,e,map_ofNat,z,k,a]

theorem x_five (pr : Prime p) (pd : p∣d) : p∣inc x ↔ p∣5 := by
  have a := h.avoid pr pd
  have e := dvd_mul_of_dvd_right pd 4
  rw [h.formula,map_mul,map_pow,map_mul,map_pow] at e
  constructor
  · intro z
    have u := dvd_sub e (dvd_mul_of_dvd_right (dvd_pow z (by decide : 2≠0)) (inc (coef j)))
    rw [add_sub_cancel_left] at u
    rcases pr.dvd_or_dvd u with g|g
    · exact divides_five pr g
    have t := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd g).resolve_left a.2.1)
    exact ((h.small pr pd).1 (h.common inc z t)).elim
  intro g
  have pf : p∣f := by
    rw [f_disc]
    rw [←disc_sq] at g
    exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow g) _
  have u := dvd_sub e (dvd_mul_of_dvd_left pf (inc (side j)*inc y^2))
  rw [add_sub_cancel_right] at u
  exact pr.dvd_of_dvd_pow ((pr.dvd_or_dvd u).resolve_left a.1)

theorem shared (pr : Prime p) (pd : p∣d) (q : p∣inc (fac j)*inc x*star d) : p∣5 := by
  have a := h.avoid pr pd
  rcases pr.dvd_or_dvd q with e|e
  · exact (h.x_five pr pd).mp ((pr.dvd_or_dvd e).resolve_left a.2.2)
  have t := dvd_sub pd e
  have r : d-star d=disc*inc d.im := by
    rw [show disc=⟨-1,2⟩ by decide]
    ext1 <;> simp [inc];ring
  rw [r,h.B,map_mul,map_pow] at t
  rcases pr.dvd_or_dvd t with g|g
  · rw [←disc_sq];exact dvd_pow g (by decide)
  have u := dvd_mul_of_dvd_right pd 4
  rw [h.formula,map_mul,map_pow,map_mul,map_pow] at u
  have v := dvd_sub u (dvd_mul_of_dvd_right g f)
  rw [add_sub_cancel_right] at v
  exact (h.x_five pr pd).mp (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd v).resolve_left a.1))

theorem shallow (b : Bool) : ¬δ b^2∣d := by
  intro q
  have pr := delta_prime b
  have t : δ b∣d := (dvd_pow_self _ (by decide : 2≠0)).trans q
  have a := (h.x_five pr t).mpr (five_dvd b)
  have u : ¬δ b∣inc y := fun e => (h.small pr t).1 (h.common inc a e)
  have v := dvd_mul_of_dvd_right q 4
  rw [h.formula,map_mul,map_pow,map_mul,map_pow] at v
  have z := dvd_sub v (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a 2) (inc (coef j)))
  rw [add_sub_cancel_left] at z
  have cp := (pr.coprime_iff_not_dvd.mpr (h.avoid pr t).2.1).mul_right
    ((pr.coprime_iff_not_dvd.mpr u).pow_right (n:=2))
  exact not_pair_sq b ((cp.pow_left (m:=2)).dvd_of_dvd_mul_right z)

end Point
end GB33.Golden
