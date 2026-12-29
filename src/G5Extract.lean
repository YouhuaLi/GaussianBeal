import G5Shared

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

def mask (a b : Bool) : S := (if a then δ true else 1)*(if b then δ false else 1)
def unitRep (a b : Bool) (k : ℕ) := mask a b*φ^k

lemma mask_dvd (a b : Bool) : mask a b∣(5:S) := by
  cases a <;> cases b
  · simp [mask]
  · simpa [mask] using five_dvd false
  · simpa [mask] using five_dvd true
  exact ⟨δ true*δ false*ψ^2,by decide⟩

lemma pick_mask (d : S) :
    ∃ a b, ∃ r : S, d=mask a b*r ∧ ∀ c, δ c∣d → δ c∣mask a b := by
  by_cases x : δ true∣d <;> by_cases y : δ false∣d
  · obtain ⟨r,hr⟩ := delta_cp.mul_dvd x y
    exact ⟨true,true,r,hr,by intro c _;cases c <;> simp [mask]⟩
  · obtain ⟨r,hr⟩ := x
    refine ⟨true,false,r,by simpa [mask] using hr,?_⟩
    intro c hc
    cases c
    · exact (y hc).elim
    simp [mask]
  · obtain ⟨r,hr⟩ := y
    refine ⟨false,true,r,by simpa [mask] using hr,?_⟩
    intro c hc
    cases c
    · simp [mask]
    exact (x hc).elim
  exact ⟨false,false,d,by simp [mask],by intro c hc;cases c <;> contradiction⟩

namespace Point
variable (h : Point j x y d)
include h

theorem extract : ∃ a b k, ∃ γ : S, k<5 ∧ d=unitRep a b k*γ^5 := by
  obtain ⟨a,b,r,hr,hit⟩ := pick_mask d
  have n : r≠0 := by
    intro e
    apply h.nd
    rw [hr,e,mul_zero];decide
  have disjoint : IsCoprime r (mask a b*(inc (fac j)*inc x*star d)) := by
    apply isCoprime_of_prime_dvd (fun g => n g.1)
    intro p pr u v
    have pd : p∣d := by rw [hr];exact dvd_mul_of_dvd_right u _
    have l : p∣5 := by
      rcases pr.dvd_or_dvd v with g|g
      · exact g.trans (mask_dvd a b)
      exact h.shared pr pd g
    obtain ⟨c,hc⟩ := class_of_five pr l
    have k := hit c (hc.symm.dvd.trans pd)
    apply h.shallow c
    rw [sq,hr]
    exact mul_dvd_mul k (hc.symm.dvd.trans u)
  obtain ⟨w,q⟩ := h.pow
  have eq : r*(mask a b*(inc (fac j)*inc x*star d))=inc w^5 := by
    rw [←map_pow,←q,map_mul,map_mul,QuadraticAlgebra.algebraMap_norm_eq_mul_star,hr]
    ring
  obtain ⟨z,u,g⟩ := exists_associated_pow_of_mul_eq_pow' disjoint eq
  obtain ⟨k,v,le,e⟩ := unit_classes u (size_unit u.isUnit)
  refine ⟨a,b,k,z*v,le,?_⟩
  rw [hr,←g,e,unitRep,mul_pow];ring

end Point
end GB33.Golden
