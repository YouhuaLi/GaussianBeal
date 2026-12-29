import G5Point

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

def δ (b : Bool) : S := if b then ⟨Quintic.gi,1⟩ else ⟨-Quintic.gi,1⟩
def disc : S := 2*φ-1

theorem disc_sq : disc^2=5 := by decide
theorem split5 : (5:S)=(δ true*δ false)^2*ψ^2 := by decide
theorem split_f : f=δ true*δ false*φ^2 := by decide
theorem f_disc : f=disc*φ^3 := by decide
theorem phi_unit : IsUnit φ := unit_size (by decide)
theorem psi_unit : IsUnit ψ := unit_size (by decide)
theorem delta_size (b : Bool) : size (δ b)=5 := by cases b <;> decide
theorem five_dvd (b : Bool) : δ b∣(5:S) := by
  rw [split5]
  exact dvd_mul_of_dvd_left (dvd_pow (by cases b <;> simp) (by decide : 2≠0)) _

theorem delta_prime (b : Bool) : Prime (δ b) := by
  apply irreducible_iff_prime.mp
  refine ⟨fun u => (by decide : (5:ℕ)≠1) ((delta_size b).symm.trans (size_unit u)),?_⟩
  intro a c e
  have k := delta_size b
  rw [e,size_mul] at k
  rcases (by decide : (5:ℕ).Prime).eq_one_or_self_of_dvd (size a) ⟨size c,k.symm⟩ with h|h
  · exact .inl (unit_size h)
  rw [h] at k
  exact .inr (unit_size (by omega))

theorem delta_other : ¬δ true∣δ false := by
  rintro ⟨z,hz⟩
  have t : δ true∣δ true-δ false := dvd_sub dvd_rfl ⟨_,hz⟩
  obtain ⟨w,hw⟩ := t
  have d : size (δ true-δ false)=16 := by decide
  rw [hw,size_mul,delta_size] at d
  omega

theorem delta_cp : IsCoprime (δ true) (δ false) :=
  (delta_prime true).coprime_iff_not_dvd.mpr delta_other

theorem not_pair_sq (b : Bool) : ¬δ b^2∣f := by
  have h : IsCoprime (δ b) (δ (!b)*φ^2) := by
    apply IsCoprime.mul_right
    · cases b
      · exact delta_cp.symm
      · exact delta_cp
    exact ⟨0,ψ^2,by rw [zero_mul,zero_add,←mul_pow,invφ,one_pow]⟩
  rw [show f=δ b*(δ (!b)*φ^2) by cases b <;> decide,sq]
  intro e
  have a := (mul_dvd_mul_iff_left (delta_prime b).ne_zero).mp e
  exact (delta_prime b).not_isUnit (h.isUnit_of_dvd' dvd_rfl a)

theorem class_of_five {p : S} (pr : Prime p) (h : p∣5) : ∃ b, Associated p (δ b) := by
  rw [split5] at h
  rcases pr.dvd_or_dvd h with a|a
  · rcases pr.dvd_or_dvd (pr.dvd_of_dvd_pow a) with t|t
    · exact ⟨true,pr.irreducible.associated_of_dvd (delta_prime _).irreducible t⟩
    exact ⟨false,pr.irreducible.associated_of_dvd (delta_prime _).irreducible t⟩
  exact (pr.not_isUnit (isUnit_of_dvd_one (a.trans ⟨φ^2,by decide⟩))).elim

theorem divides_five {p : S} (pr : Prime p) (g : p∣f) : p∣5 := by
  rw [f_disc] at g
  rcases pr.dvd_or_dvd g with a|a
  · rw [←disc_sq];exact dvd_pow a (by decide)
  exact (pr.not_isUnit (isUnit_of_dvd_one (a.trans ⟨ψ^3,by decide⟩))).elim

end GB33.Golden
