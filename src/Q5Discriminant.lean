import Q5Det
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace Real

def moment (n : ℕ) : ℤ :=
  let A := matrix ((shiftT^[n]) ![1,0,0,0,0])
  A 0 0 + A 1 1 + A 2 2 + A 3 3 + A 4 4

def gram : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => moment (i.val+j.val)

namespace Model
variable (m : Model K)
theorem moments (n : ℕ) : Algebra.trace ℤ (𝓞 K) (m.t^n)=moment n := by
  have h := m.trace_eq ((shiftT^[n]) ![1,0,0,0,0])
  rw [m.shift_pow,show value m.t ![1,0,0,0,0]=1 by simp [value],one_mul] at h
  rw [h]
  simp only [moment,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_succ]
  simp
  ring

theorem discr_power : Algebra.discr ℤ (fun i : Fin 5 => m.t^i.val)=450000 := by
  have H : Algebra.traceMatrix ℤ (fun i : Fin 5 => m.t^i.val)=gram := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,←pow_add,m.moments]
    rfl
  rw [Algebra.discr_def,H,det5]
  decide +kernel

include m in
theorem discr_dvd : NumberField.discr K ∣ 450000 := by
  let a := RingOfIntegers.basis K
  have h : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K))=5 := by
    rw [←finrank_eq_card_basis a,RingOfIntegers.rank,m.dim]
  let b := a.reindex (Fintype.equivFinOfCardEq h)
  let v : Fin 5 → 𝓞 K := fun i => m.t^i.val
  let P : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => b.repr (v j) i
  have eq : Matrix.vecMul b (P.map (algebraMap ℤ (𝓞 K)))=v := by
    funext j
    simpa [Matrix.vecMul,dotProduct,P,Algebra.smul_def,mul_comm] using b.sum_repr (v j)
  have e := Algebra.discr_of_matrix_vecMul b P
  rw [eq,NumberField.discr_eq_discr K b,show Algebra.discr ℤ v=450000 from m.discr_power] at e
  exact ⟨P.det^2,e.trans (mul_comm ..)⟩

include m in
theorem complex_le : nrComplexPlaces K≤2 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [m.dim] at h
  omega

include m in
theorem minkowski : ⌊(4 / π) ^ nrComplexPlaces K *
    (((finrank ℚ K).factorial:ℝ) / (finrank ℚ K) ^ (finrank ℚ K) *
      √|(NumberField.discr K:ℝ)|)⌋₊ ≤ 42 := by
  have dc : |NumberField.discr K| ≤ 450000 := by
    apply Int.le_of_dvd (by decide : (0:ℤ)<450000)
    rcases le_total 0 (NumberField.discr K) with l|l
    · rw [abs_of_nonneg l]; exact m.discr_dvd
    rw [abs_of_nonpos l,neg_dvd];exact m.discr_dvd
  have ds : √|(NumberField.discr K:ℝ)|≤671 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, (show |(NumberField.discr K:ℝ)|≤450000 by exact_mod_cast dc).trans (by norm_num)⟩
  have p : 4/π≤1.28 := by
    rw [div_le_iff₀ pi_pos]
    linarith only [Real.pi_gt_d2]
  have pp : (4/π)^nrComplexPlaces K≤1.28^2 :=
    (pow_le_pow_left₀ (by positivity) p _).trans (pow_le_pow_right₀ (by norm_num) m.complex_le)
  rw [m.dim]
  have h := mul_le_mul pp (mul_le_mul_of_nonneg_left ds
    (by positivity : 0≤((5:ℕ).factorial:ℝ)/(5:ℝ)^5)) (by positivity) (by positivity)
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by norm_num; positivity)).mpr
  push_cast
  exact h.trans_lt (by norm_num [Nat.factorial])

end Model
end GB33.Quintic
