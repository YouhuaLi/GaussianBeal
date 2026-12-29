/-
SPDX-License-Identifier: Apache-2.0
Deductions from the local estimates and the lower bounds on the remaining rows.
-/
import SharpMeasure

noncomputable section

namespace GaussDSharp
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

variable {r s x y U V : ℝ}

lemma Estimate.swap (h : Estimate r s x y U V) : Estimate s r x y V U := by
  unfold Estimate at *
  rw [add_comm (r * log U), add_comm (Real.sqrt V)]
  exact h

def Charge (x y : ℝ) : ℝ :=
  (x + 1/2) * log 2 + (y + 1/4) * log 3 - 0.3028927

lemma Estimate.uniform (h : Estimate r s x y U V) (hu : 0 < U) (huv : U ≤ V) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + log 2 / 6 := by
  have hv := hu.trans_le huv
  have a := Real.sqrt_le_sqrt huv
  have b : Real.sqrt U + Real.sqrt V ≤ 2 * Real.sqrt V := by linarith
  have d := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_sqrt hv.le] at d
  unfold Estimate at h
  unfold Charge
  linarith only [d,h]

lemma Estimate.far (h : Estimate r s x y U V) (hu : 0 < U) (hv : 0 < V)
    (k : ℕ) (hl : log U + 2 * k * log 2 ≤ log V) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + (1 / 2^k) / 6 := by
  have t : Real.sqrt U ≤ (1 / 2^k) * Real.sqrt V := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by norm_num) (by positivity),log_one,log_pow,log_sqrt hu.le,log_sqrt hv.le]
    linarith
  have b : Real.sqrt U + Real.sqrt V ≤ (1 + 1 / 2^k) * Real.sqrt V := by linarith
  have d := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_sqrt hv.le] at d
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/2^k by positivity)
  unfold Estimate at h
  unfold Charge
  linarith only [h,e,d]

/-- On the last short interval the cubic polynomial gives a sharp enough secant. -/
lemma Estimate.near (h : Estimate r s x y U V) (hu : 0 < U) (huv : U ≤ V)
    (hl : log V ≤ log U + 4 * log 2) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + log 2 / 6 + (log U - log V) / 36 := by
  have hv := hu.trans_le huv
  have le : Real.sqrt V ≤ 4 * Real.sqrt U := by
    rw [show (4:ℝ)=2^2 by norm_num,← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_pow,log_sqrt hv.le,log_sqrt hu.le]
    norm_num
    linarith
  have le₁ := Real.sqrt_le_sqrt huv
  have le₂ := mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg V)
  have hp : 0 ≤ (Real.sqrt U)^2 + 4*Real.sqrt U*Real.sqrt V - (Real.sqrt V)^2 := by
    linarith [sq_nonneg (Real.sqrt U)]
  have t : (Real.sqrt U + Real.sqrt V)^3 ≤ 2^3 * Real.sqrt U * (Real.sqrt V)^2 := by
    linarith [mul_nonneg (sub_nonneg.mpr le₁) hp]
  have d := log_le_log (by positivity) t
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_sqrt hu.le,log_sqrt hv.le] at d
  push_cast at d
  unfold Estimate at h
  unfold Charge
  linarith only [d,h]

def Window (t : ℕ) (g : ℚ) (z : ℕ) (U V : ℝ) : Prop :=
  (g : ℝ) * log 2 + log U < log V ∧ log U < z * log 2 ∧ t * log 2 < log V

lemma bSmall7 (h : Estimate 0.028146 0.0702 (0.367) (19/110) U V)
    (hu : 0 < U) (huv : U ≤ V) (lo : 85 * log 2 < log V)
    (hi : log V < 198 * log 2) : Window 85 (4) 132 U V := by
  have hv := hu.trans_le huv
  have h0 := h.uniform hu huv
  unfold Charge at h0
  refine ⟨?_,?_,by simpa using lo⟩
  · norm_num
    by_contra! he
    have near := h.near hu huv (by linarith only [he])
    unfold Charge at near
    linarith only [he,lo,near,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · norm_num
    by_contra! he
    have hfar := h.far hu hv 6 (by norm_num; linarith only [he,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [Charge] at hfar
    linarith only [hi,hfar,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma cSmall7 (h : Estimate 0.0702 0.028146 (0.367) (19/110) U V)
    (hu : 0 < U) (huv : U ≤ V) (lo : 85 * log 2 < log V)
    (hi : log V < 198 * log 2) : Window 85 (1/8) 172 U V := by
  have hv := hu.trans_le huv
  have h0 := h.uniform hu huv
  unfold Charge at h0
  refine ⟨?_,?_,by simpa using lo⟩
  · norm_num
    linarith only [lo,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · norm_num
    by_contra! he
    have hfar := h.far hu hv 6 (by norm_num; linarith only [he,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [Charge] at hfar
    linarith only [hi,hfar,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma bSmall11 (h : Estimate 0.028146 0.0743 (17/50) (19/110) U V)
    (hu : 0 < U) (huv : U ≤ V) (lo : 90 * log 2 < log V)
    (hi : log V < 198 * log 2) : Window 90 (22) 102 U V := by
  have hv := hu.trans_le huv
  have h0 := h.uniform hu huv
  unfold Charge at h0
  have h1 := h.far hu hv 8 (by norm_num; linarith only [lo,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h1
  refine ⟨?_,?_,by simpa using lo⟩
  · norm_num
    linarith only [lo,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · norm_num
    linarith only [hi,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma cSmall11 (h : Estimate 0.0743 0.028146 (17/50) (19/110) U V)
    (hu : 0 < U) (huv : U ≤ V) (lo : 90 * log 2 < log V)
    (hi : log V < 198 * log 2) : Window 90 (8) 162 U V := by
  have hv := hu.trans_le huv
  have h0 := h.uniform hu huv
  unfold Charge at h0
  have h1 := h.far hu hv 3 (by norm_num; linarith only [lo,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h1
  refine ⟨?_,?_,by simpa using lo⟩
  · norm_num
    linarith only [lo,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · norm_num
    linarith only [hi,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma bSmall13 (h : Estimate 0.028146 0.07479 (59/220) (19/110) U V)
    (hu : 0 < U) (huv : U ≤ V) (lo : 90 * log 2 < log V)
    (hi : log V < 198 * log 2) : Window 90 (27) 96 U V := by
  have hv := hu.trans_le huv
  have h0 := h.uniform hu huv
  unfold Charge at h0
  have h1 := h.far hu hv 10 (by norm_num; linarith only [lo,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h1
  refine ⟨?_,?_,by simpa using lo⟩
  · norm_num
    linarith only [lo,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · norm_num
    linarith only [hi,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma cSmall13 (h : Estimate 0.07479 0.028146 (59/220) (19/110) U V)
    (hu : 0 < U) (huv : U ≤ V) (lo : 90 * log 2 < log V)
    (hi : log V < 198 * log 2) : Window 90 (10) 160 U V := by
  have hv := hu.trans_le huv
  have h0 := h.uniform hu huv
  unfold Charge at h0
  have h1 := h.far hu hv 3 (by norm_num; linarith only [lo,h0,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h1
  have h2 := h.far hu hv 4 (by norm_num; linarith only [lo,h1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h2
  refine ⟨?_,?_,by simpa using lo⟩
  · norm_num
    linarith only [lo,h2,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · norm_num
    linarith only [hi,h2,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

#print axioms bSmall7
#print axioms cSmall13

end GaussDSharp

