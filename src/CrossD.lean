/-
SPDX-License-Identifier: Apache-2.0
Combining the new X and D inequalities with no computational hypotheses.
-/
import CrossCut
import PivotRows

noncomputable section

namespace GaussCross
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open GaussDSharp (Estimate Charge)

variable {A B C : ℝ}

lemma log_ordered {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y :=
  log_le_log hx hxy

lemma left11 (hx : XView A B C) (h : Estimate 0.028146 0.0743 (17/50) (19/110) B C)
    (le : C ≤ B) : log B < 135 * log 2 ∧ log C < 115 * log 2 := by
  have h0 := h.swap.uniform hx.hv le
  unfold Charge at h0
  have b : log B < 135 * log 2 := by
    by_contra! he
    apply he.not_gt
    apply hx.cap135
    linarith only [h0,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  refine ⟨b,?_⟩
  by_contra! hnc
  have h1 := h.swap.far hx.hv hx.hu 6
    (by norm_num;linarith only [h0,hnc,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h1
  linarith only [b,h1,hnc,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma left13 (hx : XView A B C) (h : Estimate 0.028146 0.07479 (59/220) (19/110) B C)
    (le : C ≤ B) : log B < 135 * log 2 ∧ log C < 114 * log 2 := by
  have h0 := h.swap.uniform hx.hv le
  unfold Charge at h0
  have b : log B < 135 * log 2 := by
    by_contra! he
    apply he.not_gt
    apply hx.cap135
    linarith only [h0,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  refine ⟨b,?_⟩
  by_contra! hnc
  have h1 := h.swap.far hx.hv hx.hu 6
    (by norm_num;linarith only [h0,hnc,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at h1
  linarith only [b,h1,hnc,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma dirs7 (hx : XView A B C) (h : Estimate 0.028146 0.0702 (0.367) (19/110) B C) :
    (log B < 104 * log 2 ∧ log C < 133 * log 2) ∨
      (C < B ∧ log B < 137 * log 2 ∧ log C < 124 * log 2) := by
  rcases le_or_gt B C with le|ge
  · left
    have h0 := h.uniform hx.hu le
    unfold Charge at h0
    have c : log C < 133 * log 2 := by
      by_contra! he
      have hgap : log B + 24 * log 2 ≤ log C := by
        linarith only [h0,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
      have e := hx.flip.gap (2^6) (by norm_num) (by rw [log_pow];push_cast;linarith)
      norm_num [rA] at e
      linarith only [e,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
    refine ⟨?_,c⟩
    by_contra! hnb
    have h1 := h.far hx.hu hx.hv 5
      (by norm_num;linarith only [h0,hnb,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [Charge] at h1
    linarith only [c,h1,hnb,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · right
    refine ⟨ge,?_⟩
    have le := ge.le
    have h0 := h.swap.uniform hx.hv le
    unfold Charge at h0
    have b : log B < 137 * log 2 := by
      by_contra! he
      have h1 := h.swap.far hx.hv hx.hu 5
        (by norm_num;linarith only [h0,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
      norm_num [Charge] at h1
      apply he.not_gt
      apply hx.cap137
      linarith only [h1,he,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
    refine ⟨b,?_⟩
    by_contra! hnc
    have h1 := h.swap.far hx.hv hx.hu 4
      (by norm_num;linarith only [h0,hnc,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [Charge] at h1
    linarith only [b,h1,hnc,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

end GaussCross

