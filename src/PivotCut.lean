/-
SPDX-License-Identifier: Apache-2.0
Bounds on both powered norms when c dominates b.
-/
import PivotD

noncomputable section

namespace GaussPivot
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open GaussPNSeven (normalize)
open GaussDSharp (Free free_left measured Charge root_upper)

lemma gap_log {A B C : GaussianInt} (e : A+B=C) (hc : 0 < gN C)
    (h : 10^6 * gN B ≤ gN C) :
    log (gN C : ℝ) - 0.003 ≤ log (gN A : ℝ) := by
  have cpos : (0:ℝ) < gN C := by exact_mod_cast hc
  have e1 := norm_sub_norm_le (embG Complex.I Complex.I_sq C) (embG Complex.I Complex.I_sq B)
  rw [← map_sub,show C-B=A by linear_combination -e,
    embG_complex_norm,embG_complex_norm,embG_complex_norm] at e1
  have s : 1000 * Real.sqrt (gN B : ℝ) ≤ Real.sqrt (gN C : ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have hv : (10:ℝ)^6 * gN B ≤ gN C := by exact_mod_cast h
    linarith
  have t : (0.999:ℝ) * Real.sqrt (gN C : ℝ) ≤ Real.sqrt (gN A : ℝ) := by linarith
  have tt := log_le_log (by positivity) t
  rw [log_mul (by norm_num) (by positivity),log_sqrt (by positivity),log_sqrt (by positivity)] at tt
  have l := log_le_sub_one_of_pos (show (0:ℝ)<(0.999:ℝ)⁻¹ by norm_num)
  rw [log_inv] at l
  linarith only [tt,l]

def RightLarge (n C : ℕ) : Prop :=
  rC n * log C + rB * (log C - 0.003) -
      d2 n * log 2 - (19 / 110) * log 3 ≤
      log 2 / 3 + log C / 12 + 1/240 + log 3 / 4 - 0.3028927

theorem right_large (a b c : GaussianInt) (n : ℕ) (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) (hf : Free 5 n)
    (hclose : 10^6 * gN b^5 ≤ gN c^n) : RightLarge n (gN c^n) := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    normalize heqn
  rw [← hbN, ← hcN] at hclose
  rw [← hcN]
  have hab'' := hab' hab
  have hac'' := hac' hac
  have hbc'' := hbc' hbc
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have ha0 : a' ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b' ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c' ≠ 0 := gN_pos_iff.mp (by omega)
  have hline := hf a' b' c' ha' hb' hc' hab'' hac'' hbc'' heqn'
  have hc'0 := gN_pos_iff.mpr (pow_ne_zero n hc0)
  have hc'1 : 10^6 * gN (b'^5) ≤ gN (c'^n) := by rwa [gN_pow,gN_pow]
  have e := gap_log heqn' hc'0 hc'1
  have h := ineq_D hn hb0 ha0 hc0 hab''.symm hbc'' hac'' hreg
    (by rw [add_comm];exact heqn') hc'1 (free_left heqn' hline)
  unfold RightLarge
  rw [← gN_pow]
  unfold rB at *
  linarith only [e,h]

lemma right_large_11 {C : ℕ} (h : RightLarge 11 C) : log C < 113 * log 2 := by
  norm_num [RightLarge,rC,rB,d2] at h
  linarith only [h,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma right_large_13 {C : ℕ} (h : RightLarge 13 C) : log C < 103 * log 2 := by
  norm_num [RightLarge,rC,rB,d2] at h
  linarith only [h,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma undo_log {B k : ℕ} (hb : 0 < B) (h : log B < k*log 2) : B < 2^k := by
  have p : (0:ℝ)<B := by exact_mod_cast hb
  rw [← log_pow,log_lt_log_iff p (by positivity)] at h
  exact_mod_cast h

lemma surplus {B C : ℕ} {r s x y : ℝ} (hb : 0 < B) (hc : 0 < C)
    (he : GaussDSharp.Estimate r s x y B C) (g : 2^20 * B < C) :
    r * log B + (s - 1/12) * log C ≤ Charge x y + (1 / 2^10) / 6 := by
  have p : (0:ℝ)<B := by exact_mod_cast hb
  have q : (0:ℝ)<C := by exact_mod_cast hc
  apply he.far p q 10
  have h : (2:ℝ)^20 * B < C := by exact_mod_cast g
  have a := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow] at a
  push_cast at *
  linarith

#print axioms right_large
end GaussPivot

