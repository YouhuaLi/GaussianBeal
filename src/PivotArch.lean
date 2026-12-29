/-
SPDX-License-Identifier: Apache-2.0
Archimedean estimate for two square roots with close squares.
The product of the two factors is retained in the cubic identity.
-/
import SharpMeasure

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

lemma cube_control {U V M : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hm : 0 < M)
    (h1 : U^3 + V^3 ≤ 4.002 * M) (h2 : 10^6 * U^3 * V^3 ≤ M^2) :
    (U+V)^3 ≤ 4.1 * M := by
  by_contra! h
  have h3 : 4 * M ≤ (U+V)^3 := by linarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have he : 3 * U * V ≤ (U+V)^2 / 80 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    linarith only [h2,h4,sq_nonneg M]
  have hz := mul_le_mul_of_nonneg_right he (add_nonneg hu hv)
  linarith only [hz,h1,h,hm]

lemma rpow_cube {x : ℝ} (h : 0 ≤ x) : (x^((2:ℝ)/3))^3 = x^2 := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

lemma close_arch (x y : ℂ) (C : ℝ) (hc : 0 < C)
    (hy : ‖y‖^2 = Real.sqrt C)
    (h : 10^6 * ‖x^2-y^2‖^2 ≤ C) :
    termInfinity (x+y) (x-y) ≤ log 2 / 3 + log C / 12 + 1/240 := by
  have hm := Real.sqrt_pos.mpr hc
  have hs := Real.sq_sqrt hc.le
  have hsm : 1000 * ‖x^2-y^2‖ ≤ Real.sqrt C := by
    apply le_of_sq_le_sq _ hm.le
    linarith only [hs,h]
  have hx : ‖x‖^2 ≤ 1.001 * Real.sqrt C := by
    have hh := norm_sub_norm_le (x^2) (y^2)
    rw [norm_pow,norm_pow,hy] at hh
    linarith only [hh,hsm]
  let U := ‖x+y‖ ^ ((2:ℝ)/3)
  let V := ‖x-y‖ ^ ((2:ℝ)/3)
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hu3 : U^3 = ‖x+y‖^2 := rpow_cube (norm_nonneg _)
  have hv3 : V^3 = ‖x-y‖^2 := rpow_cube (norm_nonneg _)
  have ht := parallelogram_law_with_norm ℂ x y
  have hab : U^3 + V^3 ≤ 4.002 * Real.sqrt C := by
    linarith only [hu3,hv3,ht,hx,hy]
  have hmul : 10^6 * U^3 * V^3 ≤ (Real.sqrt C)^2 := by
    rw [hu3,hv3,mul_assoc,← mul_pow,← norm_mul,← sq_sub_sq,hs]
    exact h
  have hpos : 0 < U+V := by
    by_contra! hn
    have a : U = 0 := by linarith
    have b : V = 0 := by linarith
    rw [a,zero_pow (by decide)] at hu3
    rw [b,zero_pow (by decide)] at hv3
    linarith only [hu3,hv3,ht,hy,hm,sq_nonneg ‖x‖]
  have e := log_le_log (pow_pos hpos 3) (cube_control hu hv hm hab hmul)
  rw [log_pow,show (4.1:ℝ)=2^2*(1+1/40) by norm_num,
    log_mul (by positivity) hm.ne',log_mul (by positivity) (by positivity),
    log_pow,log_sqrt hc.le] at e
  push_cast at e
  change log (U+V)/2 ≤ _
  linarith only [e,Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/40 by norm_num)]

#print axioms close_arch

end GaussPivot

