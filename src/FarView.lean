/-
SPDX-License-Identifier: Apache-2.0
A real estimate evaluated at any logarithmic gap between the two powered norms.
-/
import FarQuartic

noncomputable section

namespace GaussQuarticCross
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

structure XView (t A U V : ℝ) : Prop where
  ha : 0 < A
  hu : 0 < U
  hv : 0 < V
  tri : |Real.sqrt U - Real.sqrt V| ≤ Real.sqrt A
  log_bound :
    rA * log A - t * log 2 - 9 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U)) / 6 +
        log 3 / 4 - 0.3028927

variable {t A U V : ℝ}

lemma XView.flip (h : XView t A U V) : XView t A V U := by
  refine ⟨h.ha,h.hv,h.hu,?_,?_⟩
  · rw [abs_sub_comm];exact h.tri
  · rw [add_comm (Real.sqrt (Real.sqrt U))]
    exact h.log_bound

lemma observed (a b c : GaussianInt) (n : ℕ) (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 4 = c ^ n) :
    XView (if 2 ∣ gN c then 0.257 else 0.3212) (gN a^3 : ℕ) (gN b^4 : ℕ) (gN c^n : ℕ) := by
  have ha0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  rw [← gN_pow,← gN_pow,← gN_pow]
  refine ⟨by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 3 ha0),
    by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 4 hb0),
    by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0),?_,?_⟩
  · have t := abs_norm_sub_norm_le (embG Complex.I Complex.I_sq (b ^ 4))
      (embG Complex.I Complex.I_sq (c ^ n))
    rw [← map_sub, show b^4-c^n=-(a^3) by linear_combination heqn,map_neg,norm_neg,
      embG_complex_norm,embG_complex_norm,embG_complex_norm] at t
    exact t
  · have hX := ineq_X hn ha0 hb0 hc0 hab hac hbc heqn
    have hl : xTwoDef a b ≤ (if 2 ∣ gN c then 0.257 else 0.3212) := by
      by_cases hc2 : 2 ∣ gN c
      · have ha2 := not_two_dvd_both hac.symm hc2
        simp [xTwoDef,hc2,Nat.factorization_eq_zero_of_not_dvd ha2]
      rw [if_neg hc2]
      unfold xTwoDef
      split_ifs <;> norm_num
    have h₂ := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    linarith only [h₂,hX]

lemma XView.gap (h : XView t A U V) (k : ℝ) (hk : 1 < k)
    (hd : log V + 4 * log k ≤ log U) :
    rA * (log U - 2/(k^2-1)) - t*log 2 - 9/110*log 3 ≤
      log 2/2 + (1/k + log U/4)/6 + log 3/4 - 0.3028927 := by
  have hu := h.hu
  have hv := h.hv
  have hp : 0 < k := by linarith
  have hq : 0 < k^2 - 1 := by nlinarith
  have hs : k * Real.sqrt (Real.sqrt V) ≤ Real.sqrt (Real.sqrt U) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul hp.ne' (by positivity),
        log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity)]
    linarith only [hd]
  have hs2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hs2
  have ratio : (1-1/k^2) * Real.sqrt U ≤ Real.sqrt A := by
    have htri := (le_abs_self _).trans h.tri
    have he : Real.sqrt V ≤ Real.sqrt U / k^2 :=
      (le_div_iff₀' (by positivity)).mpr hs2
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [he,htri]
  have pos : 0 < (1-1/k^2) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  have log_ratio := log_le_log (by positivity) ratio
  rw [log_mul pos.ne' (by positivity),log_sqrt hu.le,log_sqrt h.ha.le] at log_ratio
  have lx := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv,show (1-1/k^2)⁻¹-1=1/(k^2-1) by field_simp;ring] at lx
  have sy : Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U) ≤
      (1+1/k) * Real.sqrt (Real.sqrt U) := by
    have he := (le_div_iff₀' hp).mpr hs
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [he]
  have ls := log_le_log (by positivity) sy
  rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_sqrt hu.le] at ls
  have ly := Real.log_le_sub_one_of_pos (show 0 < 1+1/k by positivity)
  have hx := h.log_bound
  unfold rA at hx ⊢
  rw [show (2:ℝ)/(k^2-1)=2*(1/(k^2-1)) by ring]
  linarith only [log_ratio,lx,ls,ly,hx]

#print axioms observed
#print axioms XView.gap
end GaussQuarticCross
