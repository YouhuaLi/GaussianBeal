/-
SPDX-License-Identifier: Apache-2.0
Quartic specialization of the local and global arguments in
CGandGameEngineLearner/goldbach-proofs, Conjectures.GaussianBeal.SeventeenThreeHigh.
The upstream Core is imported unchanged in the Lean 4.36 build.
This specialization treats a^3+b^4=c^n without rotating b. It uses the
even exponent of b^2 at two and a separate optimization for n ≥ 7.
-/
import Conjectures.GaussianBeal.SeventeenThreeHigh.Core
import QSevenD

noncomputable section

namespace GaussPNQSeven
open SeventeenThreeHighMaster
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

private lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

private lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at h
  have hinv : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

theorem master_bound (a b c : GaussianInt) (n : ℕ) (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 4 = c ^ n) :
    max (gN b ^ 4) (gN c ^ n) < 2 ^ 202 ∧ gN c ^ n < 2 ^ 194 := by
  have ha0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  have hX := ineq_X hn ha0 hb0 hc0 hab hac hbc heqn
  let M : ℕ := max (gN (b ^ 4)) (gN (c ^ n))
  let m : ℕ := min (gN (b ^ 4)) (gN (c ^ n))
  have hM_eq : M = max (gN b ^ 4) (gN c ^ n) := by simp [M, gN_pow]
  rw [← hM_eq]
  have hNa_pos : (0 : ℝ) < gN (a ^ 3) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 3 ha0)
  have hNb_pos : (0 : ℝ) < gN (b ^ 4) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 4 hb0)
  have hNc_pos : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le hNb_pos (by exact_mod_cast le_max_left _ _)
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_min (gN_pos_iff.mpr (pow_ne_zero 4 hb0)) (gN_pos_iff.mpr (pow_ne_zero n hc0))
    exact_mod_cast this
  have hsqrt4_eq (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul hx]; norm_num
  have hfinish_of_log : ∀ z k : ℕ, 0 < (z : ℝ) → log (z : ℝ) < (k : ℝ) * log 2 → z < 2 ^ k := by
    intro z k hz hlog
    have hlt : (z : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1 : log (z : ℝ) < log ((2 : ℝ) ^ k) := by rw [log_pow]; exact hlog
      exact (log_lt_log_iff hz (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mp h1
    exact_mod_cast hlt
  suffices both : log (M : ℝ) < 202 * log 2 ∧ log (gN (c^n) : ℝ) < 194 * log 2 by
    refine ⟨hfinish_of_log M 202 hM_pos (by simpa using both.1), ?_⟩
    rw [← gN_pow]
    exact hfinish_of_log _ 194 hNc_pos (by simpa using both.2)
  have small : log (M : ℝ) < 194 * log 2 →
      log (M : ℝ) < 202 * log 2 ∧ log (gN (c^n) : ℝ) < 194 * log 2 := by
    intro h
    have le : (gN (c^n) : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
    exact ⟨by linarith only [h,log_two_gt_d9], (log_le_log hNc_pos le).trans_lt h⟩
  -- Case 0: Negative rational ratio b ^ 4 / c^n = r < 0
  by_cases hneg : ∃ (i : Qbar) (hi : i ^ 2 = -1) (r : ℚ),
      r < 0 ∧ embG i hi (b ^ 4) = (r : Qbar) * embG i hi (c ^ n)
  · obtain ⟨i0, hi0, r, hr_neg, hrat⟩ := hneg
    have hNb_eq : (gN (b ^ 4) : ℚ) = r ^ 2 * (gN (c ^ n) : ℚ) := by
      let σ : Qbar →+* ℂ := Classical.ofNonempty
      have hσi : (σ i0) ^ 2 = -1 := by rw [← map_pow, hi0, map_neg, map_one]
      have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hrat
      rw [map_mul, map_ratCast, norm_mul, mul_pow, embG_map, embG_map,
          embG_complex_norm_sq, embG_complex_norm_sq] at hσ
      have hnr : ‖((r : ℚ) : ℂ)‖ ^ 2 = ((r ^ 2 : ℚ) : ℝ) := by
        rw [Complex.norm_ratCast, sq_abs]; push_cast; rfl
      rw [hnr] at hσ
      exact Rat.cast_injective (α := ℝ) (by push_cast at hσ ⊢; exact hσ)
    have hNa_eq : (gN (a ^ 3) : ℚ) = (1 - r) ^ 2 * (gN (c ^ n) : ℚ) := by
      have ha_rat : embG i0 hi0 (a ^ 3) = ((1 - r : ℚ) : Qbar) * embG i0 hi0 (c ^ n) := by
        have hsub : embG i0 hi0 (a ^ 3) = embG i0 hi0 (c ^ n) - embG i0 hi0 (b ^ 4) := by
          rw [← map_sub, show c ^ n - b ^ 4 = a ^ 3 by linear_combination -heqn]
        rw [hsub, hrat]; push_cast; ring
      let σ : Qbar →+* ℂ := Classical.ofNonempty
      have hσi : (σ i0) ^ 2 = -1 := by rw [← map_pow, hi0, map_neg, map_one]
      have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) ha_rat
      rw [map_mul, map_ratCast, norm_mul, mul_pow, embG_map, embG_map,
          embG_complex_norm_sq, embG_complex_norm_sq] at hσ
      have hnr : ‖(((1 - r : ℚ) : ℂ))‖ ^ 2 = (((1 - r) ^ 2 : ℚ) : ℝ) := by
        rw [Complex.norm_ratCast, sq_abs]; push_cast; rfl
      rw [hnr] at hσ
      exact Rat.cast_injective (α := ℝ) (by push_cast at hσ ⊢; exact hσ)
    have hxTwo : xTwoDef a b = 0.561365 := by
      rcases (em (2 ∣ gN c)).symm with hc2' | hc2'
      · have hev_rat (x : ℕ) (q : ℚ) (hx0 : x ≠ 0) (hq0 : q ≠ 0)
            (heq : (x : ℚ) = q ^ 2 * (gN (c ^ n) : ℚ)) : Even (x.factorization 2) := by
          have hnat : q.den ^ 2 * x = q.num.natAbs ^ 2 * gN (c ^ n) := by
            have h1 : (q.den : ℚ) ^ 2 * (x : ℚ) = (q.num : ℚ) ^ 2 * (gN (c ^ n) : ℚ) := by
              calc (q.den : ℚ) ^ 2 * (x : ℚ)
                  = (q * (q.den : ℚ)) ^ 2 * (gN (c ^ n) : ℚ) := by rw [heq]; ring
                _ = (q.num : ℚ) ^ 2 * (gN (c ^ n) : ℚ) := by rw [Rat.mul_den_eq_num]
            have h2 : ((q.den : ℤ) ^ 2) * (x : ℤ) = (q.num ^ 2) * (gN (c ^ n) : ℤ) := by
              exact_mod_cast h1
            have h3 := congrArg Int.natAbs h2
            simpa [Int.natAbs_mul, Int.natAbs_pow] using h3
          have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
          have hfac := congrArg (fun t : ℕ => t.factorization 2) hnat
          rw [Nat.factorization_mul (pow_ne_zero 2 q.den_ne_zero) hx0,
              Nat.factorization_mul (pow_ne_zero 2 hnum0) (gN_pos_iff.mpr (pow_ne_zero n hc0)).ne',
              Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
              Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
              gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hc2', mul_zero, add_zero] at hfac
          exact ⟨q.num.natAbs.factorization 2 - q.den.factorization 2, by omega⟩
        have hev_a : Even ((gN a).factorization 2) := by
          have h3 := hev_rat (gN (a ^ 3)) (1 - r) (gN_pos_iff.mpr (pow_ne_zero 3 ha0)).ne'
            (by linarith) hNa_eq
          rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h3
          obtain ⟨t, ht⟩ := h3
          exact ⟨t - (gN a).factorization 2, by omega⟩
        simp [xTwoDef, hev_a]
      · have ha_nd := not_two_dvd_both hac.symm hc2'
        simp [xTwoDef, Nat.factorization_eq_zero_of_not_dvd ha_nd]
    rw [hxTwo] at hX
    have hNa_sum : Real.sqrt (gN (a ^ 3) : ℝ) =
        Real.sqrt (gN (c ^ n) : ℝ) + Real.sqrt (gN (b ^ 4) : ℝ) := by
      have h1 : (gN (a ^ 3) : ℝ) = (1 - (r : ℝ)) ^ 2 * (gN (c ^ n) : ℝ) := by exact_mod_cast hNa_eq
      have h2 : (gN (b ^ 4) : ℝ) = (r : ℝ) ^ 2 * (gN (c ^ n) : ℝ) := by exact_mod_cast hNb_eq
      have hrR : (r : ℝ) < 0 := by exact_mod_cast hr_neg
      rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by linarith : 0 ≤ 1 - (r : ℝ)),
          Real.sqrt_sq_eq_abs, abs_of_neg hrR]
      ring
    -- In each interval the homogeneous difference has nonnegative
    -- coefficients after a linear substitution at q = (4/5)p.
    have hhom : ∀ p q : ℝ, 0 < p → 0 < q →
        p * (p + q)^7 ≤ (2187/256) * (p^2 + q^2)^4 := by
      intro p q hp hq
      rw [← sub_nonneg]
      rcases le_total (4/5*p) q with hu|hu
      · let t := q - (4/5)*p
        have ht : 0 ≤ t := sub_nonneg.mpr hu
        have he : (2187/256) * (p^2 + q^2)^4 - p*(p+q)^7 =
            57738987/100000000*p^8 +
            1926747/625000*p^7*t^1 +
            106850259/1000000*p^6*t^2 +
            7582329/25000*p^5*t^3 +
            6722109/16000*p^4*t^4 +
            340929/1000*p^3*t^5 +
            279459/1600*p^2*t^6 +
            2147/40*p^1*t^7 +
            2187/256*t^8 := by unfold t; ring
        rw [he]
        positivity
      · let t := p - (5/4)*q
        have ht : 0 ≤ t := by unfold t; linarith
        have he : (2187/256) * (p^2 + q^2)^4 - p*(p+q)^7 =
            57738987/16777216*q^8 +
            5382207/524288*q^7*t^1 +
            67287429/262144*q^6*t^2 +
            23556177/32768*q^5*t^3 +
            30041361/32768*q^4*t^4 +
            1349865/2048*q^3*t^5 +
            288693/1024*q^2*t^6 +
            8759/128*q^1*t^7 +
            1931/256*t^8 := by unfold t; ring
        rw [he]
        positivity
    let sx : ℝ := Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ))
    let sy : ℝ := Real.sqrt (Real.sqrt (gN (b ^ 4) : ℝ))
    have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNc_pos)
    have hsy_pos : 0 < sy := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hNb_pos)
    have hsum_sq : sx ^ 2 + sy ^ 2 = Real.sqrt (gN (a ^ 3) : ℝ) := by
      dsimp [sx, sy]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _), hNa_sum]
    have hpow4 : (sx ^ 2 + sy ^ 2) ^ 4 = (gN (a ^ 3) : ℝ) ^ 2 := by
      rw [hsum_sq, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hNa_pos.le]
    have hmax_bd : max sx sy * (sx + sy) ^ 7 ≤ (2187/256) * (gN (a ^ 3) : ℝ) ^ 2 := by
      rw [← hpow4]
      rcases le_total sx sy with h | h
      · rw [max_eq_right h, add_comm sx sy, add_comm (sx ^ 2) (sy ^ 2)]
        exact hhom sy sx hsy_pos hsx_pos
      · rw [max_eq_left h]
        exact hhom sx sy hsx_pos hsy_pos
    have hmax4 : (max sx sy) ^ 4 = (M : ℝ) := by
      have hsx4 : sx ^ 4 = (gN (c ^ n) : ℝ) := by
        dsimp [sx]; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hNc_pos.le]
      have hsy4 : sy ^ 4 = (gN (b ^ 4) : ℝ) := by
        dsimp [sy]; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hNb_pos.le]
      dsimp [M]; rw [Nat.cast_max]
      rcases le_total (gN (b ^ 4) : ℝ) (gN (c ^ n) : ℝ) with h | h
      · have hle : sy ≤ sx := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
        rw [max_eq_left hle, max_eq_right h, hsx4]
      · have hle : sx ≤ sy := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
        rw [max_eq_right hle, max_eq_left h, hsy4]
    have hlog_arch : log (sx + sy) / 6 ≤
        (7 * log 3 - 8 * log 2) / 42 + log (gN (a ^ 3) : ℝ) / 21 - log (M : ℝ) / 168 := by
      have hmax_pos : 0 < max sx sy := lt_of_lt_of_le hsx_pos (le_max_left _ _)
      have h1 := log_le_log (by positivity) hmax_bd
      rw [log_mul hmax_pos.ne' (pow_pos (by positivity) 7).ne', log_pow,
          log_mul (by norm_num) (pow_pos hNa_pos 2).ne', log_pow,
          show (2187:ℝ)/256 = 3^(7:ℕ)/2^(8:ℕ) by norm_num, log_div (by norm_num) (by norm_num),
          log_pow, log_pow] at h1
      have h2 : log (M : ℝ) = 4 * log (max sx sy) := by
        rw [← hmax4, log_pow]; norm_num
      push_cast at h1; linarith
    have hM_le_Na : (M : ℝ) ≤ (gN (a ^ 3) : ℝ) := by
      have hle_sqrt : Real.sqrt (M : ℝ) ≤ Real.sqrt (gN (a ^ 3) : ℝ) := by
        rw [hNa_sum]
        dsimp [M]
        rw [Nat.cast_max]
        rcases le_total (gN (b ^ 4) : ℝ) (gN (c ^ n) : ℝ) with h | h
        · rw [max_eq_right h]; linarith [Real.sqrt_nonneg (gN (b ^ 4) : ℝ)]
        · rw [max_eq_left h]; linarith [Real.sqrt_nonneg (gN (c ^ n) : ℝ)]
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle_sqrt
      rwa [Real.mul_self_sqrt hM_pos.le, Real.mul_self_sqrt hNa_pos.le] at hsq
    have hlog_M_le : log (M : ℝ) ≤ log (gN (a ^ 3) : ℝ) := log_le_log hM_pos hM_le_Na
    unfold rA at hX
    change 1.16925 / 24 * log (gN (a ^ 3) : ℝ) - 0.561365 * log 2 - 19 / 110 * log 3 ≤
      log 2 / 2 + log (sx + sy) / 6 + log 3 / 4 - 0.3028927 at hX
    apply small
    linarith only [hX, hlog_arch, hlog_M_le, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
  · -- Not negative rational ratio: Case A/C vs Case B at K = 2^19
    by_cases hcase : (2 ^ 19 : ℕ) * m ≤ M
    · -- Case A/C: min <= M / 2^19
      apply small
      have hratio : (m : ℝ) / (M : ℝ) ≤ (2 : ℝ) ^ (-19 : ℝ) := by
        have h1 : ((2 ^ 19 : ℕ) : ℝ) * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcase
        rw [div_le_iff₀ hM_pos, show (-19 : ℝ) = -((19 : ℕ) : ℝ) by norm_num,
            rpow_neg (by norm_num), rpow_natCast]
        have h2 : (2 : ℝ) ^ (19 : ℕ) > 0 := by positivity
        rw [← mul_le_mul_iff_right₀ h2, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
        push_cast at h1; linarith
      have ht_le : ((m : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 / 26.9 := by
        have h1 := rpow_le_rpow (by positivity) hratio (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
        have h2 : (2 : ℝ) ^ (-19 * (1 / 4 : ℝ)) ≤ 1 / 26.9 := by
          have hpow : (26.9 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
          have h3 : (26.9 : ℝ) ≤ (2 : ℝ) ^ ((19 : ℝ) / 4) := by
            have := rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← rpow_natCast (26.9 : ℝ) 4, ← rpow_mul (by norm_num),
                ← rpow_natCast (2 : ℝ) 19, ← rpow_mul (by norm_num)] at this
            norm_num at this ⊢; exact this
          rw [show (-19 : ℝ) * (1 / 4) = -((19 : ℝ) / 4) by ring, rpow_neg (by norm_num),
              one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          exact h3
        exact h1.trans h2
      have ht2_le : Real.sqrt ((m : ℝ) / (M : ℝ)) ≤ 1 / 724 := by
        have h1 : ((m : ℝ) / (M : ℝ)) ≤ 1 / 724 ^ 2 := by
          have h2 : (724 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
          have h3 : (2 : ℝ) ^ (-19 : ℝ) ≤ 1 / 724 ^ 2 := by
            rw [show (-19 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num),
                rpow_natCast, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            exact h2
          exact hratio.trans h3
        have h1s : Real.sqrt (1 / (724 : ℝ) ^ 2) = 1 / 724 := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by norm_num)]
        exact (Real.sqrt_le_sqrt h1).trans_eq h1s
      have hNa_lb : (1 - 1 / 724 : ℝ) ^ 2 * (M : ℝ) ≤ (gN (a ^ 3) : ℝ) := by
        have htri : Real.sqrt (M : ℝ) - Real.sqrt (m : ℝ) ≤ Real.sqrt (gN (a ^ 3) : ℝ) := by
          have hc_emb := embG_complex_norm Complex.I Complex.I_sq (c ^ n)
          have hb_emb := embG_complex_norm Complex.I Complex.I_sq (b ^ 4)
          have ha_emb := embG_complex_norm Complex.I Complex.I_sq (a ^ 3)
          have hsub_eq : embG Complex.I Complex.I_sq (a ^ 3) =
              embG Complex.I Complex.I_sq (c ^ n) - embG Complex.I Complex.I_sq (b ^ 4) := by
            rw [← map_sub, show c ^ n - b ^ 4 = a ^ 3 by linear_combination -heqn]
          have h1 := norm_sub_norm_le (embG Complex.I Complex.I_sq (c ^ n)) (embG Complex.I Complex.I_sq (b ^ 4))
          have h2 := norm_sub_norm_le (embG Complex.I Complex.I_sq (b ^ 4)) (embG Complex.I Complex.I_sq (c ^ n))
          rw [norm_sub_rev] at h2
          rw [← hsub_eq, ha_emb, hb_emb, hc_emb] at h1 h2
          dsimp [M, m]; rw [Nat.cast_max, Nat.cast_min]
          rcases le_total (gN (b ^ 4) : ℝ) (gN (c ^ n) : ℝ) with h | h
          · rw [max_eq_right h, min_eq_left h]; exact h1
          · rw [max_eq_left h, min_eq_right h]; exact h2
        have hfactor : (1 - 1 / 724 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) - Real.sqrt (m : ℝ) := by
          have hm_le : Real.sqrt (m : ℝ) ≤ (1 / 724 : ℝ) * Real.sqrt (M : ℝ) := by
            rw [← div_le_iff₀ (Real.sqrt_pos.mpr hM_pos), ← Real.sqrt_div hm_pos.le]
            exact ht2_le
          linarith
        have hcomb : (1 - 1 / 724 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (gN (a ^ 3) : ℝ) :=
          hfactor.trans htri
        have hsq := mul_self_le_mul_self (by positivity) hcomb
        calc (1 - 1 / 724 : ℝ) ^ 2 * (M : ℝ)
            = ((1 - 1 / 724 : ℝ) * Real.sqrt (M : ℝ)) * ((1 - 1 / 724 : ℝ) * Real.sqrt (M : ℝ)) := by
              rw [mul_mul_mul_comm, Real.mul_self_sqrt hM_pos.le, sq]
          _ ≤ Real.sqrt (gN (a ^ 3) : ℝ) * Real.sqrt (gN (a ^ 3) : ℝ) := hsq
          _ = (gN (a ^ 3) : ℝ) := Real.mul_self_sqrt hNa_pos.le
      have hlog_Na : log (M : ℝ) - 1 / 181 ≤ log (gN (a ^ 3) : ℝ) := by
        have h1 := log_le_log (by positivity) hNa_lb
        rw [log_mul (by positivity) hM_pos.ne', log_pow] at h1
        have h2 := log_one_sub_ge (x := 1 / 724) (by norm_num) (by norm_num)
        push_cast at h1; linarith
      have harch_sum : Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) + Real.sqrt (Real.sqrt (gN (b ^ 4) : ℝ)) ≤
          (1 + 1 / 26.9 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hsqrt4_eq _ hNc_pos.le, hsqrt4_eq _ hNb_pos.le]
        have hpair_eq : (gN (c ^ n) : ℝ) ^ ((1 : ℝ) / 4) + (gN (b ^ 4) : ℝ) ^ ((1 : ℝ) / 4) =
            (M : ℝ) ^ ((1 : ℝ) / 4) + (m : ℝ) ^ ((1 : ℝ) / 4) := by
          dsimp [M, m]; rw [Nat.cast_max, Nat.cast_min]
          rcases le_total (gN (b ^ 4) : ℝ) (gN (c ^ n) : ℝ) with h | h
          · rw [max_eq_right h, min_eq_left h]
          · rw [max_eq_left h, min_eq_right h, add_comm]
        rw [hpair_eq]
        have hm_le : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 26.9 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← div_le_iff₀ (rpow_pos_of_pos hM_pos _), ← div_rpow hm_pos.le hM_pos.le]
          exact ht_le
        linarith
      have hlog_arch : log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
          Real.sqrt (Real.sqrt (gN (b ^ 4) : ℝ))) ≤ 1 / 26.9 + log (M : ℝ) / 4 := by
        have h1 := log_le_log (by positivity) harch_sum
        rw [log_mul (by positivity) (rpow_pos_of_pos hM_pos _).ne', log_rpow hM_pos] at h1
        have h2 := log_one_add_le (x := 1 / 26.9) (by norm_num)
        linarith
      have hxTwo_le : xTwoDef a b ≤ 0.62571 := by unfold xTwoDef; split_ifs <;> norm_num
      have hxTwo_log : xTwoDef a b * log 2 ≤ 0.62571 * log 2 :=
        mul_le_mul_of_nonneg_right hxTwo_le (by linarith [log_two_gt_d9])
      unfold rA at hX
      linarith only [hX, hlog_Na, hlog_arch, hxTwo_log, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
    · -- For B dominating C a gap of 10 bits is already useful for C itself.
      by_cases bigB : (2 ^ 10 : ℕ) * gN (c ^ n) ≤ gN (b ^ 4)
      · have hcase2 : (2^10:ℕ) * m ≤ M := by
          exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (bigB.trans (le_max_left _ _))
        have upper : log (M : ℝ) < 202 * log 2 := by
          have hratio : (m : ℝ) / (M : ℝ) ≤ (2 : ℝ) ^ (-10 : ℝ) := by
            have h1 : ((2 ^ 10 : ℕ) : ℝ) * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcase2
            rw [div_le_iff₀ hM_pos, show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
                rpow_neg (by norm_num), rpow_natCast]
            have h2 : (2 : ℝ) ^ (10 : ℕ) > 0 := by positivity
            rw [← mul_le_mul_iff_right₀ h2, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
            push_cast at h1; linarith
          have ht_le : ((m : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 / 5.6 := by
            have h1 := rpow_le_rpow (by positivity) hratio (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
            have h2 : (2 : ℝ) ^ (-10 * (1 / 4 : ℝ)) ≤ 1 / 5.6 := by
              have hpow : (5.6 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
              have h3 : (5.6 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 4) := by
                have := rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
                rw [← rpow_natCast (5.6 : ℝ) 4, ← rpow_mul (by norm_num),
                    ← rpow_natCast (2 : ℝ) 10, ← rpow_mul (by norm_num)] at this
                norm_num at this ⊢; exact this
              rw [show (-10 : ℝ) * (1 / 4) = -((10 : ℝ) / 4) by ring, rpow_neg (by norm_num),
                  one_div, inv_le_inv₀ (by positivity) (by norm_num)]
              exact h3
            exact h1.trans h2
          have ht2_le : Real.sqrt ((m : ℝ) / (M : ℝ)) ≤ 1 / 32 := by
            have h1 : ((m : ℝ) / (M : ℝ)) ≤ 1 / 32 ^ 2 := by
              have h2 : (32 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
              have h3 : (2 : ℝ) ^ (-10 : ℝ) ≤ 1 / 32 ^ 2 := by
                rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num),
                    rpow_natCast, one_div, inv_le_inv₀ (by positivity) (by positivity)]
                exact h2
              exact hratio.trans h3
            have h1s : Real.sqrt (1 / (32 : ℝ) ^ 2) = 1 / 32 := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by norm_num)]
            exact (Real.sqrt_le_sqrt h1).trans_eq h1s
          have hNa_lb : (1 - 1 / 32 : ℝ) ^ 2 * (M : ℝ) ≤ (gN (a ^ 3) : ℝ) := by
            have htri : Real.sqrt (M : ℝ) - Real.sqrt (m : ℝ) ≤ Real.sqrt (gN (a ^ 3) : ℝ) := by
              have hc_emb := embG_complex_norm Complex.I Complex.I_sq (c ^ n)
              have hb_emb := embG_complex_norm Complex.I Complex.I_sq (b ^ 4)
              have ha_emb := embG_complex_norm Complex.I Complex.I_sq (a ^ 3)
              have hsub_eq : embG Complex.I Complex.I_sq (a ^ 3) =
                  embG Complex.I Complex.I_sq (c ^ n) - embG Complex.I Complex.I_sq (b ^ 4) := by
                rw [← map_sub, show c ^ n - b ^ 4 = a ^ 3 by linear_combination -heqn]
              have h1 := norm_sub_norm_le (embG Complex.I Complex.I_sq (c ^ n)) (embG Complex.I Complex.I_sq (b ^ 4))
              have h2 := norm_sub_norm_le (embG Complex.I Complex.I_sq (b ^ 4)) (embG Complex.I Complex.I_sq (c ^ n))
              rw [norm_sub_rev] at h2
              rw [← hsub_eq, ha_emb, hb_emb, hc_emb] at h1 h2
              dsimp [M, m]; rw [Nat.cast_max, Nat.cast_min]
              rcases le_total (gN (b ^ 4) : ℝ) (gN (c ^ n) : ℝ) with h | h
              · rw [max_eq_right h, min_eq_left h]; exact h1
              · rw [max_eq_left h, min_eq_right h]; exact h2
            have hfactor : (1 - 1 / 32 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) - Real.sqrt (m : ℝ) := by
              have hm_le : Real.sqrt (m : ℝ) ≤ (1 / 32 : ℝ) * Real.sqrt (M : ℝ) := by
                rw [← div_le_iff₀ (Real.sqrt_pos.mpr hM_pos), ← Real.sqrt_div hm_pos.le]
                exact ht2_le
              linarith
            have hcomb : (1 - 1 / 32 : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (gN (a ^ 3) : ℝ) :=
              hfactor.trans htri
            have hsq := mul_self_le_mul_self (by positivity) hcomb
            calc (1 - 1 / 32 : ℝ) ^ 2 * (M : ℝ)
                = ((1 - 1 / 32 : ℝ) * Real.sqrt (M : ℝ)) * ((1 - 1 / 32 : ℝ) * Real.sqrt (M : ℝ)) := by
                  rw [mul_mul_mul_comm, Real.mul_self_sqrt hM_pos.le, sq]
              _ ≤ Real.sqrt (gN (a ^ 3) : ℝ) * Real.sqrt (gN (a ^ 3) : ℝ) := hsq
              _ = (gN (a ^ 3) : ℝ) := Real.mul_self_sqrt hNa_pos.le
          have hlog_Na : log (M : ℝ) - 1 / 8 ≤ log (gN (a ^ 3) : ℝ) := by
            have h1 := log_le_log (by positivity) hNa_lb
            rw [log_mul (by positivity) hM_pos.ne', log_pow] at h1
            have h2 := log_one_sub_ge (x := 1 / 32) (by norm_num) (by norm_num)
            push_cast at h1; linarith
          have harch_sum : Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) + Real.sqrt (Real.sqrt (gN (b ^ 4) : ℝ)) ≤
              (1 + 1 / 5.6 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [hsqrt4_eq _ hNc_pos.le, hsqrt4_eq _ hNb_pos.le]
            have hpair_eq : (gN (c ^ n) : ℝ) ^ ((1 : ℝ) / 4) + (gN (b ^ 4) : ℝ) ^ ((1 : ℝ) / 4) =
                (M : ℝ) ^ ((1 : ℝ) / 4) + (m : ℝ) ^ ((1 : ℝ) / 4) := by
              dsimp [M, m]; rw [Nat.cast_max, Nat.cast_min]
              rcases le_total (gN (b ^ 4) : ℝ) (gN (c ^ n) : ℝ) with h | h
              · rw [max_eq_right h, min_eq_left h]
              · rw [max_eq_left h, min_eq_right h, add_comm]
            rw [hpair_eq]
            have hm_le : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 5.6 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← div_le_iff₀ (rpow_pos_of_pos hM_pos _), ← div_rpow hm_pos.le hM_pos.le]
              exact ht_le
            linarith
          have hlog_arch : log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
              Real.sqrt (Real.sqrt (gN (b ^ 4) : ℝ))) ≤ 1 / 5.6 + log (M : ℝ) / 4 := by
            have h1 := log_le_log (by positivity) harch_sum
            rw [log_mul (by positivity) (rpow_pos_of_pos hM_pos _).ne', log_rpow hM_pos] at h1
            have h2 := log_one_add_le (x := 1 / 5.6) (by norm_num)
            linarith
          have hxTwo_le : xTwoDef a b ≤ 0.62571 := by unfold xTwoDef; split_ifs <;> norm_num
          have hxTwo_log : xTwoDef a b * log 2 ≤ 0.62571 * log 2 :=
            mul_le_mul_of_nonneg_right hxTwo_le (by linarith [log_two_gt_d9])
          unfold rA at hX
          linarith only [hX, hlog_Na, hlog_arch, hxTwo_log, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
        have le : ((2:ℝ)^10) * (gN (c^n) : ℝ) ≤ (M:ℝ) := by
          exact_mod_cast (bigB.trans (le_max_left _ _))
        have lc := log_le_log (by positivity) le
        rw [log_mul (by positivity) hNc_pos.ne',log_pow] at lc
        push_cast at lc
        exact ⟨upper, by linarith only [lc,upper,log_two_gt_d9]⟩
      have hD := ineq_D hn ha0 hb0 hc0 hab hac hbc heqn
        (fun i hi ⟨r, hr, heq⟩ => hneg ⟨i, hi, r, hr, heq⟩)
      have hm_lb : (M : ℝ) ≤ ((2 ^ 19 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast (show M ≤ 2 ^ 19 * m by omega)
      have hlog_m : log (M : ℝ) - 19 * log 2 ≤ log (m : ℝ) := by
        have h1 := log_le_log hM_pos hm_lb
        rw [log_mul (by positivity) hm_pos.ne', Nat.cast_pow, Nat.cast_ofNat, log_pow] at h1
        push_cast at h1; linarith
      have harch_D : log (Real.sqrt (gN (b ^ 4) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) ≤
          log 2 + log (M : ℝ) / 2 := by
        have hsum_le : Real.sqrt (gN (b ^ 4) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ) ≤
            2 * Real.sqrt (M : ℝ) := by
          have hbM : (gN (b ^ 4) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left _ _
          have hcM : (gN (c ^ n) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
          linarith [Real.sqrt_le_sqrt hbM, Real.sqrt_le_sqrt hcM]
        have h1 := log_le_log (by positivity) hsum_le
        rw [log_mul (by norm_num) (Real.sqrt_pos.mpr hM_pos).ne', Real.log_sqrt hM_pos.le] at h1
        exact h1
      have lb : log (M : ℝ) - 19 * log 2 ≤ log (gN (b^4) : ℝ) :=
        hlog_m.trans (log_le_log hm_pos (by exact_mod_cast min_le_left _ _))
      have ub : log (gN (b^4) : ℝ) ≤ 10 * log 2 + log (gN (c^n) : ℝ) := by
        have e : (gN (b^4) : ℝ) ≤ (2:ℝ)^10 * (gN (c^n) : ℝ) := by
          exact_mod_cast (not_le.mp bigB).le
        have l := log_le_log hNb_pos e
        rw [log_mul (by positivity) hNc_pos.ne',log_pow] at l
        push_cast at l
        exact l
      unfold rC rB at hD
      rcases le_total (gN (b^4)) (gN (c^n)) with h|h
      · have h0 : M = gN (c^n) := max_eq_right h
        rw [h0] at harch_D lb ⊢
        constructor <;> linarith only [hD, harch_D, lb, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]
      · have h0 : M = gN (b^4) := max_eq_left h
        rw [h0] at harch_D ⊢
        constructor <;> linarith only [hD, harch_D, ub, log_two_gt_d9, log_two_lt_d9, log_three_lt_d9]

/-- Uniform cutoff for the binary cubic descent for n ≥ 7. -/
theorem small_right {a b c : GaussianInt} {n : ℕ} (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a^3 + b^4 = c^n) : gN c ≤ 220207095 := by
  have h := (master_bound a b c n hn ha hb hc hab hac hbc heqn).2
  by_contra! bad
  have h1 : 2^194 ≤ 220207096^7 := by decide +kernel
  have h2 : 220207096^7 ≤ (gN c)^7 := Nat.pow_le_pow_left (by omega) _
  have h3 : (gN c)^7 ≤ (gN c)^n := Nat.pow_le_pow_right (by omega) hn
  exact h.not_ge (h1.trans (h2.trans h3))

#print axioms master_bound
#print axioms small_right
end GaussPNQSeven
end
