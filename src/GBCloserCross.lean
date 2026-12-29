/-
SPDX-License-Identifier: Apache-2.0
For the left side of the fifth/seventh row, log₂(N(c)^7) < 583/5.
The proof is a sharpening of JointCross with separate local estimates at 2 and 3.
-/
import FifthBox
import GBShortContacts

noncomputable section
namespace GaussCloser
open SeventeenThreeHighMaster
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open GaussDSharp (Free Estimate Charge root_upper)
open GaussPNSeven (normalize)
open GaussPivot (undo_log)
variable {A B C : ℝ}

lemma observed_even (a b c : GaussianInt) (n : ℕ) (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) (he : 2 ∣ gN c) :
    GaussQuarticCross.XView 0.277 (gN a^3 : ℕ) (gN b^5 : ℕ) (gN c^n : ℕ) := by
  have q := GaussCross.observed a b c n hn ha hb hc hab hac hbc heqn
  refine ⟨q.ha,q.hu,q.hv,q.tri,?_⟩
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    normalize heqn
  rw [←haN,←hbN,←hcN,←gN_pow,←gN_pow,←gN_pow]
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have e : 2 ∣ gN c' := by rwa [hcN]
  have na := not_two_dvd_both (hac' hac).symm e
  have nb := not_two_dvd_both (hbc' hbc).symm e
  have t : GaussCross.xTwoDef a' b' = 0.277 := by
    simp [GaussCross.xTwoDef,Nat.factorization_eq_zero_of_not_dvd na,
      Nat.factorization_eq_zero_of_not_dvd nb]
  have r := GaussCross.ineq_X hn (gN_pos_iff.mp (by omega : 0 < gN a'))
    (gN_pos_iff.mp (by omega : 0 < gN b')) (gN_pos_iff.mp (by omega : 0 < gN c'))
    (hab' hab) (hac' hac) (hbc' hbc) hreg heqn'
  rw [t] at r
  exact r



lemma lowOdd (x : GaussCross.XView A B C)
    (h : Estimate 0.028146 0.0702 0.141 0.093 B C)
    (le : C ≤ B) : log C < (583/5) * log 2 := by
  by_contra! high
  have w := h.swap.uniform x.hv le
  unfold Charge at w
  have p := h.swap.far x.hv x.hu 5
    (by norm_num; linarith only [w,high,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at p
  have g := x.gap (2^4) (by norm_num) (by
    rw [log_pow];push_cast
    linarith only [p,high,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [GaussCross.rA] at g
  linarith only [g,p,high,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma lowEven (x : GaussQuarticCross.XView 0.277 A B C)
    (h : Estimate 0.028146 0.0702 0.367 (19/110) B C)
    (le : C ≤ B) : log C < (583/5) * log 2 := by
  by_contra! high
  have w := h.swap.uniform x.hv le
  unfold Charge at w
  have p := h.swap.far x.hv x.hu 4
    (by norm_num; linarith only [w,high,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at p
  have hg : log ((2:ℝ)^2 * 3^2 / 5) = 2 * log 2 + 2 * log 3 - log 5 := by
    rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow,log_pow]
    norm_num
  have g := x.gap (2^2*3^2/5) (by norm_num) (by
    rw [hg]
    linarith only [p,high,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9,log_five_gt_d9])
  norm_num [GaussQuarticCross.rA] at g
  linarith only [g,p,high,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

theorem left7 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 7) (hf : Free 5 7) (le : gN c^7 ≤ gN b^5) :
    gN c ≤ 104328 := by
  have cmp : ((gN c ^ 7 : ℕ) : ℝ) ≤ ((gN b ^ 5 : ℕ) : ℝ) := by exact_mod_cast le
  have hi : log ((gN c ^ 7 : ℕ) : ℝ) < (583/5)*log 2 := by
    by_cases h : 2 ∣ gN c
    · exact lowEven (observed_even a b c 7 (by decide) ha hb hc hab hac hbc heqn h)
        (GaussDSharp.measured a b c 7 (by decide) ha hb hc hab hac hbc heqn hf) cmp
    exact lowOdd (GaussCross.observed a b c 7 (by decide) ha hb hc hab hac hbc heqn)
      (GaussDCloser.measured a b c 7 (by decide) ha hb hc hab hac hbc heqn hf h) cmp
  have cp : 0 < gN c ^ 7 := pow_pos (by omega) _
  have hi5 : log (((gN c ^ 7)^5 : ℕ) : ℝ) < (583:ℕ)*log 2 := by
    rw [Nat.cast_pow, log_pow]
    push_cast at hi ⊢
    linarith only [hi]
  have ub := undo_log (k:=583) (pow_pos cp 5) hi5
  rw [← pow_mul] at ub
  exact root_upper ub (by decide +kernel)

#print axioms lowOdd
#print axioms lowEven
#print axioms left7
end GaussCloser
end
