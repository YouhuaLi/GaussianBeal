/-
SPDX-License-Identifier: Apache-2.0
Optional bounds for the Gaussian fifth-power row. No use of task answers.
-/
import GBCloserCross

noncomputable section
namespace GaussCloser
open SeventeenThreeHighMaster
open Real
open GaussDSharp (Estimate Charge root_upper)
open GaussPivot (undo_log)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 5000

variable {A B C : ℝ}

/-- Right norm odd, with the power of the right norm dominant. -/
lemma oddRight (x : GaussCross.XView A B C)
    (e : Estimate 0.028146 0.07479 0.141 0.093 B C)
    (le : B ≤ C) :
    log B < 67 * log 2 ∧ log C < (531/4) * log 2 := by
  have w := e.uniform x.hu le
  unfold Charge at w
  have top : log C < (531/4) * log 2 := by
    by_contra! hi
    have g := x.flip.gap (2^6) (by norm_num) (by
      rw [log_pow];push_cast
      linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [GaussCross.rA] at g
    linarith only [g,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  refine ⟨?_,top⟩
  by_contra! hi
  have p := e.far x.hu x.hv 10 (by
    norm_num
    linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at p
  linarith only [p,hi,top,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

/-- Right norm odd, with the fifth power dominant. -/
lemma oddLeft (x : GaussCross.XView A B C)
    (e : Estimate 0.028146 0.07479 0.141 0.093 B C)
    (le : C ≤ B) :
    log B < (531/4) * log 2 ∧ log C < 108 * log 2 := by
  have w := e.swap.uniform x.hv le
  unfold Charge at w
  have top : log B < (531/4) * log 2 := by
    by_contra! hi
    have p := e.swap.far x.hv x.hu 10 (by
      norm_num
      linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [Charge] at p
    have g := x.gap (2^6) (by norm_num) (by
      rw [log_pow];push_cast
      linarith only [p,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [GaussCross.rA] at g
    linarith only [g,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  refine ⟨top,?_⟩
  by_contra! hi
  have p := e.swap.far x.hv x.hu 10 (by
    norm_num
    linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at p
  linarith only [p,hi,top,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

/-- Right norm even, with the power of the right norm dominant. -/
lemma evenRight (x : GaussQuarticCross.XView 0.277 A B C)
    (e : Estimate 0.028146 0.07479 (59/220) (19/110) B C)
    (le : B ≤ C) :
    log B < 74 * log 2 ∧ log C < 124 * log 2 := by
  have w := e.uniform x.hu le
  unfold Charge at w
  have top : log C < 124 * log 2 := by
    by_contra! hi
    have g := x.flip.gap (2^5) (by norm_num) (by
      rw [log_pow];push_cast
      linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [GaussQuarticCross.rA] at g
    linarith only [g,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  refine ⟨?_,top⟩
  by_contra! hi
  have p := e.far x.hu x.hv 10 (by
    norm_num
    linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at p
  linarith only [p,hi,top,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

/-- Right norm even, with the fifth power dominant. -/
lemma evenLeft (x : GaussQuarticCross.XView 0.277 A B C)
    (e : Estimate 0.028146 0.07479 (59/220) (19/110) B C)
    (le : C ≤ B) :
    log B < 125 * log 2 ∧ log C < 106 * log 2 := by
  have w := e.swap.uniform x.hv le
  unfold Charge at w
  have top : log B < 125 * log 2 := by
    by_contra! hi
    have p := e.swap.far x.hv x.hu 8 (by
      norm_num
      linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [Charge] at p
    have g := x.gap (2^3*3) (by norm_num) (by
      rw [log_mul (by norm_num) (by norm_num),log_pow];push_cast
      linarith only [p,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
    norm_num [GaussQuarticCross.rA] at g
    linarith only [g,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  refine ⟨top,?_⟩
  by_contra! hi
  have p := e.swap.far x.hv x.hu 8 (by
    norm_num
    linarith only [w,hi,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9])
  norm_num [Charge] at p
  linarith only [p,hi,top,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma quarter_log {z : ℕ} (pz : 0 < z)
    (h : log (z:ℝ) < (531/4) * log 2) : z^4 < 2^531 := by
  apply undo_log (pow_pos pz 4)
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith only [h]

/-- Four alternatives depending on parity and the relative powered norms. -/
def Windows (S T n : ℕ) : Prop :=
  if 2 ∣ T then
    (S^5 ≤ T^n ∧ S ≤ 28526 ∧ T^n < 2^124) ∨
    (T^n < S^5 ∧ S ≤ 33554431 ∧ T^n < 2^106)
  else
    (S^5 ≤ T^n ∧ S ≤ 10809 ∧ (T^n)^4 < 2^531) ∨
    (T^n < S^5 ∧ S ≤ 98253127 ∧ T^n < 2^108)

variable {a b c : GaussianInt} {n : ℕ}

theorem windows (hn : 13 ≤ n) (odd : Odd n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) :
    Windows b.norm.natAbs c.norm.natAbs n := by
  change 2 ≤ gN a at ha
  change 2 ≤ gN b at hb
  change 2 ≤ gN c at hc
  change Windows (gN b) (gN c) n
  have hf := GaussianBealOdd.free (by omega) odd
  have bp : 0 < gN b^5 := pow_pos (by omega) _
  have cp : 0 < gN c^n := pow_pos (by omega) _
  unfold Windows
  by_cases hc2 : 2 ∣ gN c
  · rw [if_pos hc2]
    have x := observed_even a b c n (by omega) ha hb hc hab hac hbc heqn hc2
    have e := GaussDSharp.measured a b c n (by omega) ha hb hc hab hac hbc heqn hf
    rw [GaussDSharp.rC, GaussDSharp.d2, if_pos hn, if_pos hn] at e
    rcases le_or_gt (gN b^5) (gN c^n) with h|h
    · obtain ⟨p,q⟩ := evenRight x e (by exact_mod_cast h)
      exact .inl ⟨h,root_upper (undo_log (k:=74) bp (by simpa using p)) (by decide +kernel),
        undo_log (k:=124) cp (by simpa using q)⟩
    · obtain ⟨p,q⟩ := evenLeft x e (by exact_mod_cast h.le)
      exact .inr ⟨h,root_upper (undo_log (k:=125) bp (by simpa using p)) (by decide +kernel),
        undo_log (k:=106) cp (by simpa using q)⟩
  rw [if_neg hc2]
  have x := GaussCross.observed a b c n (by omega) ha hb hc hab hac hbc heqn
  have e := GaussDCloser.measured a b c n (by omega) ha hb hc hab hac hbc heqn hf hc2
  rw [GaussDSharp.rC, if_pos hn] at e
  rcases le_or_gt (gN b^5) (gN c^n) with h|h
  · obtain ⟨p,q⟩ := oddRight x e (by exact_mod_cast h)
    exact .inl ⟨h,root_upper (undo_log (k:=67) bp (by simpa using p)) (by decide +kernel),
      quarter_log cp q⟩
  · obtain ⟨p,q⟩ := oddLeft x e (by exact_mod_cast h.le)
    have u := quarter_log bp p
    rw [← pow_mul] at u
    exact .inr ⟨h,root_upper u (by decide +kernel),undo_log (k:=108) cp (by simpa using q)⟩

#print axioms windows

end GaussCloser
end
