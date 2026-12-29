/-
SPDX-License-Identifier: Apache-2.0
Asymmetric finite bounds, before filtering by the orientation of the equation.
-/
import SharpLimits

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

lemma of_window {B C t g z : ℕ} (hb : 0 < B) (hc : 0 < C)
    (h : Window t g z B C) : 2^g*B < C ∧ B < 2^z := by
  unfold Window at h
  have hu : (0:ℝ) < B := by exact_mod_cast hb
  have hv : (0:ℝ) < C := by exact_mod_cast hc
  constructor
  · have e : (2:ℝ)^g*(B:ℝ)<C := by
      rw [← log_lt_log_iff (by positivity) hv,log_mul (by positivity) (by positivity), log_pow]
      simpa using h.1
    exact_mod_cast e
  · have e : (B:ℝ)<2^z := by
      rw [← log_lt_log_iff hu (by positivity),log_pow]
      exact h.2.1
    exact_mod_cast e

lemma of_special {B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (h : Window 85 (1/8) 172 C B) : 13*C < 12*B ∧ C < 2^172 := by
  have hu : (0:ℝ) < B := by exact_mod_cast hb
  have hv : (0:ℝ) < C := by exact_mod_cast hc
  constructor
  · have e : (13:ℝ)*C < 12*B := by
      rw [← div_lt_iff₀' (by norm_num : (0:ℝ)<12),mul_div_right_comm,
        ← log_lt_log_iff (by positivity) hu,log_mul (by norm_num) hv.ne']
      have l := Real.log_le_sub_one_of_pos (show (0:ℝ)<13/12 by norm_num)
      have u := h.1
      norm_num at u
      linarith only [l,u,log_two_gt_d9]
    exact_mod_cast e
  · have e : (C:ℝ)<2^172 := by
      rw [← log_lt_log_iff hv (by positivity),log_pow]
      exact h.2.1
    exact_mod_cast e

lemma root_upper {m p k t : ℕ} (h : m^p<2^k) (u : 2^k ≤ (t+1)^p) : m ≤ t := by
  by_contra! he
  exact h.not_ge (u.trans (Nat.pow_le_pow_left he _))

lemma power_logs {U V t : ℕ} (hu : 0 < U) (huv : U ≤ V)
    (lo : 2^t < max U V) (hi : max U V < 2^198) :
    0 < (U:ℝ) ∧ (U:ℝ) ≤ V ∧ t * log 2 < log V ∧ log V < 198 * log 2 := by
  rw [max_eq_right huv] at lo hi
  have hv : (0:ℝ)<V := by exact_mod_cast (hu.trans_le huv)
  refine ⟨by exact_mod_cast hu,by exact_mod_cast huv,?_,?_⟩
  · rw [←log_pow,log_lt_log_iff (by positivity) hv]
    exact_mod_cast lo
  · have e : log V < log ((2:ℝ)^198) := by
      rw [log_lt_log_iff hv (by positivity)]
      exact_mod_cast hi
    rw [log_pow] at e
    simpa using e

def row7 (b c : ℕ) : Prop :=
  (2^4 * b^5 < c^7 ∧ b ≤ 88550676) ∨
  (13 * c^7 < 12 * b^5 ∧ c ≤ 24930847)

theorem reduce7 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 7) (hf : Free 5 7)
    (lo : 2^85 < max (gN b^5) (gN c^7)) : row7 (gN b) (gN c) := by
  have hi := GaussPNSeven.master_bound a b c 7 (by decide) ha hb hc hab hac hbc heqn
  have h := measured a b c 7 (by decide) ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b ^ 5 := pow_pos (by omega) _
  have cp : 0 < gN c ^ 7 := pow_pos (by omega) _
  rcases le_total (gN b^5) (gN c^7) with le|le
  · obtain ⟨p,q,r,s⟩ := power_logs bp le lo hi
    have w := bSmall7 h p q (by simpa using r) s
    obtain ⟨e,f⟩ := of_window (g:=4) (t:=85) (z:=132) bp cp (by simpa using w)
    exact .inl ⟨e,root_upper f (by decide)⟩
  · rw [max_comm] at lo hi
    obtain ⟨p,q,r,s⟩ := power_logs cp le lo hi
    have w := cSmall7 h.swap p q (by simpa using r) s
    obtain ⟨e,f⟩ := of_special bp cp w
    exact .inr ⟨e,root_upper f (by decide)⟩

#print axioms reduce7

def row11 (b c : ℕ) : Prop :=
  (2^22 * b^5 < c^11 ∧ b ≤ 1383604) ∨
  (2^8 * c^11 < b^5 ∧ c ≤ 27123)

theorem reduce11 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 11) (hf : Free 5 11)
    (lo : 2^90 < max (gN b^5) (gN c^11)) : row11 (gN b) (gN c) := by
  have hi := GaussPNSeven.master_bound a b c 11 (by decide) ha hb hc hab hac hbc heqn
  have h := measured a b c 11 (by decide) ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b ^ 5 := pow_pos (by omega) _
  have cp : 0 < gN c ^ 11 := pow_pos (by omega) _
  rcases le_total (gN b^5) (gN c^11) with le|le
  · obtain ⟨p,q,r,s⟩ := power_logs bp le lo hi
    have w := bSmall11 h p q (by simpa using r) s
    obtain ⟨e,f⟩ := of_window (g:=22) (t:=90) (z:=102) bp cp (by simpa using w)
    exact .inl ⟨e,root_upper f (by decide)⟩
  · rw [max_comm] at lo hi
    obtain ⟨p,q,r,s⟩ := power_logs cp le lo hi
    have w := cSmall11 h.swap p q (by simpa using r) s
    obtain ⟨e,f⟩ := of_window (g:=8) (t:=90) (z:=162) cp bp (by simpa using w)
    exact .inr ⟨e,root_upper f (by decide)⟩

#print axioms reduce11

def row13 (b c : ℕ) : Prop :=
  (2^27 * b^5 < c^13 ∧ b ≤ 602248) ∨
  (2^10 * c^13 < b^5 ∧ c ≤ 5069)

theorem reduce13 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 13) (hf : Free 5 13)
    (lo : 2^90 < max (gN b^5) (gN c^13)) : row13 (gN b) (gN c) := by
  have hi := GaussPNSeven.master_bound a b c 13 (by decide) ha hb hc hab hac hbc heqn
  have h := measured a b c 13 (by decide) ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b ^ 5 := pow_pos (by omega) _
  have cp : 0 < gN c ^ 13 := pow_pos (by omega) _
  rcases le_total (gN b^5) (gN c^13) with le|le
  · obtain ⟨p,q,r,s⟩ := power_logs bp le lo hi
    have w := bSmall13 h p q (by simpa using r) s
    obtain ⟨e,f⟩ := of_window (g:=27) (t:=90) (z:=96) bp cp (by simpa using w)
    exact .inl ⟨e,root_upper f (by decide)⟩
  · rw [max_comm] at lo hi
    obtain ⟨p,q,r,s⟩ := power_logs cp le lo hi
    have w := cSmall13 h.swap p q (by simpa using r) s
    obtain ⟨e,f⟩ := of_window (g:=10) (t:=90) (z:=160) cp bp (by simpa using w)
    exact .inr ⟨e,root_upper f (by decide)⟩

#print axioms reduce13

end GaussDSharp

