/-
SPDX-License-Identifier: Apache-2.0
The two residual right-large rectangles and the opposite cases.
-/
import PivotCut
import SharpRows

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
open GaussDSharp (Free measured Charge root_upper)

theorem boxes11 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 11) (hf : Free 5 11)
    (lo : 2^90 < max (gN b^5) (gN c^11)) :
    (gN b ≤ 32767 ∧ gN c ≤ 1237) ∨
      (2^8 * gN c^11 < gN b^5 ∧ gN c ≤ 27123) := by
  rcases GaussDSharp.reduce11 a b c ha hb hc hab hac hbc heqn hf lo with ⟨g,-⟩|w
  · left
    have gp : 2^20 * (gN b ^ 5) < gN c ^ 11 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2^20 ≤ 2^22)) g
    have gap : 10^6 * (gN b ^ 5) ≤ gN c ^ 11 :=
      (Nat.mul_le_mul_right _ (by decide : 10^6 ≤ 2^20)).trans gp.le
    have cap := right_large_11 (right_large a b c 11 (by decide) ha hb hc hab hac hbc heqn hf gap)
    have bp : 0 < gN b^5 := pow_pos (by omega) _
    have cp : 0 < gN c^11 := pow_pos (by omega) _
    have h := measured a b c 11 (by decide) ha hb hc hab hac hbc heqn hf
    have b1 := surplus bp cp h gp
    norm_num [Charge,GaussDSharp.rB,GaussDSharp.rC,GaussDSharp.d2] at b1
    have bcap : log (gN b ^ 5 : ℕ) < 75 * log 2 := by
      have cap' := cap
      norm_num at cap' ⊢
      linarith only [cap',b1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
    refine ⟨root_upper (undo_log (k:=75) bp (by simpa using bcap)) (by decide),
      root_upper (undo_log (k:=113) cp (by simpa using cap)) (by decide)⟩
  · exact .inr w

#print axioms boxes11

theorem boxes13 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 13) (hf : Free 5 13)
    (lo : 2^90 < max (gN b^5) (gN c^13)) :
    (gN b ≤ 10809 ∧ gN c ≤ 242) ∨
      (2^10 * gN c^13 < gN b^5 ∧ gN c ≤ 5069) := by
  rcases GaussDSharp.reduce13 a b c ha hb hc hab hac hbc heqn hf lo with ⟨g,-⟩|w
  · left
    have gp : 2^20 * (gN b ^ 5) < gN c ^ 13 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2^20 ≤ 2^27)) g
    have gap : 10^6 * (gN b ^ 5) ≤ gN c ^ 13 :=
      (Nat.mul_le_mul_right _ (by decide : 10^6 ≤ 2^20)).trans gp.le
    have cap := right_large_13 (right_large a b c 13 (by decide) ha hb hc hab hac hbc heqn hf gap)
    have bp : 0 < gN b^5 := pow_pos (by omega) _
    have cp : 0 < gN c^13 := pow_pos (by omega) _
    have h := measured a b c 13 (by decide) ha hb hc hab hac hbc heqn hf
    have b1 := surplus bp cp h gp
    norm_num [Charge,GaussDSharp.rB,GaussDSharp.rC,GaussDSharp.d2] at b1
    have bcap : log (gN b ^ 5 : ℕ) < 67 * log 2 := by
      have cap' := cap
      norm_num at cap' ⊢
      linarith only [cap',b1,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
    refine ⟨root_upper (undo_log (k:=67) bp (by simpa using bcap)) (by decide),
      root_upper (undo_log (k:=103) cp (by simpa using cap)) (by decide)⟩
  · exact .inr w

#print axioms boxes13

end GaussPivot

