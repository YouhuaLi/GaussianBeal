/-
SPDX-License-Identifier: Apache-2.0
A common finite rectangle for every n ≥ 7.
-/
import CrossRows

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
open GaussDSharp (Free measured root_upper)
open GaussPivot (undo_log)


lemma loss_le {U V : ℝ} {n : ℕ} (hv : 1 ≤ V)
    (d : GaussDSharp.Estimate GaussDSharp.rB (GaussDSharp.rC n)
      (GaussDSharp.d2 n) (19 / 110) U V) :
    GaussDSharp.Estimate 0.028146 0.0702 (0.367) (19 / 110) U V := by
  have v := Real.log_nonneg hv
  unfold GaussDSharp.Estimate at *
  unfold GaussDSharp.rB GaussDSharp.rC GaussDSharp.d2 at d
  split_ifs at d <;> linarith only [v,d,log_two_gt_d9]

/-- No lower height hypothesis or restriction on the factors of n. -/
theorem allFifth (a b c : GaussianInt) (n : ℕ) (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) (hf : Free 5 n) :
    gN b ≤ 177101353 ∧ gN c ^ n < 2^133 ∧ n < 133 := by
  have x := observed a b c n hn ha hb hc hab hac hbc heqn
  have d := measured a b c n hn ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b^5 := pow_pos (by omega) _
  have cp : 0 < gN c^n := pow_pos (by omega) _
  have h1 : (1:ℝ) ≤ (↑(gN c ^ n : ℕ)) := by exact_mod_cast (show 1 ≤ gN c^n from cp)
  have ec : (2:ℕ)^n ≤ gN c ^ n := Nat.pow_le_pow_left hc n
  have r : gN b ≤ 177101353 ∧ gN c ^ n < 2^133 := by
    rcases dirs7 x (loss_le h1 d) with ⟨p,q⟩|⟨_,p,q⟩
    · exact ⟨root_upper (undo_log (k:=104) bp (by simpa using p)) (by decide),
        undo_log (k:=133) cp (by simpa using q)⟩
    exact ⟨root_upper (undo_log (k:=137) bp (by simpa using p)) (by decide),
      (undo_log (k:=124) cp (by simpa using q)).trans (by decide)⟩
  exact ⟨r.1,r.2,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ec.trans_lt r.2)⟩

#print axioms allFifth
end GaussCross
