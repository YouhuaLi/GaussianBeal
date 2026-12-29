/-
SPDX-License-Identifier: Apache-2.0
Explicit norm rectangles for n = 7, 11, 13.
-/
import CrossD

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

theorem cross11 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 11) (hf : Free 5 11)
    (le : gN c^11 ≤ gN b^5) :
    (gN b ≤ 134217727 ∧ gN c ≤ 1403) := by
  have x := observed a b c 11 (by decide) ha hb hc hab hac hbc heqn
  have d := measured a b c 11 (by decide) ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b^5 := pow_pos (by omega) _
  have cp : 0 < gN c^11 := pow_pos (by omega) _
  obtain ⟨p,q⟩ := left11 x d (by exact_mod_cast le)
  exact ⟨root_upper (undo_log (k:=135) bp (by simpa using p)) (by decide),
    root_upper (undo_log (k:=115) cp (by simpa using q)) (by decide)⟩

#print axioms cross11

theorem cross13 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 13) (hf : Free 5 13)
    (le : gN c^13 ≤ gN b^5) :
    (gN b ≤ 134217727 ∧ gN c ≤ 436) := by
  have x := observed a b c 13 (by decide) ha hb hc hab hac hbc heqn
  have d := measured a b c 13 (by decide) ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b^5 := pow_pos (by omega) _
  have cp : 0 < gN c^13 := pow_pos (by omega) _
  obtain ⟨p,q⟩ := left13 x d (by exact_mod_cast le)
  exact ⟨root_upper (undo_log (k:=135) bp (by simpa using p)) (by decide),
    root_upper (undo_log (k:=114) cp (by simpa using q)) (by decide)⟩

#print axioms cross13

theorem cross7 (a b c : GaussianInt)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ 7) (hf : Free 5 7) :
    (gN b ≤ 1825676 ∧ gN c ≤ 524287) ∨
      (gN c^7 < gN b^5 ∧ gN b ≤ 177101353 ∧ gN c ≤ 215045) := by
  have x := observed a b c 7 (by decide) ha hb hc hab hac hbc heqn
  have d := measured a b c 7 (by decide) ha hb hc hab hac hbc heqn hf
  have bp : 0 < gN b^5 := pow_pos (by omega) _
  have cp : 0 < gN c^7 := pow_pos (by omega) _
  rcases dirs7 x d with ⟨p,q⟩|⟨le,p,q⟩
  · left
    exact ⟨root_upper (undo_log (k:=104) bp (by simpa using p)) (by decide),
      root_upper (undo_log (k:=133) cp (by simpa using q)) (by decide)⟩
  right
  refine ⟨by exact_mod_cast le,?_⟩
  exact ⟨root_upper (undo_log (k:=137) bp (by simpa using p)) (by decide),
    root_upper (undo_log (k:=124) cp (by simpa using q)) (by decide)⟩

#print axioms cross7

end GaussCross

