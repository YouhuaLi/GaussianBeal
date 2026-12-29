import GBRemaining26
import TriJoin

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved04 : LargePrimeTriple :=
  Conjectures.GaussianBeal.LargePrimeTriple

structure Remaining25 : Prop where
  hFiveFivePrime : FiveFivePrime
  hFourthSum : FourthSum
  hFourthDifference : FourthDifference
  hFourFiveFive : FourFiveFive
  hFourFiveSeven : FourFiveSeven
  hFourFiveLarge : FourFiveLarge
  hFourPrimePair : FourPrimePair
  hCubesFive : CubesFive
  hCubesSeven : CubesSeven
  hCubesEleven : CubesEleven
  hCubesThirteen : CubesThirteen
  hCubesLarge : CubesLarge
  hCubeSevenSeven : CubeSevenSeven
  hCubeSevenLarge : CubeSevenLarge
  hKleinFull : KleinFull
  hQuarticSevenLow : QuarticSevenLow
  hQuarticSevenHigh : QuarticSevenHigh
  hQuarticEleven : QuarticEleven
  hQuarticThirteen : QuarticThirteen
  hQuarticSeventeen : QuarticSeventeen
  hQuarticNineteen : QuarticNineteen
  hQuarticTail : QuarticTail
  hCubeFiveFive : CubeFiveFive
  hQuinticSevenInner : QuinticSevenInner
  hQuinticSevenGap : QuinticSevenGap

theorem extend25 (h : Remaining25) : Remaining26 where
  hFiveFivePrime := h.hFiveFivePrime
  hFourthSum := h.hFourthSum
  hFourthDifference := h.hFourthDifference
  hFourFiveFive := h.hFourFiveFive
  hFourFiveSeven := h.hFourFiveSeven
  hFourFiveLarge := h.hFourFiveLarge
  hFourPrimePair := h.hFourPrimePair
  hCubesFive := h.hCubesFive
  hCubesSeven := h.hCubesSeven
  hCubesEleven := h.hCubesEleven
  hCubesThirteen := h.hCubesThirteen
  hCubesLarge := h.hCubesLarge
  hCubeSevenSeven := h.hCubeSevenSeven
  hCubeSevenLarge := h.hCubeSevenLarge
  hKleinFull := h.hKleinFull
  hQuarticSevenLow := h.hQuarticSevenLow
  hQuarticSevenHigh := h.hQuarticSevenHigh
  hQuarticEleven := h.hQuarticEleven
  hQuarticThirteen := h.hQuarticThirteen
  hQuarticSeventeen := h.hQuarticSeventeen
  hQuarticNineteen := h.hQuarticNineteen
  hQuarticTail := h.hQuarticTail
  hCubeFiveFive := h.hCubeFiveFive
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap
  hLargePrimeTriple := solved04

theorem restrict25 (h : Remaining26) : Remaining25 where
  hFiveFivePrime := h.hFiveFivePrime
  hFourthSum := h.hFourthSum
  hFourthDifference := h.hFourthDifference
  hFourFiveFive := h.hFourFiveFive
  hFourFiveSeven := h.hFourFiveSeven
  hFourFiveLarge := h.hFourFiveLarge
  hFourPrimePair := h.hFourPrimePair
  hCubesFive := h.hCubesFive
  hCubesSeven := h.hCubesSeven
  hCubesEleven := h.hCubesEleven
  hCubesThirteen := h.hCubesThirteen
  hCubesLarge := h.hCubesLarge
  hCubeSevenSeven := h.hCubeSevenSeven
  hCubeSevenLarge := h.hCubeSevenLarge
  hKleinFull := h.hKleinFull
  hQuarticSevenLow := h.hQuarticSevenLow
  hQuarticSevenHigh := h.hQuarticSevenHigh
  hQuarticEleven := h.hQuarticEleven
  hQuarticThirteen := h.hQuarticThirteen
  hQuarticSeventeen := h.hQuarticSeventeen
  hQuarticNineteen := h.hQuarticNineteen
  hQuarticTail := h.hQuarticTail
  hCubeFiveFive := h.hCubeFiveFive
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap

theorem same25 : Remaining25 ↔ Remaining26 := ⟨extend25,restrict25⟩
theorem cases25 : Remaining25 ↔ Packet := same25.trans cases26
theorem endpoint25 : Remaining25 ↔ HeleniusUnique := same25.trans endpoint26
theorem unique25 : Remaining25 ↔ HeleniusOrbit.OneOrbit := same25.trans unique26
theorem count25 (h : Remaining25) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count26 (extend25 h)
theorem negative25 : ¬ Remaining25 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same25).trans negative26

#print axioms solved04
#print axioms unique25
#print axioms endpoint25
#print axioms negative25
#print axioms count25
end GaussianBeal.Crowd
