import GBRemaining30
import Conjectures.GaussianBeal.QuinticElevenGap

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved33 : QuinticElevenGap :=
  Conjectures.GaussianBeal.QuinticElevenGap

structure Remaining29 : Prop where
  hFiveFivePrime : FiveFivePrime
  hFiveSevenPrime : FiveSevenPrime
  hFiveLargePair : FiveLargePair
  hLargePrimeTriple : LargePrimeTriple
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
  hCubeLargePair : CubeLargePair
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

theorem extend29 (h : Remaining29) : Remaining30 where
  hFiveFivePrime := h.hFiveFivePrime
  hFiveSevenPrime := h.hFiveSevenPrime
  hFiveLargePair := h.hFiveLargePair
  hLargePrimeTriple := h.hLargePrimeTriple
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
  hCubeLargePair := h.hCubeLargePair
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
  hQuinticElevenGap := solved33

theorem restrict29 (h : Remaining30) : Remaining29 where
  hFiveFivePrime := h.hFiveFivePrime
  hFiveSevenPrime := h.hFiveSevenPrime
  hFiveLargePair := h.hFiveLargePair
  hLargePrimeTriple := h.hLargePrimeTriple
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
  hCubeLargePair := h.hCubeLargePair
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

theorem same29 : Remaining29 ↔ Remaining30 := ⟨extend29, restrict29⟩
theorem cases29 : Remaining29 ↔ Packet := same29.trans cases30
theorem endpoint29 : Remaining29 ↔ HeleniusUnique := same29.trans endpoint30
theorem unique29 : Remaining29 ↔ HeleniusOrbit.OneOrbit := same29.trans unique30
theorem count29 (h : Remaining29) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count30 (extend29 h)
theorem negative29 : ¬ Remaining29 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same29).trans negative30

#print axioms solved33
#print axioms unique29
#print axioms endpoint29
#print axioms negative29
#print axioms count29
end GaussianBeal.Crowd
