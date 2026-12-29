import GBRemaining28
import FiveJoin

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved03 : FiveLargePair :=
  Conjectures.GaussianBeal.FiveLargePair

structure Remaining27 : Prop where
  hFiveFivePrime : FiveFivePrime
  hFiveSevenPrime : FiveSevenPrime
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

theorem extend27 (h : Remaining27) : Remaining28 where
  hFiveFivePrime := h.hFiveFivePrime
  hFiveSevenPrime := h.hFiveSevenPrime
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
  hFiveLargePair := solved03

theorem restrict27 (h : Remaining28) : Remaining27 where
  hFiveFivePrime := h.hFiveFivePrime
  hFiveSevenPrime := h.hFiveSevenPrime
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

theorem same27 : Remaining27 ↔ Remaining28 := ⟨extend27,restrict27⟩
theorem cases27 : Remaining27 ↔ Packet := same27.trans cases28
theorem endpoint27 : Remaining27 ↔ HeleniusUnique := same27.trans endpoint28
theorem unique27 : Remaining27 ↔ HeleniusOrbit.OneOrbit := same27.trans unique28
theorem count27 (h : Remaining27) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count28 (extend27 h)
theorem negative27 : ¬ Remaining27 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same27).trans negative28

#print axioms solved03
#print axioms unique27
#print axioms endpoint27
#print axioms negative27
#print axioms count27
end GaussianBeal.Crowd
