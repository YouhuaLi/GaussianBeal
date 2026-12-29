import GBRemaining29
import JoinedCase18

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved18 : CubeLargePair :=
  Conjectures.GaussianBeal.CubeLargePair

structure Remaining28 : Prop where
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

theorem extend28 (h : Remaining28) : Remaining29 where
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
  hCubeLargePair := solved18

theorem restrict28 (h : Remaining29) : Remaining28 where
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

theorem same28 : Remaining28 ↔ Remaining29 := ⟨extend28, restrict28⟩
theorem cases28 : Remaining28 ↔ Packet := same28.trans cases29
theorem endpoint28 : Remaining28 ↔ HeleniusUnique := same28.trans endpoint29
theorem unique28 : Remaining28 ↔ HeleniusOrbit.OneOrbit := same28.trans unique29
theorem count28 (h : Remaining28) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count29 (extend28 h)
theorem negative28 : ¬ Remaining28 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same28).trans negative29

#print axioms solved18
#print axioms unique28
#print axioms endpoint28
#print axioms negative28
#print axioms count28
end GaussianBeal.Crowd
