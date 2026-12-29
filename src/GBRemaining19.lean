import GBRemaining20
import IsoJoin

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved27 : CubeFiveFive :=
  Conjectures.GaussianBeal.CubeFiveFive

structure Remaining19 : Prop where
  hFourFiveSeven : FourFiveSeven
  hFourFiveLarge : FourFiveLarge
  hFourPrimePair : FourPrimePair
  hCubesFive : CubesFive
  hCubesSeven : CubesSeven
  hCubesEleven : CubesEleven
  hCubesThirteen : CubesThirteen
  hCubesLarge : CubesLarge
  hCubeSevenLarge : CubeSevenLarge
  hKleinFull : KleinFull
  hQuarticSevenLow : QuarticSevenLow
  hQuarticSevenHigh : QuarticSevenHigh
  hQuarticEleven : QuarticEleven
  hQuarticThirteen : QuarticThirteen
  hQuarticSeventeen : QuarticSeventeen
  hQuarticNineteen : QuarticNineteen
  hQuarticTail : QuarticTail
  hQuinticSevenInner : QuinticSevenInner
  hQuinticSevenGap : QuinticSevenGap

theorem extend19 (h : Remaining19) : Remaining20 where
  hFourFiveSeven := h.hFourFiveSeven
  hFourFiveLarge := h.hFourFiveLarge
  hFourPrimePair := h.hFourPrimePair
  hCubesFive := h.hCubesFive
  hCubesSeven := h.hCubesSeven
  hCubesEleven := h.hCubesEleven
  hCubesThirteen := h.hCubesThirteen
  hCubesLarge := h.hCubesLarge
  hCubeSevenLarge := h.hCubeSevenLarge
  hKleinFull := h.hKleinFull
  hQuarticSevenLow := h.hQuarticSevenLow
  hQuarticSevenHigh := h.hQuarticSevenHigh
  hQuarticEleven := h.hQuarticEleven
  hQuarticThirteen := h.hQuarticThirteen
  hQuarticSeventeen := h.hQuarticSeventeen
  hQuarticNineteen := h.hQuarticNineteen
  hQuarticTail := h.hQuarticTail
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap
  hCubeFiveFive := solved27

theorem restrict19 (h : Remaining20) : Remaining19 where
  hFourFiveSeven := h.hFourFiveSeven
  hFourFiveLarge := h.hFourFiveLarge
  hFourPrimePair := h.hFourPrimePair
  hCubesFive := h.hCubesFive
  hCubesSeven := h.hCubesSeven
  hCubesEleven := h.hCubesEleven
  hCubesThirteen := h.hCubesThirteen
  hCubesLarge := h.hCubesLarge
  hCubeSevenLarge := h.hCubeSevenLarge
  hKleinFull := h.hKleinFull
  hQuarticSevenLow := h.hQuarticSevenLow
  hQuarticSevenHigh := h.hQuarticSevenHigh
  hQuarticEleven := h.hQuarticEleven
  hQuarticThirteen := h.hQuarticThirteen
  hQuarticSeventeen := h.hQuarticSeventeen
  hQuarticNineteen := h.hQuarticNineteen
  hQuarticTail := h.hQuarticTail
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap

theorem same19 : Remaining19 ↔ Remaining20 := ⟨extend19,restrict19⟩
theorem cases19 : Remaining19 ↔ Packet := same19.trans cases20
theorem endpoint19 : Remaining19 ↔ HeleniusUnique := same19.trans endpoint20
theorem unique19 : Remaining19 ↔ HeleniusOrbit.OneOrbit := same19.trans unique20
theorem count19 (h : Remaining19) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count20 (extend19 h)
theorem negative19 : ¬ Remaining19 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same19).trans negative20

#print axioms solved27
#print axioms unique19
#print axioms endpoint19
#print axioms negative19
#print axioms count19
end GaussianBeal.Crowd
