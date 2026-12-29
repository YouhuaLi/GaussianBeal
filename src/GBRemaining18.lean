import GBRemaining19
import S5Join

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved11 : CubesFive :=
  Conjectures.GaussianBeal.CubesFive

structure Remaining18 : Prop where
  hFourFiveSeven : FourFiveSeven
  hFourFiveLarge : FourFiveLarge
  hFourPrimePair : FourPrimePair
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

theorem extend18 (h : Remaining18) : Remaining19 where
  hFourFiveSeven := h.hFourFiveSeven
  hFourFiveLarge := h.hFourFiveLarge
  hFourPrimePair := h.hFourPrimePair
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
  hCubesFive := solved11

theorem restrict18 (h : Remaining19) : Remaining18 where
  hFourFiveSeven := h.hFourFiveSeven
  hFourFiveLarge := h.hFourFiveLarge
  hFourPrimePair := h.hFourPrimePair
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

theorem same18 : Remaining18 ↔ Remaining19 := ⟨extend18,restrict18⟩
theorem cases18 : Remaining18 ↔ Packet := same18.trans cases19
theorem endpoint18 : Remaining18 ↔ HeleniusUnique := same18.trans endpoint19
theorem unique18 : Remaining18 ↔ HeleniusOrbit.OneOrbit := same18.trans unique19
theorem count18 (h : Remaining18) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count19 (extend18 h)
theorem negative18 : ¬ Remaining18 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same18).trans negative19

#print axioms solved11
#print axioms unique18
#print axioms endpoint18
#print axioms negative18
#print axioms count18
end GaussianBeal.Crowd
