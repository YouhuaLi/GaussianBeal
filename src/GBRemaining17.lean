import GBRemaining18
import CQEnd

namespace GaussianBeal.Crowd
set_option autoImplicit false

theorem solved23 : QuarticThirteen :=
  Conjectures.GaussianBeal.QuarticThirteen

structure Remaining17 : Prop where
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
  hQuarticSeventeen : QuarticSeventeen
  hQuarticNineteen : QuarticNineteen
  hQuarticTail : QuarticTail
  hQuinticSevenInner : QuinticSevenInner
  hQuinticSevenGap : QuinticSevenGap

theorem extend17 (h : Remaining17) : Remaining18 where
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
  hQuarticSeventeen := h.hQuarticSeventeen
  hQuarticNineteen := h.hQuarticNineteen
  hQuarticTail := h.hQuarticTail
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap
  hQuarticThirteen := solved23

theorem restrict17 (h : Remaining18) : Remaining17 where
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
  hQuarticSeventeen := h.hQuarticSeventeen
  hQuarticNineteen := h.hQuarticNineteen
  hQuarticTail := h.hQuarticTail
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap

theorem same17 : Remaining17 ↔ Remaining18 := ⟨extend17,restrict17⟩
theorem cases17 : Remaining17 ↔ Packet := same17.trans cases18
theorem endpoint17 : Remaining17 ↔ HeleniusUnique := same17.trans endpoint18
theorem unique17 : Remaining17 ↔ HeleniusOrbit.OneOrbit := same17.trans unique18
theorem count17 (h : Remaining17) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count18 (extend17 h)
theorem negative17 : ¬ Remaining17 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr same17).trans negative18

#print axioms solved23
#print axioms unique17
#print axioms endpoint17
#print axioms negative17
#print axioms count17
end GaussianBeal.Crowd
