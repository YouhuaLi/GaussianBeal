import GBRemaining16
import Conjectures.GaussianBeal.FourFiveSeven
import Conjectures.GaussianBeal.FourFiveLarge
import Conjectures.GaussianBeal.FourPrimePair
import Conjectures.GaussianBeal.CubesSeven
import Conjectures.GaussianBeal.CubesEleven
import Conjectures.GaussianBeal.CubesThirteen
import Conjectures.GaussianBeal.CubesLarge
import AJ17
import Conjectures.GaussianBeal.QuarticSevenLow
import AJ21
import Conjectures.GaussianBeal.QuarticSeventeen
import Conjectures.GaussianBeal.QuarticNineteen
import Conjectures.GaussianBeal.QuarticTail
import Conjectures.GaussianBeal.QuinticSevenInner
import Conjectures.GaussianBeal.QuinticSevenGap

namespace GaussianBeal.Crowd.Cases16_Full
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 57000



theorem complete (h : KleinFull) : Remaining16 where
  hFourFiveSeven := Conjectures.GaussianBeal.FourFiveSeven
  hFourFiveLarge := Conjectures.GaussianBeal.FourFiveLarge
  hFourPrimePair := Conjectures.GaussianBeal.FourPrimePair
  hCubesSeven := Conjectures.GaussianBeal.CubesSeven
  hCubesEleven := Conjectures.GaussianBeal.CubesEleven
  hCubesThirteen := Conjectures.GaussianBeal.CubesThirteen
  hCubesLarge := Conjectures.GaussianBeal.CubesLarge
  hCubeSevenLarge := Conjectures.GaussianBeal.CubeSevenLarge
  hKleinFull := h
  hQuarticSevenLow := Conjectures.GaussianBeal.QuarticSevenLow
  hQuarticSevenHigh := Conjectures.GaussianBeal.QuarticSevenHigh
  hQuarticSeventeen := Conjectures.GaussianBeal.QuarticSeventeen
  hQuarticNineteen := Conjectures.GaussianBeal.QuarticNineteen
  hQuarticTail := Conjectures.GaussianBeal.QuarticTail
  hQuinticSevenInner := Conjectures.GaussianBeal.QuinticSevenInner
  hQuinticSevenGap := Conjectures.GaussianBeal.QuinticSevenGap

theorem equiv : KleinFull ↔ Remaining16 :=
  ⟨complete, fun h => h.hKleinFull⟩

theorem classification : KleinFull ↔ HeleniusUnique := equiv.trans endpoint16

theorem onlyOrbit : KleinFull ↔ HeleniusOrbit.OneOrbit := equiv.trans unique16

theorem countWitnesses (h : KleinFull) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  count16 (complete h)

theorem negative : ¬ KleinFull ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr equiv).trans negative16

#print axioms complete
#print axioms classification
#print axioms onlyOrbit
#print axioms countWitnesses
#print axioms negative
end GaussianBeal.Crowd.Cases16_Full
