import GBFinal
import GBPrimeRows
import GBAnswerInner11
import GBAnswerInner13
import GBAnswerLow11
import GBAnswerLow13
import GBAnswerLow7
import GBAnswerK
import GBAnswerTail
import GBAnswerGap13

/- The 9 discharged fields have proofs at the exact published types. -/
namespace GaussianBeal.Crowd
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 65000

structure Remaining30 : Prop where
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
  hQuinticElevenGap : QuinticElevenGap

theorem assemble30 (h : Remaining30) : Packet where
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
  hQuinticSevenLow := Conjectures.GaussianBeal.QuinticSevenLow
  hQuinticSevenInner := h.hQuinticSevenInner
  hQuinticSevenGap := h.hQuinticSevenGap
  hQuinticElevenLow := Conjectures.GaussianBeal.QuinticElevenLow
  hQuinticElevenInner := Conjectures.GaussianBeal.QuinticElevenInner
  hQuinticElevenGap := h.hQuinticElevenGap
  hQuinticThirteenLow := Conjectures.GaussianBeal.QuinticThirteenLow
  hQuinticThirteenInner := Conjectures.GaussianBeal.QuinticThirteenInner
  hQuinticThirteenGap := Conjectures.GaussianBeal.QuinticThirteenGap
  hResidualSeventeen := Conjectures.GaussianBeal.ResidualSeventeen
  hResidualNineteen := Conjectures.GaussianBeal.ResidualNineteen
  hQuinticTail := Conjectures.GaussianBeal.QuinticTail

theorem remaining30 (h : Packet) : Remaining30 where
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
  hQuinticElevenGap := h.hQuinticElevenGap

theorem cases30 : Remaining30 ↔ Packet := ⟨assemble30, remaining30⟩

theorem endpoint30 : Remaining30 ↔ HeleniusUnique := cases30.trans exactTasks
theorem unique30 : Remaining30 ↔ HeleniusOrbit.OneOrbit := cases30.trans exactlyOne
theorem count30 (h : Remaining30) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  ordered (assemble30 h)

#print axioms cases30
#print axioms endpoint30
#print axioms unique30
#print axioms count30

/- The smaller list on the public desk keeps both original public IDs.
   Use the two certificates supplied by the caller and the seven internal
   certificates. This proof does not consume local solutions to those IDs. -/
def Public32 : Prop := Remaining30 ∧ ResidualSeventeen ∧ ResidualNineteen

theorem assemble32 (h : Public32) : Packet where
  hFiveFivePrime := h.1.hFiveFivePrime
  hFiveSevenPrime := h.1.hFiveSevenPrime
  hFiveLargePair := h.1.hFiveLargePair
  hLargePrimeTriple := h.1.hLargePrimeTriple
  hFourthSum := h.1.hFourthSum
  hFourthDifference := h.1.hFourthDifference
  hFourFiveFive := h.1.hFourFiveFive
  hFourFiveSeven := h.1.hFourFiveSeven
  hFourFiveLarge := h.1.hFourFiveLarge
  hFourPrimePair := h.1.hFourPrimePair
  hCubesFive := h.1.hCubesFive
  hCubesSeven := h.1.hCubesSeven
  hCubesEleven := h.1.hCubesEleven
  hCubesThirteen := h.1.hCubesThirteen
  hCubesLarge := h.1.hCubesLarge
  hCubeSevenSeven := h.1.hCubeSevenSeven
  hCubeSevenLarge := h.1.hCubeSevenLarge
  hCubeLargePair := h.1.hCubeLargePair
  hKleinFull := h.1.hKleinFull
  hQuarticSevenLow := h.1.hQuarticSevenLow
  hQuarticSevenHigh := h.1.hQuarticSevenHigh
  hQuarticEleven := h.1.hQuarticEleven
  hQuarticThirteen := h.1.hQuarticThirteen
  hQuarticSeventeen := h.1.hQuarticSeventeen
  hQuarticNineteen := h.1.hQuarticNineteen
  hQuarticTail := h.1.hQuarticTail
  hCubeFiveFive := h.1.hCubeFiveFive
  hQuinticSevenLow := Conjectures.GaussianBeal.QuinticSevenLow
  hQuinticSevenInner := h.1.hQuinticSevenInner
  hQuinticSevenGap := h.1.hQuinticSevenGap
  hQuinticElevenLow := Conjectures.GaussianBeal.QuinticElevenLow
  hQuinticElevenInner := Conjectures.GaussianBeal.QuinticElevenInner
  hQuinticElevenGap := h.1.hQuinticElevenGap
  hQuinticThirteenLow := Conjectures.GaussianBeal.QuinticThirteenLow
  hQuinticThirteenInner := Conjectures.GaussianBeal.QuinticThirteenInner
  hQuinticThirteenGap := Conjectures.GaussianBeal.QuinticThirteenGap
  hResidualSeventeen := h.2.1
  hResidualNineteen := h.2.2
  hQuinticTail := Conjectures.GaussianBeal.QuinticTail

theorem cases32 : Public32 ↔ Packet :=
  ⟨assemble32,fun p => ⟨remaining30 p,p.hResidualSeventeen,p.hResidualNineteen⟩⟩

theorem endpoint32 : Public32 ↔ HeleniusUnique := cases32.trans exactTasks
theorem unique32 : Public32 ↔ HeleniusOrbit.OneOrbit := cases32.trans exactlyOne
theorem count32 (h : Public32) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  ordered (assemble32 h)

theorem roster32 (h : Public32) :
    Inventory.entries.Nodup ∧ Inventory.entries.length = 24 ∧
    ∀ a b c : G, ∀ x y z : ℕ,
      Counterexample a b c x y z ↔ (a,b,c,x,y,z) ∈ Inventory.entries :=
  orderedList (assemble32 h)

theorem sameTarget : Public32 ↔ Remaining30 := cases32.trans cases30.symm

theorem negative30 : ¬ Remaining30 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z := by
  constructor
  · intro neg
    by_contra no
    apply neg
    apply cases30.mpr
    apply classification.mpr
    intro a b c x y z
    constructor
    · intro e
      by_contra k
      exact no ⟨a,b,c,x,y,z,e,k⟩
    · exact fun h => h.counterexample
  · rintro ⟨a,b,c,x,y,z,e,k⟩ h
    exact k ((classification.mp (assemble30 h) a b c x y z).mp e)

theorem negative32 : ¬ Public32 ↔
    ∃ a b c : GaussianInt, ∃ x y z : ℕ,
      Counterexample a b c x y z ∧ ¬ Helenius a b c x y z :=
  (not_congr sameTarget).trans negative30

#print axioms cases32
#print axioms endpoint32
#print axioms unique32
#print axioms count32
#print axioms roster32
#print axioms sameTarget
#print axioms negative30
#print axioms negative32
end GaussianBeal.Crowd
