import GaussCases16_Full
import Conjectures.GaussianBeal.KleinFull

/-! Global classification for nonzero, nonunit Gaussian integers. The first
    statement is exactly the proposed task L. There are no pending hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000

theorem Conjectures.GaussianBeal.HeleniusUnique : (by
  classical
  exact ∀ (a b c : GaussianInt) (x y z : ℕ),
    ((a ≠ 0 ∧ ¬ IsUnit a) ∧ (b ≠ 0 ∧ ¬ IsUnit b) ∧ (c ≠ 0 ∧ ¬ IsUnit c) ∧
      3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ a ^ x + b ^ y = c ^ z ∧
      ¬ ∃ p : GaussianInt, Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c) ↔
    (x = 3 ∧ y = 3 ∧ z = 4 ∧
      ((a = ⟨-2,1⟩ ∧ b = ⟨-2,-1⟩) ∨ (a = ⟨-2,-1⟩ ∧ b = ⟨-2,1⟩)) ∧
      (c = ⟨1,1⟩ ∨ c = ⟨-1,-1⟩ ∨ c = ⟨1,-1⟩ ∨ c = ⟨-1,1⟩)) ∨
    (x = 3 ∧ z = 3 ∧ y = 4 ∧
      ((-a = ⟨-2,1⟩ ∧ c = ⟨-2,-1⟩) ∨ (-a = ⟨-2,-1⟩ ∧ c = ⟨-2,1⟩)) ∧
      (b = ⟨1,1⟩ ∨ b = ⟨-1,-1⟩ ∨ b = ⟨1,-1⟩ ∨ b = ⟨-1,1⟩)) ∨
    (y = 3 ∧ z = 3 ∧ x = 4 ∧
      ((-b = ⟨-2,1⟩ ∧ c = ⟨-2,-1⟩) ∨ (-b = ⟨-2,-1⟩ ∧ c = ⟨-2,1⟩)) ∧
      (a = ⟨1,1⟩ ∨ a = ⟨-1,-1⟩ ∨ a = ⟨1,-1⟩ ∨ a = ⟨-1,1⟩))) := by
  exact GaussianBeal.Crowd.Cases16_Full.classification.mp
    Conjectures.GaussianBeal.KleinFull

namespace GaussianBeal.Final

theorem classification : Classification :=
  Crowd.endpoint_iff.mp Conjectures.GaussianBeal.HeleniusUnique

theorem oneOrbit : HeleniusOrbit.OneOrbit :=
  Crowd.Cases16_Full.onlyOrbit.mp Conjectures.GaussianBeal.KleinFull

theorem exactCount : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  Crowd.Cases16_Full.countWitnesses Conjectures.GaussianBeal.KleinFull

theorem exactList :
    Inventory.entries.Nodup ∧ Inventory.entries.length = 24 ∧
    ∀ a b c : G, ∀ x y z : ℕ,
      Counterexample a b c x y z ↔ (a,b,c,x,y,z) ∈ Inventory.entries :=
  ⟨Inventory.complete_count.1, Inventory.complete_count.2,
    fun a b c x y z => (classification a b c x y z).trans Inventory.mem_iff.symm⟩

end GaussianBeal.Final

#print axioms Conjectures.GaussianBeal.KleinFull
#print axioms Conjectures.GaussianBeal.HeleniusUnique
#print axioms GaussianBeal.Final.classification
#print axioms GaussianBeal.Final.oneOrbit
#print axioms GaussianBeal.Final.exactCount
#print axioms GaussianBeal.Final.exactList

