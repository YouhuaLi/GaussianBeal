import HeleniusEndToEnd
set_option autoImplicit false
set_option maxHeartbeats 12000000
example : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 4 ≠ c ^ 5) := Conjectures.GaussianBeal.KleinFull
example : (by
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
      (a = ⟨1,1⟩ ∨ a = ⟨-1,-1⟩ ∨ a = ⟨1,-1⟩ ∨ a = ⟨-1,1⟩))) := Conjectures.GaussianBeal.HeleniusUnique
example : GaussianBeal.HeleniusOrbit.OneOrbit := GaussianBeal.Final.oneOrbit
example : Nonempty (Fin 24 ≃ GaussianBeal.HeleniusOrbit.Witness) := GaussianBeal.Final.exactCount
#print axioms Conjectures.GaussianBeal.KleinFull
#print axioms Conjectures.GaussianBeal.HeleniusUnique
#print axioms GaussianBeal.Final.classification
#print axioms GaussianBeal.Final.oneOrbit
#print axioms GaussianBeal.Final.exactCount
#print axioms GaussianBeal.Final.exactList
#print Conjectures.GaussianBeal.HeleniusUnique
#print GaussianBeal.Final.exactList
