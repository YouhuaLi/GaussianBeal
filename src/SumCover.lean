import SumSeeds
namespace QuartSum
open GaussianBealOdd Twin
set_option autoImplicit false
set_option maxHeartbeats 23500000
set_option maxRecDepth 62000

theorem strip5_0 : block 74 5404 seed5 gs5 0 10 = true := by decide +kernel
theorem strip5_10 : block 74 5404 seed5 gs5 10 10 = true := by decide +kernel
theorem strip5_20 : block 74 5404 seed5 gs5 20 10 = true := by decide +kernel
theorem strip5_30 : block 74 5404 seed5 gs5 30 10 = true := by decide +kernel
theorem strip5_40 : block 74 5404 seed5 gs5 40 10 = true := by decide +kernel
theorem strip5_50 : block 74 5404 seed5 gs5 50 10 = true := by decide +kernel
theorem strip5_60 : block 74 5404 seed5 gs5 60 10 = true := by decide +kernel
theorem strip5_70 : block 74 5404 seed5 gs5 70 10 = true := by decide +kernel
theorem strip5_80 : block 74 5404 seed5 gs5 80 10 = true := by decide +kernel
theorem strip5_90 : block 74 5404 seed5 gs5 90 10 = true := by decide +kernel
theorem strip5_100 : block 74 5404 seed5 gs5 100 10 = true := by decide +kernel
theorem strip5_110 : block 74 5404 seed5 gs5 110 10 = true := by decide +kernel
theorem strip5_120 : block 74 5404 seed5 gs5 120 10 = true := by decide +kernel
theorem strip5_130 : block 74 5404 seed5 gs5 130 10 = true := by decide +kernel
theorem strip5_140 : block 74 5404 seed5 gs5 140 9 = true := by decide +kernel
theorem full5 : Complete 74 5404 seed5 gs5 := by
  intro j hj
  unfold width at hj
  by_cases hh0 : j < 10
  · exact readSpan (i:=j) strip5_0 (by omega) (by omega)
  by_cases hh10 : j < 20
  · exact readSpan (i:=j) strip5_10 (by omega) (by omega)
  by_cases hh20 : j < 30
  · exact readSpan (i:=j) strip5_20 (by omega) (by omega)
  by_cases hh30 : j < 40
  · exact readSpan (i:=j) strip5_30 (by omega) (by omega)
  by_cases hh40 : j < 50
  · exact readSpan (i:=j) strip5_40 (by omega) (by omega)
  by_cases hh50 : j < 60
  · exact readSpan (i:=j) strip5_50 (by omega) (by omega)
  by_cases hh60 : j < 70
  · exact readSpan (i:=j) strip5_60 (by omega) (by omega)
  by_cases hh70 : j < 80
  · exact readSpan (i:=j) strip5_70 (by omega) (by omega)
  by_cases hh80 : j < 90
  · exact readSpan (i:=j) strip5_80 (by omega) (by omega)
  by_cases hh90 : j < 100
  · exact readSpan (i:=j) strip5_90 (by omega) (by omega)
  by_cases hh100 : j < 110
  · exact readSpan (i:=j) strip5_100 (by omega) (by omega)
  by_cases hh110 : j < 120
  · exact readSpan (i:=j) strip5_110 (by omega) (by omega)
  by_cases hh120 : j < 130
  · exact readSpan (i:=j) strip5_120 (by omega) (by omega)
  by_cases hh130 : j < 140
  · exact readSpan (i:=j) strip5_130 (by omega) (by omega)
  exact readSpan (i:=j) strip5_140 (by omega) (by omega)
theorem solve5 {a b x y : G} (r : Roots a b x y 5) : False :=
  excludes (by decide) (by decide) full5 cert5 r
#print axioms solve5

theorem strip7_0 : block 22 463 seed7 gs7 0 45 = true := by decide +kernel
theorem full7 : Complete 22 463 seed7 gs7 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip7_0 (by omega) (by omega)
theorem solve7 {a b x y : G} (r : Roots a b x y 7) : False :=
  excludes (by decide) (by decide) full7 cert7 r
#print axioms solve7

theorem strip11_0 : block 7 49 seed11 gs11 0 15 = true := by decide +kernel
theorem full11 : Complete 7 49 seed11 gs11 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip11_0 (by omega) (by omega)
theorem solve11 {a b x y : G} (r : Roots a b x y 11) : False :=
  excludes (by decide) (by decide) full11 cert11 r
#print axioms solve11

theorem strip13_0 : block 6 27 seed13 gs13 0 13 = true := by decide +kernel
theorem full13 : Complete 6 27 seed13 gs13 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip13_0 (by omega) (by omega)
theorem solve13 {a b x y : G} (r : Roots a b x y 13) : False :=
  excludes (by decide) (by decide) full13 cert13 r
#print axioms solve13

theorem strip17_0 : block 4 12 seed17 gs17 0 9 = true := by decide +kernel
theorem full17 : Complete 4 12 seed17 gs17 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip17_0 (by omega) (by omega)
theorem solve17 {a b x y : G} (r : Roots a b x y 17) : False :=
  excludes (by decide) (by decide) full17 cert17 r
#print axioms solve17

theorem strip19_0 : block 3 9 seed19 gs19 0 7 = true := by decide +kernel
theorem full19 : Complete 3 9 seed19 gs19 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip19_0 (by omega) (by omega)
theorem solve19 {a b x y : G} (r : Roots a b x y 19) : False :=
  excludes (by decide) (by decide) full19 cert19 r
#print axioms solve19

theorem strip23_0 : block 3 6 seed23 gs23 0 7 = true := by decide +kernel
theorem full23 : Complete 3 6 seed23 gs23 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip23_0 (by omega) (by omega)
theorem solve23 {a b x y : G} (r : Roots a b x y 23) : False :=
  excludes (by decide) (by decide) full23 cert23 r
#print axioms solve23

theorem strip29_0 : block 2 4 seed29 gs29 0 5 = true := by decide +kernel
theorem full29 : Complete 2 4 seed29 gs29 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip29_0 (by omega) (by omega)
theorem solve29 {a b x y : G} (r : Roots a b x y 29) : False :=
  excludes (by decide) (by decide) full29 cert29 r
#print axioms solve29

theorem strip31_0 : block 2 3 seed31 gs31 0 5 = true := by decide +kernel
theorem full31 : Complete 2 3 seed31 gs31 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip31_0 (by omega) (by omega)
theorem solve31 {a b x y : G} (r : Roots a b x y 31) : False :=
  excludes (by decide) (by decide) full31 cert31 r
#print axioms solve31

theorem strip37_0 : block 2 3 seed37 gs37 0 5 = true := by decide +kernel
theorem full37 : Complete 2 3 seed37 gs37 := by
  intro j hj
  unfold width at hj
  exact readSpan (i:=j) strip37_0 (by omega) (by omega)
theorem solve37 {a b x y : G} (r : Roots a b x y 37) : False :=
  excludes (by decide) (by decide) full37 cert37 r
#print axioms solve37

theorem small {p : ℕ} {a b x y : G} (r : Roots a b x y p) (hp : Nat.Prime p)
    (lo : 5 ≤ p) (hi : p < 40) : False := by
  have h : ∀ i : Fin 40, Nat.Prime i.val → 5 ≤ i.val →
      i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 ∨ i.val=37 := by decide +kernel
  have h1 : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 := h ⟨p,hi⟩ hp lo
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solve5 r
  · exact solve7 r
  · exact solve11 r
  · exact solve13 r
  · exact solve17 r
  · exact solve19 r
  · exact solve23 r
  · exact solve29 r
  · exact solve31 r
  · exact solve37 r

#print axioms small
end QuartSum
