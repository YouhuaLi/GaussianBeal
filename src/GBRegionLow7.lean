import GBLow7A
import GBLow7B
import GBLow7C
import GBLow7D
import GBLow7E
import GBLow7F
import GBLow7G
import GBLow7H
import GBLow7I
import GBLow7J
import GBLow7K
import GBLow7L
import GBLow7M
import GBLow7N
import GBLow7O

namespace GBCrowdBits.Low7
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2000

theorem region {a b c : GaussianInt}
    (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (upper : max (b.norm.natAbs^5) (c.norm.natAbs^7) ≤ 2^85)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    a^3 + b^5 ≠ c^7 := by
  obtain ⟨bb0,cc0⟩ := max_le_iff.mp upper
  have bb : b.norm.natAbs ≤ 131072 := by
    by_contra! h
    exact (by decide +kernel : 2^85 < 131073^5).not_ge ((Nat.pow_le_pow_left h 5).trans bb0)
  have cc : c.norm.natAbs ≤ 4522 := by
    by_contra! h
    exact (by decide +kernel : 2^85 < 4523^7).not_ge ((Nat.pow_le_pow_left h 7).trans cc0)
  have base := hc
  obtain ⟨x,y,rfl,hy,eq⟩ := repr_sector sec
  have xsmall : x ≤ 67 := by
    have h := (GBCrowdBounds.coordinates (gauss x y) cc (by decide : 4522 < (67+1)^2)).1
    simpa [gauss] using h
  rw [eq] at base cc
  have sb : b.norm.natAbs < (362+1)^2 :=
    lt_of_le_of_lt bb (by decide +kernel : 131072 < (362+1)^2)
  by_cases h300 : norm x y ≤ 300
  · have ok : Low7A.gate 7 (norm x y) = true := decide_eq_true ⟨base,h300⟩
    have mem : (7,x,y) ∈ Low7A.targets := inside (ns:=Low7A.exponents) (gate:=Low7A.gate)
      (by simp [Low7A.exponents]) xsmall hy ok
    exact Low7A.exclude mem sb hc bc
  by_cases h600 : norm x y ≤ 600
  · have ok : Low7B.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h300,h600⟩
    have mem : (7,x,y) ∈ Low7B.targets := inside (ns:=Low7B.exponents) (gate:=Low7B.gate)
      (by simp [Low7B.exponents]) xsmall hy ok
    exact Low7B.exclude mem sb hc bc
  by_cases h900 : norm x y ≤ 900
  · have ok : Low7C.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h600,h900⟩
    have mem : (7,x,y) ∈ Low7C.targets := inside (ns:=Low7C.exponents) (gate:=Low7C.gate)
      (by simp [Low7C.exponents]) xsmall hy ok
    exact Low7C.exclude mem sb hc bc
  by_cases h1200 : norm x y ≤ 1200
  · have ok : Low7D.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h900,h1200⟩
    have mem : (7,x,y) ∈ Low7D.targets := inside (ns:=Low7D.exponents) (gate:=Low7D.gate)
      (by simp [Low7D.exponents]) xsmall hy ok
    exact Low7D.exclude mem sb hc bc
  by_cases h1500 : norm x y ≤ 1500
  · have ok : Low7E.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h1200,h1500⟩
    have mem : (7,x,y) ∈ Low7E.targets := inside (ns:=Low7E.exponents) (gate:=Low7E.gate)
      (by simp [Low7E.exponents]) xsmall hy ok
    exact Low7E.exclude mem sb hc bc
  by_cases h1800 : norm x y ≤ 1800
  · have ok : Low7F.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h1500,h1800⟩
    have mem : (7,x,y) ∈ Low7F.targets := inside (ns:=Low7F.exponents) (gate:=Low7F.gate)
      (by simp [Low7F.exponents]) xsmall hy ok
    exact Low7F.exclude mem sb hc bc
  by_cases h2100 : norm x y ≤ 2100
  · have ok : Low7G.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h1800,h2100⟩
    have mem : (7,x,y) ∈ Low7G.targets := inside (ns:=Low7G.exponents) (gate:=Low7G.gate)
      (by simp [Low7G.exponents]) xsmall hy ok
    exact Low7G.exclude mem sb hc bc
  by_cases h2400 : norm x y ≤ 2400
  · have ok : Low7H.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h2100,h2400⟩
    have mem : (7,x,y) ∈ Low7H.targets := inside (ns:=Low7H.exponents) (gate:=Low7H.gate)
      (by simp [Low7H.exponents]) xsmall hy ok
    exact Low7H.exclude mem sb hc bc
  by_cases h2700 : norm x y ≤ 2700
  · have ok : Low7I.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h2400,h2700⟩
    have mem : (7,x,y) ∈ Low7I.targets := inside (ns:=Low7I.exponents) (gate:=Low7I.gate)
      (by simp [Low7I.exponents]) xsmall hy ok
    exact Low7I.exclude mem sb hc bc
  by_cases h3000 : norm x y ≤ 3000
  · have ok : Low7J.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h2700,h3000⟩
    have mem : (7,x,y) ∈ Low7J.targets := inside (ns:=Low7J.exponents) (gate:=Low7J.gate)
      (by simp [Low7J.exponents]) xsmall hy ok
    exact Low7J.exclude mem sb hc bc
  by_cases h3300 : norm x y ≤ 3300
  · have ok : Low7K.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h3000,h3300⟩
    have mem : (7,x,y) ∈ Low7K.targets := inside (ns:=Low7K.exponents) (gate:=Low7K.gate)
      (by simp [Low7K.exponents]) xsmall hy ok
    exact Low7K.exclude mem sb hc bc
  by_cases h3600 : norm x y ≤ 3600
  · have ok : Low7L.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h3300,h3600⟩
    have mem : (7,x,y) ∈ Low7L.targets := inside (ns:=Low7L.exponents) (gate:=Low7L.gate)
      (by simp [Low7L.exponents]) xsmall hy ok
    exact Low7L.exclude mem sb hc bc
  by_cases h3900 : norm x y ≤ 3900
  · have ok : Low7M.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h3600,h3900⟩
    have mem : (7,x,y) ∈ Low7M.targets := inside (ns:=Low7M.exponents) (gate:=Low7M.gate)
      (by simp [Low7M.exponents]) xsmall hy ok
    exact Low7M.exclude mem sb hc bc
  by_cases h4200 : norm x y ≤ 4200
  · have ok : Low7N.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h3900,h4200⟩
    have mem : (7,x,y) ∈ Low7N.targets := inside (ns:=Low7N.exponents) (gate:=Low7N.gate)
      (by simp [Low7N.exponents]) xsmall hy ok
    exact Low7N.exclude mem sb hc bc
  · have ok : Low7O.gate 7 (norm x y) = true := decide_eq_true ⟨Nat.lt_of_not_le h4200,cc⟩
    have mem : (7,x,y) ∈ Low7O.targets := inside (ns:=Low7O.exponents) (gate:=Low7O.gate)
      (by simp [Low7O.exponents]) xsmall hy ok
    exact Low7O.exclude mem sb hc bc

#print axioms region
end GBCrowdBits.Low7
