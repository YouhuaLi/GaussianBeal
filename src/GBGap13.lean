import GBSharper
import GBStripData

namespace GaussCloser
open GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
variable {a b c : GaussianInt}

/-- There is no solution at exponent 13 with strictly dominant fifth power.
    The original lower height cutoff and the quantitative gap are unnecessary. -/
theorem thirteen_left (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs)
    (hc : 2 ≤ c.norm.natAbs) (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re)
    (gt : c.norm.natAbs^13 < b.norm.natAbs^5) :
    a^3 + b^5 ≠ c^13 := by
  intro eq
  have w := windows (n:=13) le_rfl ⟨6,by decide⟩ ha hb hc ab ac bc eq
  obtain ⟨x,y,rfl,hy,et⟩ := repr_sector sec
  have ht := hc
  rw [et] at ht w gt
  unfold Windows at w
  have v : b.norm.natAbs < (Thirteen.radius (norm x y) + 1)^2 ∧
      Thirteen.gate 13 (norm x y) = true ∧ norm x y ^ 13 < 2^108 := by
    by_cases he : 2 ∣ norm x y
    · rw [if_pos he] at w
      obtain ⟨_,sb,ct⟩ := w.resolve_left (fun h => gt.not_ge h.1)
      rw [Thirteen.radius,if_pos he,Thirteen.gate,if_pos he,Bool.and_eq_true]
      exact ⟨lt_of_le_of_lt sb (by decide +kernel),⟨decide_eq_true ht,decide_eq_true ct⟩,
        ct.trans (by decide +kernel)⟩
    · rw [if_neg he] at w
      obtain ⟨_,sb,ct⟩ := w.resolve_left (fun h => gt.not_ge h.1)
      rw [Thirteen.radius,if_neg he,Thirteen.gate,if_neg he,Bool.and_eq_true]
      exact ⟨lt_of_le_of_lt sb (by decide +kernel),⟨decide_eq_true ht,decide_eq_true ct⟩,ct⟩
  obtain ⟨bound,ok,lim⟩ := v
  have hx : x ≤ 17 := by
    by_contra! big
    have lt : 324 ≤ norm x y := le_trans (Nat.mul_le_mul big big) (Nat.le_add_right _ _)
    exact lim.not_ge ((by decide +kernel : 2^108 ≤ 324^13).trans (Nat.pow_le_pow_left lt 13))
  have mem : (13,x,y) ∈ Thirteen.targets :=
    inside (ns:=[13]) (gate:=Thirteen.gate) (by simp) hx hy ok
  exact Thirteen.exclude mem bound hc bc eq

#print axioms thirteen_left
end GaussCloser
