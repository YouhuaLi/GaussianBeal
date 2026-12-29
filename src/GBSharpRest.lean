/-
For prime n ≥ 17 the entire side N(b)^5 ≤ N(c)^n is impossible.
The auxiliary finite sieve has no assumptions about the solution in its box.
-/
import GBTail
import GBSmallFifth

namespace GaussCloser
open GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

variable {a b c : GaussianInt} {n : ℕ}

private theorem narrow {x y : ℕ} (hn : 17 ≤ n)
    (ok : SmallFifth.gate n (norm x y) = true) : x ≤ 15 := by
  by_contra! big
  have ht : 256 ≤ norm x y := le_trans (Nat.mul_le_mul big big) (Nat.le_add_right _ _)
  have le : 256^17 ≤ norm x y ^ n := (Nat.pow_le_pow_left ht 17).trans
    (Nat.pow_le_pow_right (by omega) hn)
  unfold SmallFifth.gate at ok
  rw [Bool.and_eq_true] at ok
  have h := ok.2
  split at h
  · have hh : norm x y ^ n < 2^124 := of_decide_eq_true h
    exact hh.not_ge ((by decide +kernel : 2^124 ≤ 256^17).trans le)
  · have hh : (norm x y ^ n)^4 < 2^531 := of_decide_eq_true h
    exact hh.not_ge ((by decide +kernel : 2^531 ≤ (256^17)^4).trans (Nat.pow_le_pow_left le 4))

theorem small_impossible (hp : n.Prime) (hn : 17 ≤ n) (hi : n < 107)
    (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re)
    (bound : b.norm.natAbs < (SmallFifth.radius c.norm.natAbs + 1)^2)
    (ok : SmallFifth.gate n c.norm.natAbs = true) :
    a ^ 3 + b ^ 5 ≠ c ^ n := by
  obtain ⟨x,y,rfl,hy,et⟩ := repr_sector sec
  rw [et] at bound ok
  have mem : (n,x,y) ∈ SmallFifth.targets :=
    inside (ns:=SmallFifth.exponents) (gate:=SmallFifth.gate)
      (by simp [SmallFifth.exponents,hi,hn,hp]) (narrow hn ok) hy ok
  exact SmallFifth.exclude mem bound hc bc

def LargeSide (S T n : ℕ) : Prop :=
  n < 107 ∧ T^n < S^5 ∧
  (if 2 ∣ T then S ≤ 33554431 ∧ T^n < 2^106
    else S ≤ 98253127 ∧ T^n < 2^108)

theorem remaining (hp : n.Prime) (hn : 17 ≤ n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) (eq : a ^ 3 + b ^ 5 = c ^ n) :
    LargeSide b.norm.natAbs c.norm.natAbs n := by
  have hi : n < 107 := lt_of_not_ge (fun h => upper_sector hp h ha hb hc ab ac bc sec eq)
  have w := windows (by omega) (hp.odd_of_ne_two (by omega)) ha hb hc ab ac bc eq
  unfold Windows at w
  unfold LargeSide
  refine ⟨hi,?_⟩
  by_cases he : 2 ∣ c.norm.natAbs
  · rw [if_pos he] at w ⊢
    rcases w with ⟨_,sb,ct⟩|done
    · exfalso
      refine small_impossible hp hn hi hc bc sec ?_ ?_ eq
      · rw [SmallFifth.radius,if_pos he]
        exact lt_of_le_of_lt sb (by decide +kernel)
      · rw [SmallFifth.gate,if_pos he,Bool.and_eq_true]
        exact ⟨decide_eq_true hc,decide_eq_true ct⟩
    · exact done
  · rw [if_neg he] at w ⊢
    rcases w with ⟨_,sb,ct⟩|done
    · exfalso
      refine small_impossible hp hn hi hc bc sec ?_ ?_ eq
      · rw [SmallFifth.radius,if_neg he]
        exact lt_of_le_of_lt sb (by decide +kernel)
      · rw [SmallFifth.gate,if_neg he,Bool.and_eq_true]
        exact ⟨decide_eq_true hc,decide_eq_true ct⟩
    · exact done

#print axioms small_impossible
#print axioms remaining
end GaussCloser
