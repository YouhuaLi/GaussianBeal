import OddColumns
import LongRows

/-! Usable reductions for routes J and K. No bound on the input heights,
no unproved condition on the integer equation, and no dependence on tasks D–L. -/
namespace GaussianBealOdd
open SeventeenThreeHighMaster

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem free {n : ℕ} (hn : 3 ≤ n) (odd : Odd n) : GaussDSharp.Free 5 n := by
  intro a b c ha hb hc ab ac bc eq
  exact area_of_fifth hn odd ha hb hc ab ac bc eq

variable {a b c : GaussianInt} {n : ℕ}

theorem window (hn : 7 ≤ n) (odd : Odd n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^n) :
    b.norm.natAbs ≤ 177101353 ∧ c.norm.natAbs^n < 2^133 ∧ n < 133 :=
  GaussCross.allFifth a b c n hn ha hb hc ab ac bc he (free (by omega) odd)

theorem boxes7
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^7) :
    (b.norm.natAbs ≤ 1825676 ∧ c.norm.natAbs ≤ 524287) ∨
    (c.norm.natAbs^7 < b.norm.natAbs^5 ∧ b.norm.natAbs ≤ 177101353 ∧
      c.norm.natAbs ≤ 215045) :=
  GaussCross.cross7 a b c ha hb hc ab ac bc he (free (by decide) (by decide))

theorem boxes11
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^11) (lo : 2^90 < max (b.norm.natAbs^5) (c.norm.natAbs^11)) :
    (b.norm.natAbs ≤ 32767 ∧ c.norm.natAbs ≤ 1237) ∨
      (2^8 * c.norm.natAbs^11 < b.norm.natAbs^5 ∧
       b.norm.natAbs ≤ 134217727 ∧ c.norm.natAbs ≤ 1403) := by
  have f : GaussDSharp.Free 5 11 := free (by decide) (by decide)
  rcases GaussPivot.boxes11 a b c ha hb hc ab ac bc he f lo with p|⟨g,_⟩
  · exact .inl p
  have l : gN c^11 ≤ gN b^5 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^8)).trans g.le
  exact .inr ⟨g,GaussCross.cross11 a b c ha hb hc ab ac bc he f l⟩

theorem boxes13
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^13) (lo : 2^90 < max (b.norm.natAbs^5) (c.norm.natAbs^13)) :
    (b.norm.natAbs ≤ 10809 ∧ c.norm.natAbs ≤ 242) ∨
      (2^10 * c.norm.natAbs^13 < b.norm.natAbs^5 ∧
       b.norm.natAbs ≤ 134217727 ∧ c.norm.natAbs ≤ 436) := by
  have f : GaussDSharp.Free 5 13 := free (by decide) (by decide)
  rcases GaussPivot.boxes13 a b c ha hb hc ab ac bc he f lo with p|⟨g,_⟩
  · exact .inl p
  have l : gN c^13 ≤ gN b^5 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^10)).trans g.le
  exact .inr ⟨g,GaussCross.cross13 a b c ha hb hc ab ac bc he f l⟩

theorem bound_right {t r u k : ℕ} (ht : 2 ≤ t) (hr : u ≤ r)
    (hi : t^r < 2^133) (edge : 2^133 ≤ (k+1)^u) : t ≤ k := by
  by_contra! bad
  exact hi.not_ge (edge.trans ((Nat.pow_le_pow_left bad u).trans
    (Nat.pow_le_pow_right (by omega) hr)))

theorem small17 (hr : 17 ≤ n) (odd : Odd n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^n) :
    b.norm.natAbs ≤ 177101353 ∧ c.norm.natAbs ≤ 226 ∧ n < 133 := by
  obtain ⟨u,v,w⟩ := window (by omega) odd ha hb hc ab ac bc he
  exact ⟨u,bound_right hc hr v (by decide +kernel),w⟩

theorem small19 (hr : 19 ≤ n) (odd : Odd n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^n) :
    b.norm.natAbs ≤ 177101353 ∧ c.norm.natAbs ≤ 127 ∧ n < 133 := by
  obtain ⟨u,v,w⟩ := window (by omega) odd ha hb hc ab ac bc he
  exact ⟨u,bound_right hc hr v (by decide +kernel),w⟩

theorem small23 (hr : 23 ≤ n) (odd : Odd n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^n) :
    b.norm.natAbs ≤ 177101353 ∧ c.norm.natAbs ≤ 55 ∧ n < 133 := by
  obtain ⟨u,v,w⟩ := window (by omega) odd ha hb hc ab ac bc he
  exact ⟨u,bound_right hc hr v (by decide +kernel),w⟩

#print axioms window
#print axioms boxes7
#print axioms boxes11
#print axioms boxes13
#print axioms small17
#print axioms small19
#print axioms small23
end GaussianBealOdd
