/-
The complete prime tail. No assumption on the powered heights, the sector,
a sieve externally computed by a solver, or a crowd task remains.
-/
import GBSharpRest
import GBWide

namespace GaussCloser
open GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
variable {a b c : GaussianInt} {n : ℕ}

theorem large_impossible (hp : n.Prime) (hn : 17 ≤ n)
    (hc : 2 ≤ c.norm.natAbs) (bc : IsCoprime b c)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re)
    (w : LargeSide b.norm.natAbs c.norm.natAbs n) :
    a ^ 3 + b ^ 5 ≠ c ^ n := by
  obtain ⟨x,y,rfl,hy,et⟩ := repr_sector sec
  have ht := hc
  rw [et] at w ht
  obtain ⟨hi,_,bounds⟩ := w
  have aux : b.norm.natAbs < (Wide.radius (norm x y) + 1)^2 ∧
      Wide.gate n (norm x y) = true ∧ norm x y ^ n < 2^108 := by
    by_cases he : 2 ∣ norm x y
    · rw [if_pos he] at bounds
      obtain ⟨sb,ct⟩ := bounds
      rw [Wide.radius,if_pos he]
      exact ⟨lt_of_le_of_lt sb (by decide +kernel),by
        rw [Wide.gate,if_pos he,Bool.and_eq_true]
        exact ⟨decide_eq_true ht,decide_eq_true ct⟩,
        ct.trans (by decide +kernel)⟩
    · rw [if_neg he] at bounds
      obtain ⟨sb,ct⟩ := bounds
      rw [Wide.radius,if_neg he]
      exact ⟨lt_of_le_of_lt sb (by decide +kernel),by
        rw [Wide.gate,if_neg he,Bool.and_eq_true]
        exact ⟨decide_eq_true ht,decide_eq_true ct⟩,ct⟩
  obtain ⟨bound,ok,lim⟩ := aux
  have hx : x ≤ 9 := by
    by_contra! big
    have lt : 100 ≤ norm x y := le_trans (Nat.mul_le_mul big big) (Nat.le_add_right _ _)
    have le : 100^17 ≤ norm x y ^ n := (Nat.pow_le_pow_left lt 17).trans
      (Nat.pow_le_pow_right (by omega) hn)
    exact lim.not_ge ((by decide +kernel : 2^108 ≤ 100^17).trans le)
  have mem : (n,x,y) ∈ Wide.targets :=
    inside (ns:=Wide.exponents) (gate:=Wide.gate)
      (by simp [Wide.exponents,hi,hn,hp]) hx hy ok
  exact Wide.exclude mem bound hc bc

theorem prime_sector (hp : n.Prime) (hn : 17 ≤ n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    a ^ 3 + b ^ 5 ≠ c ^ n :=
  fun eq => large_impossible hp hn hc bc sec (remaining hp hn ha hb hc ab ac bc sec eq) eq

/-- The entire prime tail, without the normalization to a sector. -/
theorem prime_tail (hp : n.Prime) (hn : 17 ≤ n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c) :
    a ^ 3 + b ^ 5 ≠ c ^ n := by
  intro eq
  have s : GaussianBeal.Solution a b c 3 5 n :=
    ⟨ha,hb,hc,by decide,by decide,by omega,ab,ac,bc,eq⟩
  obtain ⟨_,_,_,h,sec⟩ := GaussianBeal.Crowd.sectorFifth s
  exact prime_sector hp hn h.ha h.hb h.hc h.ab h.ac h.bc sec h.eqn

#print axioms large_impossible
#print axioms prime_sector
#print axioms prime_tail
end GaussCloser
