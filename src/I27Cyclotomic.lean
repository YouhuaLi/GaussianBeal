import I27Core
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-! The cyclotomic cover for two cubes. We use the explicit free quadratic
    algebra over ℤ[i] with ω² = -1 - ω. The arguments about orders quantify
    over all functions satisfying the local valuation laws used below. -/
namespace GB355.Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000

abbrev R := QuadraticAlgebra G (-1) (-1)
abbrev ι : G →+* R := algebraMap G R
def w : R := QuadraticAlgebra.omega
def rho : R := 1 + 2*w

theorem w_rel : w^2 + w + 1 = 0 := by
  rw [sq, show w*w = -1 + -1*w by
    simpa only [w,map_neg, map_one] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := G) (a := -1) (b := -1))]
  ring

theorem rho_sq : rho^2 = -3 := by
  unfold rho
  linear_combination 4*w_rel

theorem inj : Function.Injective ι := QuadraticAlgebra.algebraMap_injective

theorem three_ne : (3:R) ≠ 0 := by
  simp

theorem rho_ne : rho ≠ 0 := by
  intro h
  have := rho_sq
  simp [h] at this

def X (a b : G) : R := ι a + ι b
def Y (a b : G) : R := w*(ι a + w*ι b)
def Z (a b : G) : R := w^2*(ι a + w^2*ι b)

theorem sum_zero (a b : G) : X a b + Y a b + Z a b = 0 := by
  unfold X Y Z
  linear_combination (ι a + (w^2-w+1)*ι b)*w_rel

theorem prod_cubes (a b : G) : X a b * Y a b * Z a b = ι (a^3+b^3) := by
  have hw : w^3 = 1 := by linear_combination (w-1)*w_rel
  have huv : (ι a + w*ι b)*(ι a + w^2*ι b) = (ι a)^2 - ι a*ι b + (ι b)^2 := by
    linear_combination (ι a * ι b)*w_rel + (ι b)^2*hw
  unfold X Y Z
  rw [show ∀ s u v : R, s * (w*u) * (w^2*v) = w^3*s*(u*v) by intros; ring,
    hw,huv,map_add,map_pow,map_pow]
  ring

/-- The two rows (1,1), (ω,ω²) have determinant -ρ. -/
theorem bezout {a b : G} (h : IsCoprime a b) :
    ∃ u v : R, u*X a b + v*Y a b = rho := by
  obtain ⟨r,s,hrs⟩ := h.map ι
  refine ⟨-w^2*r+w*s, r-s, ?_⟩
  unfold X Y rho
  linear_combination (1+2*w)*hrs - (r*ι a+s*ι b)*w_rel

/-- An additive order on nonzero elements, unramified at ρ in the sense
    ord(ρ) ≤ 1. The value at 0 is never used. The last law expresses
    closure of the elements of order at least n (and 0) under linear combinations. -/
structure Place where
  ord : R → ℕ
  mul : ∀ x y, x*y ≠ 0 → ord (x*y) = ord x + ord y
  simple : ord rho ≤ 1
  lin : ∀ {x y : R} {n : ℕ}, (x = 0 ∨ n ≤ ord x) → (y = 0 ∨ n ≤ ord y) →
    ∀ u v : R, u*x + v*y ≠ 0 → n ≤ ord (u*x + v*y)

namespace Place
variable (P : Place)

theorem ord_one : P.ord 1 = 0 := by
  have h := P.mul 1 1 (by simp)
  rw [one_mul] at h
  omega

theorem ord_pow (x : R) (k : ℕ) (hk : x^k ≠ 0) : P.ord (x^k) = k*P.ord x := by
  induction k with
  | zero => simp [P.ord_one]
  | succ n ih =>
    rw [pow_succ] at hk ⊢
    rw [P.mul _ _ hk, ih (left_ne_zero_of_mul hk), Nat.succ_mul]

theorem ord_three : P.ord 3 = 2 * P.ord rho := by
  have h : (-1:R)*(-1) ≠ 0 := by simp
  have h1 := P.mul _ _ h
  simp [P.ord_one] at h1
  have hp := P.ord_pow rho 2 (by rw [rho_sq]; exact neg_ne_zero.mpr three_ne)
  rw [rho_sq, ← neg_one_mul, P.mul _ _ (by simp)] at hp
  omega

theorem ramified {c : G} (hr : P.ord rho = 1) (hc : ι c ≠ 0) (h : 0 < P.ord (ι c)) :
    2 ≤ P.ord (ι c) := by
  have h3 : P.ord 3 = 2 := by rw [P.ord_three,hr]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : Prime (3:G) := by
    simpa using (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr (by decide)
  rcases hp.irreducible.isCoprime_or_dvd c with hcop | ⟨d, hd⟩
  · obtain ⟨u,v,he⟩ := hcop.map ι
    have ht : ι 3 = 3 := map_ofNat ι 3
    rw [ht] at he
    have hh := P.lin (x:=3) (y:=ι c) (n:=1) (.inr (by omega)) (.inr h) u v
      (by rw [he]; exact one_ne_zero)
    rw [he,P.ord_one] at hh
    omega
  · rw [hd,map_mul,show ι 3 = 3 from map_ofNat ι 3] at hc ⊢
    rw [P.mul _ _ hc,h3]
    omega
end Place

end GB355.Cyclo
