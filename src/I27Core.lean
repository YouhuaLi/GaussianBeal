import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Gaussian Beal problem. Heights throughout are *squared* complex moduli. -/
namespace GB355
open Zsqrtd
set_option autoImplicit false
set_option maxRecDepth 12000

abbrev G := GaussianInt
def N (z : G) : ℕ := z.norm.natAbs

theorem N_cast (z : G) : (N z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  unfold N
  rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg z), norm_def]
  ring

@[simp] theorem N_neg (a : G) : N (-a) = N a := by simp [N]
@[simp] theorem N_mul (a b : G) : N (a*b) = N a * N b := by
  simp [N, Int.natAbs_mul]
@[simp] theorem N_pow (a : G) (k : ℕ) : N (a^k) = N a ^ k := by
  have h : (a^k).norm = a.norm^k := map_pow (normMonoidHom (d := -1)) a k
  simp only [N, h, Int.natAbs_pow]

theorem nontrivial_iff (z : G) : 2 ≤ N z ↔ z ≠ 0 ∧ ¬IsUnit z := by
  have hz : N z = 0 ↔ z = 0 := by simp [N, GaussianInt.norm_eq_zero]
  have hu : N z = 1 ↔ IsUnit z := norm_eq_one_iff
  rw [Ne, ← hz, ← hu]
  omega

def left : G := ⟨-2,1⟩
def right : G := ⟨-2,-1⟩
def ram : G := ⟨1,1⟩

def Pair (a b : G) : Prop := (a = left ∧ b = right) ∨ (a = right ∧ b = left)

structure Solution (a b c : G) (x y z : ℕ) : Prop where
  ha : 2 ≤ N a
  hb : 2 ≤ N b
  hc : 2 ≤ N c
  hx : 3 ≤ x
  hy : 3 ≤ y
  hz : 3 ≤ z
  ab : IsCoprime a b
  ac : IsCoprime a c
  bc : IsCoprime b c
  eqn : a^x + b^y = c^z

/-- The three possible positions for the fourth power. Moving a cube negates its base.
    The two orders of the cube bases also account for complex conjugation. -/
def Helenius (a b c : G) (x y z : ℕ) : Prop :=
  (x = 3 ∧ y = 3 ∧ z = 4 ∧ Pair a b ∧ N c = 2) ∨
  (x = 3 ∧ z = 3 ∧ y = 4 ∧ Pair (-a) c ∧ N b = 2) ∨
  (y = 3 ∧ z = 3 ∧ x = 4 ∧ Pair (-b) c ∧ N a = 2)

def Uniqueness : Prop :=
  ∀ a b c : G, ∀ x y z : ℕ, Solution a b c x y z → Helenius a b c x y z

theorem example_solution : Solution left right ram 3 3 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, by decide⟩
  · exact ⟨⟨0,2⟩, ⟨-2,-1⟩, by decide⟩
  · exact ⟨⟨0,1⟩, ⟨2,0⟩, by decide⟩
  · exact ⟨⟨0,1⟩, ⟨1,1⟩, by decide⟩

theorem coord_bound (a : G) (m : ℤ) (h : (N a : ℤ) ≤ m^2) (hm : 0 ≤ m) :
    (-m ≤ a.re ∧ a.re ≤ m) ∧ (-m ≤ a.im ∧ a.im ≤ m) := by
  rw [N_cast] at h
  constructor
  · exact abs_le.mp (le_trans (sq_le_sq.mp (show a.re ^ 2 ≤ m ^ 2 by
      linarith [sq_nonneg a.im])) (le_of_eq (abs_of_nonneg hm)))
  · exact abs_le.mp (le_trans (sq_le_sq.mp (show a.im ^ 2 ≤ m ^ 2 by
      linarith [sq_nonneg a.re])) (le_of_eq (abs_of_nonneg hm)))

theorem norm_two {a : G} (h : N a = 2) :
    (a = ram ∨ a = -ram ∨ a = (⟨1,-1⟩ : G) ∨ a = (⟨-1,1⟩ : G)) ∧
    a^4 = -4 := by
  obtain ⟨⟨r,s⟩,⟨t,u⟩⟩ := coord_bound a 2 (by omega) (by decide)
  rcases a with ⟨a,b⟩
  change -2 ≤ a at r
  change a ≤ 2 at s
  change -2 ≤ b at t
  change b ≤ 2 at u
  revert h
  interval_cases a <;> interval_cases b <;> decide

end GB355
