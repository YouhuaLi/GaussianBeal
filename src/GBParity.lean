import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

namespace GBCrowdParity
open Zsqrtd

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

def ram : G := ⟨1,1⟩

private theorem sq_parity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem even_ram {a : G} (ha : N a % 2 = 0) : ram ∣ a := by
  have he := N_cast a
  have h1 := sq_parity a.re
  have h2 := sq_parity a.im
  refine ⟨⟨(a.re+a.im)/2,(a.im-a.re)/2⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [ram] <;> omega

theorem parity_add (a b : G) :
    N (a+b) % 2 = (N a + N b) % 2 := by
  have ht : (N (a+b) : ℤ) = N a + (N b : ℤ) + 2*(a.re*b.re + a.im*b.im) := by
    rw [N_cast,N_cast,N_cast,re_add,im_add]
    ring
  omega


theorem norm_even (z : G) : 2 ∣ N z ↔ ram ∣ z := by
  constructor
  · exact fun d => even_ram (Nat.dvd_iff_mod_eq_zero.mp d)
  · rintro ⟨w,rfl⟩
    rw [N_mul,show N ram=2 by decide]
    exact dvd_mul_right _ _

theorem at_most_one {a b : G} (cop : IsCoprime a b) (h : 2 ∣ N a) : ¬ 2 ∣ N b := by
  intro g
  exact ((nontrivial_iff _).mp (by decide : 2 ≤ N ram)).2
    (cop.isUnit_of_dvd' ((norm_even _).mp h) ((norm_even _).mp g))

theorem parity_of_sum {a b c : G} {p q r : ℕ} (e : a^p+b^q=c^r) :
    2 ∣ N a ∨ 2 ∣ N b ∨ 2 ∣ N c := by
  by_contra! h
  have odd {u : ℕ} (f : ¬ 2 ∣ u) (n : ℕ) : (u^n) % 2 = 1 := by
    rw [Nat.pow_mod,show u % 2 = 1 by omega,one_pow]
    decide
  have par := parity_add (a^p) (b^q)
  rw [e,N_pow,N_pow,N_pow] at par
  have ha := odd h.1 p
  have hb := odd h.2.1 q
  have hc := odd h.2.2 r
  omega

theorem exactly_one {a b c : GaussianInt} {p q r : ℕ}
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (e : a^p+b^q=c^r) :
    (2 ∣ N a ∧ ¬ 2 ∣ N b ∧ ¬ 2 ∣ N c) ∨
    (2 ∣ N b ∧ ¬ 2 ∣ N a ∧ ¬ 2 ∣ N c) ∨
    (2 ∣ N c ∧ ¬ 2 ∣ N a ∧ ¬ 2 ∣ N b) := by
  rcases parity_of_sum e with d|d|d
  · exact .inl ⟨d,at_most_one ab d,at_most_one ac d⟩
  · exact .inr (.inl ⟨d,at_most_one ab.symm d,at_most_one bc d⟩)
  exact .inr (.inr ⟨d,at_most_one ac.symm d,at_most_one bc.symm d⟩)

theorem klein {a b c : GaussianInt} (e : a^3+b^4=c^5) :
    (2 ∣ N a → ram^3 ∣ c^5-b^4) ∧
    (2 ∣ N b → ram^4 ∣ c^5-a^3) ∧
    (2 ∣ N c → ram^5 ∣ a^3+b^4) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [←e,add_sub_cancel_right]
    exact pow_dvd_pow_of_dvd ((norm_even _).mp h) 3
  · rw [←e,add_sub_cancel_left]
    exact pow_dvd_pow_of_dvd ((norm_even _).mp h) 4
  · rw [e]
    exact pow_dvd_pow_of_dvd ((norm_even _).mp h) 5

end GBCrowdParity
