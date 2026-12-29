import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/- Necessary tests for Gaussian perfect powers. Zero residues are allowed.
   Each test reduces the base before exponentiation. -/
namespace GBCrowdResidues

def evalAt {p : ℕ} (e : ZMod p) (w : GaussianInt) : ZMod p :=
  (w.re : ZMod p) + (w.im : ZMod p)*e

def test {p : ℕ} (k : ℕ) (t : ZMod p) : Prop :=
  t = 0 ∨ t^((p-1)/k) = 1

instance {p k : ℕ} {t : ZMod p} : Decidable (test k t) := by
  unfold test
  infer_instance

def both (p k : ℕ) (e : ZMod p) (b c : GaussianInt) (q r : ℕ) : Prop :=
  test k ((evalAt e c)^r - (evalAt e b)^q) ∧
  test k ((evalAt (-e) c)^r - (evalAt (-e) b)^q)

instance {p k : ℕ} {e : ZMod p} {b c : GaussianInt} {q r : ℕ} :
    Decidable (both p k e b c q r) := by
  unfold both
  infer_instance

theorem check_root {p k : ℕ} (hp : p.Prime) (dk : k ∣ p-1)
    {e : ZMod p} (root : e*e = -1) (a : GaussianInt) : test k (evalAt e (a^k)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f : GaussianInt →+* ZMod p := Zsqrtd.lift (d := -1) ⟨e, by simpa using root⟩
  change f (a^k) = 0 ∨ (f (a^k))^((p-1)/k) = 1
  rw [map_pow]
  by_cases v : f a = 0
  · have hk : 0 < k := Nat.pos_of_dvd_of_pos dk (by have := hp.two_le; omega)
    exact .inl (by rw [v, zero_pow hk.ne'])
  right
  rw [←pow_mul, Nat.mul_div_cancel' dk]
  exact ZMod.pow_card_sub_one_eq_one v

theorem sieve {a b c : GaussianInt} {p k q r : ℕ} {e : ZMod p}
    (hp : p.Prime) (dk : k ∣ p-1) (root : e*e = -1) (eq : a^k+b^q=c^r) :
    both p k e b c q r := by
  have one (u : ZMod p) (h : u*u = -1) : test k ((evalAt u c)^r - (evalAt u b)^q) := by
    let f : GaussianInt →+* ZMod p := Zsqrtd.lift (d := -1) ⟨u, by simpa using h⟩
    change test k ((f c)^r - (f b)^q)
    rw [←map_pow, ←map_pow, ←map_sub, ←eq, add_sub_cancel_right]
    exact check_root hp dk h a
  exact ⟨one e root,one (-e) (by rw [neg_mul_neg,root])⟩

variable {a b c : GaussianInt} {q r : ℕ}

theorem test_3_13 (eq : a^3+b^q=c^r) : both 13 3 5 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_37 (eq : a^3+b^q=c^r) : both 37 3 6 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_61 (eq : a^3+b^q=c^r) : both 61 3 11 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_73 (eq : a^3+b^q=c^r) : both 73 3 27 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_97 (eq : a^3+b^q=c^r) : both 97 3 22 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_109 (eq : a^3+b^q=c^r) : both 109 3 33 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_157 (eq : a^3+b^q=c^r) : both 157 3 28 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_3_181 (eq : a^3+b^q=c^r) : both 181 3 19 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_4_5 (eq : a^4+b^q=c^r) : both 5 4 2 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_4_13 (eq : a^4+b^q=c^r) : both 13 4 5 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_4_17 (eq : a^4+b^q=c^r) : both 17 4 4 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_4_29 (eq : a^4+b^q=c^r) : both 29 4 12 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_5_41 (eq : a^5+b^q=c^r) : both 41 5 9 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_5_61 (eq : a^5+b^q=c^r) : both 61 5 11 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_5_101 (eq : a^5+b^q=c^r) : both 101 5 10 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_7_29 (eq : a^7+b^q=c^r) : both 29 7 12 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_7_113 (eq : a^7+b^q=c^r) : both 113 7 15 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_11_89 (eq : a^11+b^q=c^r) : both 89 11 34 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_13_53 (eq : a^13+b^q=c^r) : both 53 13 23 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_17_137 (eq : a^17+b^q=c^r) : both 137 17 37 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem test_19_229 (eq : a^19+b^q=c^r) : both 229 19 107 b c q r :=
  sieve (by norm_num) (by decide +kernel) (by decide +kernel) eq

theorem cube_tests (eq : a^3+b^q=c^r) :
    both 13 3 5 b c q r ∧ both 37 3 6 b c q r ∧ both 61 3 11 b c q r :=
  ⟨test_3_13 eq, test_3_37 eq, test_3_61 eq⟩

theorem cube_norm (eq : a^3+b^q=c^r) :
    (c^r-b^q).norm.natAbs = a.norm.natAbs^3 := by
  have hn : (a^3).norm = a.norm^3 := map_pow (Zsqrtd.normMonoidHom (d := -1)) a 3
  rw [←eq, add_sub_cancel_right, hn, Int.natAbs_pow]

end GBCrowdResidues
