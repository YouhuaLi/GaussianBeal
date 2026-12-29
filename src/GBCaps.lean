import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace GBCrowdBounds
open Zsqrtd

theorem bound_lt {t n m k : ℕ} (good : k^n < m) (bad : m ≤ (k+1)^n) :
    t^n < m ↔ t ≤ k := by
  constructor
  · intro h
    by_contra! high
    exact (not_lt_of_ge (bad.trans (Nat.pow_le_pow_left high n))) h
  · intro small
    exact lt_of_le_of_lt (Nat.pow_le_pow_left small n) good

theorem bound_le {t n m k : ℕ} (good : k^n ≤ m) (bad : m < (k+1)^n) :
    t^n ≤ m ↔ t ≤ k := by
  constructor
  · intro h
    by_contra! high
    exact (not_lt_of_ge h) (lt_of_lt_of_le bad (Nat.pow_le_pow_left high n))
  · intro small
    exact le_trans (Nat.pow_le_pow_left small n) good

theorem coordinates (z : GaussianInt) {M K : ℕ}
    (h : z.norm.natAbs ≤ M) (hi : M < (K+1)^2) :
    z.re.natAbs ≤ K ∧ z.im.natAbs ≤ K := by
  have hn : (z.norm.natAbs : ℤ) = z.re^2 + z.im^2 := by
    rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg z), norm_def]
    ring
  have sum : z.re.natAbs^2 + z.im.natAbs^2 ≤ M := by
    have H : (z.norm.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h
    rw [hn] at H
    have hsq (i : ℤ) : (i.natAbs : ℤ)^2 = i^2 := by rw [Int.natCast_natAbs, sq_abs]
    rw [←hsq z.re, ←hsq z.im] at H
    exact_mod_cast H
  constructor <;> by_contra! high
  · exact (not_lt_of_ge (Nat.pow_le_pow_left high 2)) (lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) sum) hi)
  · exact (not_lt_of_ge (Nat.pow_le_pow_left high 2)) (lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ _) sum) hi)

theorem exponentBound {T r m : ℕ} (hT : 2 ≤ T) (h : T^r < 2^m) : r < m :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hT r).trans_lt h)

theorem lt_4_202 (T : ℕ) : T^4 < 2^202 ↔ T ≤ 1592262918131443 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_7_194 (T : ℕ) : T^7 < 2^194 ↔ T ≤ 220207095 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_11_194 (T : ℕ) : T^11 < 2^194 ↔ T ≤ 203739 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_13_194 (T : ℕ) : T^13 < 2^194 ↔ T ≤ 31066 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_17_194 (T : ℕ) : T^17 < 2^194 ↔ T ≤ 2724 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_19_194 (T : ℕ) : T^19 < 2^194 ↔ T ≤ 1184 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_23_194 (T : ℕ) : T^23 < 2^194 ↔ T ≤ 346 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_17_133 (T : ℕ) : T^17 < 2^133 ↔ T ≤ 226 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_19_133 (T : ℕ) : T^19 < 2^133 ↔ T ≤ 127 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem lt_23_133 (T : ℕ) : T^23 < 2^133 ↔ T ≤ 55 :=
  bound_lt (by decide +kernel) (by decide +kernel)

theorem le_5_85 (T : ℕ) : T^5 ≤ 2^85 ↔ T ≤ 131072 :=
  bound_le (by decide +kernel) (by decide +kernel)

theorem le_7_85 (T : ℕ) : T^7 ≤ 2^85 ↔ T ≤ 4522 :=
  bound_le (by decide +kernel) (by decide +kernel)

theorem le_5_90 (T : ℕ) : T^5 ≤ 2^90 ↔ T ≤ 262144 :=
  bound_le (by decide +kernel) (by decide +kernel)

theorem le_11_90 (T : ℕ) : T^11 ≤ 2^90 ↔ T ≤ 290 :=
  bound_le (by decide +kernel) (by decide +kernel)

theorem le_13_90 (T : ℕ) : T^13 ≤ 2^90 ↔ T ≤ 121 :=
  bound_le (by decide +kernel) (by decide +kernel)

theorem four_tail {T r : ℕ} (lo : 2 ≤ T) (hr : 23 ≤ r) (hi : T^r < 2^194) :
    T ≤ 346 ∧ r < 194 :=
  ⟨(lt_23_194 T).mp ((Nat.pow_le_pow_right (by omega : 0 < T) hr).trans_lt hi),
   exponentBound lo hi⟩

theorem five_tail {T r : ℕ} (lo : 2 ≤ T) (hr : 23 ≤ r) (hi : T^r < 2^133) :
    T ≤ 55 ∧ r < 133 :=
  ⟨(lt_23_133 T).mp ((Nat.pow_le_pow_right (by omega : 0 < T) hr).trans_lt hi),
   exponentBound lo hi⟩

theorem coord_55 {z : GaussianInt} (h : z.norm.natAbs ≤ 55) :
    z.re.natAbs ≤ 7 ∧ z.im.natAbs ≤ 7 :=
  coordinates z h (by decide +kernel)

theorem coord_121 {z : GaussianInt} (h : z.norm.natAbs ≤ 121) :
    z.re.natAbs ≤ 11 ∧ z.im.natAbs ≤ 11 :=
  coordinates z h (by decide +kernel)

theorem coord_127 {z : GaussianInt} (h : z.norm.natAbs ≤ 127) :
    z.re.natAbs ≤ 11 ∧ z.im.natAbs ≤ 11 :=
  coordinates z h (by decide +kernel)

theorem coord_226 {z : GaussianInt} (h : z.norm.natAbs ≤ 226) :
    z.re.natAbs ≤ 15 ∧ z.im.natAbs ≤ 15 :=
  coordinates z h (by decide +kernel)

theorem coord_242 {z : GaussianInt} (h : z.norm.natAbs ≤ 242) :
    z.re.natAbs ≤ 15 ∧ z.im.natAbs ≤ 15 :=
  coordinates z h (by decide +kernel)

theorem coord_290 {z : GaussianInt} (h : z.norm.natAbs ≤ 290) :
    z.re.natAbs ≤ 17 ∧ z.im.natAbs ≤ 17 :=
  coordinates z h (by decide +kernel)

theorem coord_346 {z : GaussianInt} (h : z.norm.natAbs ≤ 346) :
    z.re.natAbs ≤ 18 ∧ z.im.natAbs ≤ 18 :=
  coordinates z h (by decide +kernel)

theorem coord_436 {z : GaussianInt} (h : z.norm.natAbs ≤ 436) :
    z.re.natAbs ≤ 20 ∧ z.im.natAbs ≤ 20 :=
  coordinates z h (by decide +kernel)

theorem coord_1184 {z : GaussianInt} (h : z.norm.natAbs ≤ 1184) :
    z.re.natAbs ≤ 34 ∧ z.im.natAbs ≤ 34 :=
  coordinates z h (by decide +kernel)

theorem coord_1237 {z : GaussianInt} (h : z.norm.natAbs ≤ 1237) :
    z.re.natAbs ≤ 35 ∧ z.im.natAbs ≤ 35 :=
  coordinates z h (by decide +kernel)

theorem coord_1403 {z : GaussianInt} (h : z.norm.natAbs ≤ 1403) :
    z.re.natAbs ≤ 37 ∧ z.im.natAbs ≤ 37 :=
  coordinates z h (by decide +kernel)

theorem coord_2724 {z : GaussianInt} (h : z.norm.natAbs ≤ 2724) :
    z.re.natAbs ≤ 52 ∧ z.im.natAbs ≤ 52 :=
  coordinates z h (by decide +kernel)

theorem coord_4522 {z : GaussianInt} (h : z.norm.natAbs ≤ 4522) :
    z.re.natAbs ≤ 67 ∧ z.im.natAbs ≤ 67 :=
  coordinates z h (by decide +kernel)

theorem coord_10809 {z : GaussianInt} (h : z.norm.natAbs ≤ 10809) :
    z.re.natAbs ≤ 103 ∧ z.im.natAbs ≤ 103 :=
  coordinates z h (by decide +kernel)

theorem coord_31066 {z : GaussianInt} (h : z.norm.natAbs ≤ 31066) :
    z.re.natAbs ≤ 176 ∧ z.im.natAbs ≤ 176 :=
  coordinates z h (by decide +kernel)

theorem coord_31238 {z : GaussianInt} (h : z.norm.natAbs ≤ 31238) :
    z.re.natAbs ≤ 176 ∧ z.im.natAbs ≤ 176 :=
  coordinates z h (by decide +kernel)

theorem coord_32767 {z : GaussianInt} (h : z.norm.natAbs ≤ 32767) :
    z.re.natAbs ≤ 181 ∧ z.im.natAbs ≤ 181 :=
  coordinates z h (by decide +kernel)

theorem coord_131072 {z : GaussianInt} (h : z.norm.natAbs ≤ 131072) :
    z.re.natAbs ≤ 362 ∧ z.im.natAbs ≤ 362 :=
  coordinates z h (by decide +kernel)

theorem coord_203739 {z : GaussianInt} (h : z.norm.natAbs ≤ 203739) :
    z.re.natAbs ≤ 451 ∧ z.im.natAbs ≤ 451 :=
  coordinates z h (by decide +kernel)

theorem coord_215045 {z : GaussianInt} (h : z.norm.natAbs ≤ 215045) :
    z.re.natAbs ≤ 463 ∧ z.im.natAbs ≤ 463 :=
  coordinates z h (by decide +kernel)

theorem coord_262144 {z : GaussianInt} (h : z.norm.natAbs ≤ 262144) :
    z.re.natAbs ≤ 512 ∧ z.im.natAbs ≤ 512 :=
  coordinates z h (by decide +kernel)

theorem coord_524287 {z : GaussianInt} (h : z.norm.natAbs ≤ 524287) :
    z.re.natAbs ≤ 724 ∧ z.im.natAbs ≤ 724 :=
  coordinates z h (by decide +kernel)

theorem coord_1825676 {z : GaussianInt} (h : z.norm.natAbs ≤ 1825676) :
    z.re.natAbs ≤ 1351 ∧ z.im.natAbs ≤ 1351 :=
  coordinates z h (by decide +kernel)

theorem coord_134217727 {z : GaussianInt} (h : z.norm.natAbs ≤ 134217727) :
    z.re.natAbs ≤ 11585 ∧ z.im.natAbs ≤ 11585 :=
  coordinates z h (by decide +kernel)

theorem coord_177101353 {z : GaussianInt} (h : z.norm.natAbs ≤ 177101353) :
    z.re.natAbs ≤ 13307 ∧ z.im.natAbs ≤ 13307 :=
  coordinates z h (by decide +kernel)

theorem coord_220207095 {z : GaussianInt} (h : z.norm.natAbs ≤ 220207095) :
    z.re.natAbs ≤ 14839 ∧ z.im.natAbs ≤ 14839 :=
  coordinates z h (by decide +kernel)

theorem coord_1592262918131443 {z : GaussianInt} (h : z.norm.natAbs ≤ 1592262918131443) :
    z.re.natAbs ≤ 39903169 ∧ z.im.natAbs ≤ 39903169 :=
  coordinates z h (by decide +kernel)

end GBCrowdBounds
