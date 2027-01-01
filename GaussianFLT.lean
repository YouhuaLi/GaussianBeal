import HeleniusEndToEnd

/-! # Fermat's last theorem over the Gaussian integers

The Gaussian Beal classification treats primitive triples of nonunits.
A norm gap and parity exclude a unit in any of the three positions.
-/

set_option autoImplicit false

namespace GaussianFLT
open GaussianBeal

/-- The first three factors already give a gap larger than the change
in squared length caused by adding a unit. -/
private lemma power_gap {A B n : ℕ} (hA : 0 < A) (hAB : A < B) (hn : 3 ≤ n) :
    A ^ n + 2 * A ^ (n - 1) + 1 < B ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + k - 1 = 2 + k by omega, pow_add, pow_add, pow_add]
  calc
    _ < (A + 1) ^ 3 * A ^ k := by
      have hpos : 0 < A ^ k := pow_pos hA _
      nlinarith only [hpos, Nat.zero_le (A * A ^ k), mul_pos (pow_pos hA 2) hpos]
    _ ≤ B ^ 3 * B ^ k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hAB 3) (Nat.pow_le_pow_left hAB.le k)

/-- If u + v is a unit and N(u) ≤ t², then N(v) ≤ N(u) + 2t + 1. -/
private lemma unit_bound {u v : G} {t : ℕ} (h : N (u + v) = 1) (ht : N u ≤ t ^ 2) :
    N v ≤ N u + 2 * t + 1 := by
  have hs : N (star (u + v)) = 1 := by
    apply Int.ofNat_inj.mp
    rw [← h, N_cast, N_cast, Zsqrtd.re_star, Zsqrtd.im_star, neg_sq]
  have hm : (N (u * star (u + v)) : ℤ) ≤ (t : ℤ) ^ 2 := by
    rw [N_mul, hs, mul_one]
    exact_mod_cast ht
  have lower := (coord_bound _ t hm (by positivity)).1.1
  have identity : (N v : ℤ) + 2 * (u * star (u + v)).re = N u + (N (u + v) : ℤ) := by
    simp only [N_cast, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star,
      Zsqrtd.re_add, Zsqrtd.im_add]
    ring
  omega

private lemma norm_le {u v : G} {A B n : ℕ} (hn : 3 ≤ n) (hA : 0 < A)
    (hu : N u = A ^ n) (hv : N v = B ^ n) (h : N (u + v) = 1) : B ≤ A := by
  by_contra! hAB
  have ht : N u ≤ (A ^ (n - 1)) ^ 2 := by
    rw [hu, ← pow_mul]
    exact Nat.pow_le_pow_right hA (by omega)
  have bound := unit_bound h ht
  rw [hu, hv] at bound
  exact (power_gap hA hAB hn).not_ge bound

/-- The terms may be signed, so this covers both a sum and a difference. -/
private lemma no_unit_sum {u v : G} {A B n : ℕ} (hn : 3 ≤ n)
    (hA : 0 < A) (hB : 0 < B) (hu : N u = A ^ n) (hv : N v = B ^ n) :
    ¬ IsUnit (u + v) := by
  intro hunit
  have h : N (u + v) = 1 := Zsqrtd.norm_eq_one_iff.mpr hunit
  have eq := le_antisymm (norm_le hn hB hv hu (by rwa [add_comm])) (norm_le hn hA hu hv h)
  have parity := parity_add u v
  rw [h, hu, hv, eq] at parity
  omega

/-- Mathlib's formulation, including all nonzero triples and composite exponents. -/
theorem fermatLastTheoremWith (n : ℕ) (hn : 3 ≤ n) : FermatLastTheoremWith GaussianInt n := by
  let _ : NormalizedGCDMonoid GaussianInt := Classical.choice inferInstance
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hgcd he
  have pa := Nat.pos_of_ne_zero (Spectral.norm_ne ha)
  have pb := Nat.pos_of_ne_zero (Spectral.norm_ne hb)
  have pc := Nat.pos_of_ne_zero (Spectral.norm_ne hc)
  have na : ¬ IsUnit a := by
    intro h
    apply no_unit_sum hn pc pb (N_pow c n) (show N (-(b ^ n)) = N b ^ n by rw [N_neg, N_pow])
    rw [← he, add_neg_cancel_right]
    exact h.pow n
  have nb : ¬ IsUnit b := by
    intro h
    apply no_unit_sum hn pc pa (N_pow c n) (show N (-(a ^ n)) = N a ^ n by rw [N_neg, N_pow])
    rw [← he, add_comm (a ^ n), add_neg_cancel_right]
    exact h.pow n
  have nc : ¬ IsUnit c := by
    intro h
    apply no_unit_sum hn pa pb (N_pow a n) (N_pow b n)
    rw [he]
    exact h.pow n
  have primitive : ¬ ∃ p : G, Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
    rintro ⟨p, hp, ha', hb', hc'⟩
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [← hgcd, Finset.dvd_gcd_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, id_eq]
    rintro x (rfl | rfl | rfl) <;> assumption
  have cases := (Conjectures.GaussianBeal.HeleniusUnique a b c n n n).mp
    ⟨⟨ha, na⟩, ⟨hb, nb⟩, ⟨hc, nc⟩, hn, hn, hn, he, primitive⟩
  rcases cases with ⟨h3, _, h4, _⟩ | ⟨h3, _, h4, _⟩ | ⟨h3, _, h4, _⟩ <;> omega

end GaussianFLT

/-- Every Gaussian integer solution of the Fermat equation with n ≥ 3 has a zero term. -/
theorem Gaussian_FermatLastTheorem (x y z : GaussianInt) (n : ℕ) (hn : 3 ≤ n)
    (h : x ^ n + y ^ n = z ^ n) : x = 0 ∨ y = 0 ∨ z = 0 := by
  by_contra! hne
  exact GaussianFLT.fermatLastTheoremWith n hn x y z hne.1 hne.2.1 hne.2.2 h

/-- Clearing a common denominator gives the result over ℚ(i). -/
theorem GaussianFLT.fractionField (n : ℕ) (hn : 3 ≤ n) :
    FermatLastTheoremWith (FractionRing GaussianInt) n := by
  classical
  intro x y z hx hy hz he
  let f := algebraMap GaussianInt (FractionRing GaussianInt)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors GaussianInt) {x, y, z}
  have hd0 : f d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  have clear (w : FractionRing GaussianInt) (hw : w ≠ 0) (hm : w ∈ ({x, y, z} : Finset _)) :
      ∃ a : GaussianInt, a ≠ 0 ∧ f a = f d * w := by
    obtain ⟨a, ha⟩ := hd w hm
    rw [Algebra.smul_def] at ha
    refine ⟨a, ?_, ha⟩
    rintro rfl
    exact mul_ne_zero hd0 hw (ha.symm.trans (map_zero f))
  obtain ⟨a, ha, ea⟩ := clear x hx (by simp)
  obtain ⟨b, hb, eb⟩ := clear y hy (by simp)
  obtain ⟨c, hc, ec⟩ := clear z hz (by simp)
  apply GaussianFLT.fermatLastTheoremWith n hn a b c ha hb hc
  apply IsFractionRing.injective GaussianInt (FractionRing GaussianInt)
  change f (a ^ n + b ^ n) = f (c ^ n)
  rw [map_add, map_pow, map_pow, map_pow, ea, eb, ec, mul_pow, mul_pow, mul_pow, ← mul_add, he]

#print axioms Gaussian_FermatLastTheorem
#print axioms GaussianFLT.fractionField
