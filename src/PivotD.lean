/-
SPDX-License-Identifier: Apache-2.0
Reorient the Gaussian square-root construction in SeventeenThreeHigh.
Here a denotes the fifth-power base and b the cubic base.
-/
import PivotLocal
import PairSplit
import PivotArch

noncomputable section

namespace GaussPivot
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open GaussPNSeven (Regular normalize)
open GaussDSharp (localPN_D_unit localPN_D_away_odd localPN_D_short_odd)

lemma two_div_a_or_b {a b c : GaussianInt} {n : ℕ}
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ 5 + b ^ 3 = c ^ n) :
    (2 ∣ gN a ∧ ¬ 2 ∣ gN b) ∨ (2 ∣ gN b ∧ ¬ 2 ∣ gN a) :=
  (GaussPNSeven.two_div_a_or_b (a:=b) (b:=a) hc2 (by rw [add_comm]; exact heqn)).symm

lemma b3_even_im_of_a_even {a b c : GaussianInt} {n : ℕ}
    (ha2 : 2 ∣ gN a) (hc_re : ¬ (2 : ℤ) ∣ (c ^ n).re) (hc_im : (2 : ℤ) ∣ (c ^ n).im)
    (heqn : a ^ 5 + b ^ 3 = c ^ n) :
    ¬ (2 : ℤ) ∣ (b ^ 3).re ∧ (2 : ℤ) ∣ (b ^ 3).im := by
  obtain ⟨q, hq⟩ := one_add_i_dvd_iff.mpr ha2
  have ha5 : (2 : ℤ) ∣ (a ^ 5).re ∧ (2 : ℤ) ∣ (a ^ 5).im := by
    have hfifth : (⟨1, 1⟩ : GaussianInt) ^ 5 = ⟨-4, -4⟩ := by decide
    have h1 : a ^ 5 = ⟨-4, -4⟩ * q ^ 5 := by rw [hq, mul_pow, hfifth]
    rw [h1]
    constructor
    · refine ⟨-2*(q ^ 5).re + 2*(q ^ 5).im, ?_⟩; simp; ring
    · refine ⟨-2*(q ^ 5).re - 2*(q ^ 5).im, ?_⟩; simp; ring
  have hre : (b ^ 3).re = (c ^ n).re - (a ^ 5).re := by
    have := congrArg Zsqrtd.re heqn; simp at this; linarith
  have him : (b ^ 3).im = (c ^ n).im - (a ^ 5).im := by
    have := congrArg Zsqrtd.im heqn; simp at this; linarith
  refine ⟨?_, ?_⟩
  · intro hb; apply hc_re; rw [show (c ^ n).re = (b ^ 3).re + (a ^ 5).re by linarith]
    exact dvd_add hb ha5.1
  · rw [him]; exact dvd_sub hc_im ha5.2

lemma ineq_D {a b c : GaussianInt} {n : ℕ} (hn : 7 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hreg : Regular c n)
    (heqn : a ^ 5 + b ^ 3 = c ^ n)
    (hclose : 10^6 * gN (a ^ 5) ≤ gN (c ^ n))
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ 3) = (r : Qbar) * embG i hi (c ^ n)) :
    rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 3) : ℝ) -
      (d2 n) * log 2 - (19 / 110) * log 3 ≤
      log 2 / 3 + log (gN (c ^ n) : ℝ) / 12 + 1/240 +
        log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Shape.Root, Shape.e] using hi)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ 3)) (show 0 < 2 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 2 by decide)
  let A : Bool → Qbar := fun e => x e + y e
  let B : Bool → Qbar := fun e => x e - y e
  have hne : ∀ e : Bool, A e ≠ 0 ∧ B e ≠ 0 := by
    intro e
    have hdiff : x e ^ 2 - y e ^ 2 ≠ 0 := by
      rw [hx e, hy e, ← map_sub, show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero 5 ha0))
    rw [sq_sub_sq] at hdiff
    exact ⟨left_ne_zero_of_mul hdiff, right_ne_zero_of_mul hdiff⟩
  let H : ℝ := log 2 / 3 + log (gN (c ^ n) : ℝ) / 12 + 1/240
  have hcomp := comparison_PN (ι := Bool) i w A B H (dTargetG b c n) hi2 hw hne ?_
    (sum_dTargetG b c n).fin ?_ ?_
  · rwa [(sum_dTargetG b c n).eq] at hcomp
  · intro e u hu
    have hv : u ^ 3 * (x e - y e) = x e + y e := (eq_div_iff (hne e).2).mp hu
    have hd : b ^ 3 - c ^ n ≠ 0 := by
      rw [show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn]
      exact neg_ne_zero.mpr (pow_ne_zero 5 ha0)
    have hsp := pair_split hw (hiB e) (pow_ne_zero 3 hb0) (pow_ne_zero n hc0) hd
      (hno_neg (iB e) (hiB e)) (hx e) (hy e) hv
    refine ⟨hsp.1, ?_⟩
    rcases hsp.2 with hI | hW | hF
    · left
      intro σ τ hst
      have h1 := hI σ τ hst
      cases e
      · simp only [iB, Bool.false_eq_true, ↓reduceIte, map_neg] at h1
        exact neg_inj.mp h1
      · simpa [iB] using h1
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr hF)
  · intro σ
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hpt (e : Bool) : termInfinity (σ (A e)) (σ (B e)) ≤ H := by
      have hny : ‖σ (y e)‖ ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
        rw [← norm_pow, ← map_pow, hy e, embG_map, embG_complex_norm]
      have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
      simp only [A, B, map_add, map_sub]
      apply close_arch (σ (x e)) (σ (y e)) _ hcp hny
      rw [← map_pow, ← map_pow, hx e, hy e, ← map_sub, ← map_sub,
        show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn, map_neg, map_neg,
        norm_neg, embG_map, embG_complex_norm, Real.sq_sqrt (by positivity)]
      exact_mod_cast hclose
    calc ∑ e : Bool, termInfinity (σ (A e)) (σ (B e))
        ≤ ∑ _e : Bool, H := Finset.sum_le_sum fun e _ => hpt e
      _ = 2 * H := by simp [Finset.sum_const]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hx_emb (e : Bool) : (σ (x e)) ^ 2 = embG (σ (iB e)) (hσiB e) (b ^ 3) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 2 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hy e, embG_map]
    have hpair : (∃ dT dF : ℝ,
        LocalPN p (σ w) (σ (A true)) (σ (B true)) dT ∧
        LocalPN p (σ w) (σ (A false)) (σ (B false)) dF ∧
        2 * dTargetG b c n p ≤ dT + dF) →
        ∃ d : Bool → ℝ, (∀ e, LocalPN p (σ w) (σ (A e)) (σ (B e)) (d e)) ∧
          2 * dTargetG b c n p ≤ ∑ e, d e := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun e => if e then dT else dF, fun e => by cases e <;> simp [hT, hF], ?_⟩
      simp; linarith
    apply hpair
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    · -- p = 2
      rcases hreg with ⟨hc2, hc_re, hc_im⟩ | hc2
      · have hfac_cn : (gN (c ^ n)).factorization p.val = 0 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hc2, mul_zero]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          have hcnJ : JExact ((σ (y e)) ^ 2) 0 0 := by
            rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
          rcases two_div_a_or_b hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, _⟩
          · obtain ⟨hbre, hbim⟩ := b3_even_im_of_a_even ha2 hc_re hc_im heqn
            have hb3J : JExact ((σ (x e)) ^ 2) 0 0 := by
              rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
            have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
                ((5 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((5 * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub,
                  show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn, map_neg]
              exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2).neg
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have hfac_b3 : (gN (b ^ 3)).factorization p.val = 0 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
            have hdT : dTargetG b c n p = -d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_b3]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
            rw [hdT]
            exact (localPN_D_two_a hp2 hσw hk_pos hb3J hcnJ hdiffJ).mono (by linarith only [d2_lb n])
          · have hb3J : JExact ((σ (x e)) ^ 2) ((3 * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((3 * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by decide) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hfac_b3 : (gN (b ^ 3)).factorization p.val = 3 * (gN b).factorization 2 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hdT : dTargetG b c n p = rB * (3 * (gN b).factorization 2 : ℕ) - d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_b3]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
            rw [hdT]
            exact (localPN_D_two_b hp2 hσw hk_pos hb3J hcnJ).mono (by linarith only [d2_lb n])
        exact ⟨dTargetG b c n p, dTargetG b c n p, hconj true, hconj false, by linarith⟩
      · have hb_nd := not_two_dvd_both hbc.symm hc2
        have hb3nd : ¬2 ∣ gN (b^3) := by
          rw [gN_pow]
          exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
        have hk : 1 ≤ (gN c).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
        have hprod : n ≤ n * (gN c).factorization 2 := by nlinarith
        have hfac_cn : (gN (c ^ n)).factorization p.val = n * (gN c).factorization 2 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hfac_b3 : (gN (b ^ 3)).factorization p.val = 0 := by
          rw [hp2, Nat.factorization_eq_zero_of_not_dvd hb3nd]
        have hdT : dTargetG b c n p = rC n * (n * (gN c).factorization 2 : ℕ) - d2 n := by
          unfold dTargetG
          rw [hfac_cn, hfac_b3]
          simp [hp2]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          have hcnJ : JExact ((σ (y e)) ^ 2) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - (3:ℝ)/2) := by
            rw [hy_emb e]
            refine (embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2).mono ?_
            split <;> linarith
          have hb3J : JExact ((σ (x e)) ^ 2) 0 (-1) := by
            rw [hx_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hb3nd
          rw [hdT]
          exact localPN_D_two_c hp2 hσw hn hprod hb3J hcnJ
        exact ⟨dTargetG b c n p, dTargetG b c n p, hconj true, hconj false, by linarith⟩
    · -- p = 3
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha5J := embG_pow_jet (m := 5) hkaJ
        have hb3J := embG_pow_jet (m := 3) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha5J hb3J hcnJ
        rw [← hx_emb e] at hb3J
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_b3 : (gN (b ^ 3)).factorization p.val = 2 * (3 * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetG b c n p =
            2 * rC n * (n * kc : ℕ) + 2 * rB * (3 * kb : ℕ) - (19 / 110) := by
          unfold dTargetG
          rw [hfac_cn, hfac_b3]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rC n * ((n * 0 : ℕ) : ℝ) + 2 * rB * ((3 * 0 : ℕ) : ℝ) - (19 / 110) ≤
                -19 / 110 := by norm_num
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn, map_neg]
                simpa [hka0] using ha5J.val.neg
              have h := localPN_D_unit (by omega) hσw (by simpa [hkb0] using hb3J)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (5 * ka : ℕ) (((5 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha5J; exact ha5J.neg
              have h := localPN_D_away_odd (by omega) hσw (m := 5 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := localPN_D_long_odd (by omega) hσw (k := kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb3J; exact hb3J) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            split_ifs <;> unfold rB <;> linarith
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := localPN_D_short_odd (by omega) hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb3J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          rw [show GaussDSharp.rC n = rC n by rfl] at hloc
          refine hloc.mono ?_
          rw [hdT, hkb0]; unfold rB; norm_num [hp3] <;> linarith
      exact ⟨dTargetG b c n p, dTargetG b c n p, hconj true, hconj false, by linarith⟩
    · -- p >= 5
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, _, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, hkb_sum, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, hkc_sum, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          LocalPN p (σ w) (σ (A e)) (σ (B e)) (2 * rC n * (n * kc : ℕ) + 2 * rB * (3 * kb : ℕ)) := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        simp only [A, B, map_add, map_sub]
        have ha5J := embG_pow_jet (m := 5) hkaJ
        have hb3J := embG_pow_jet (m := 3) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha5J hb3J hcnJ
        rw [← hx_emb e] at hb3J
        rw [← hy_emb e] at hcnJ
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · simp only [hkc0, hkb0, mul_zero, Nat.cast_zero, add_zero]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn, map_neg]
                simpa [hka0] using ha5J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hb3J)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (5 * ka : ℕ) (((5 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 3 - c ^ n = -(a ^ 5) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha5J; exact ha5J.neg
              have h := localPN_D_away_odd hp2 hσw (m := 5 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := localPN_D_long_odd hp2 hσw (k := kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb3J; exact hb3J) (by simpa [hkc0] using hcnJ)
            simpa [hp3] using h
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          simp only [hkb0, mul_zero, Nat.cast_zero, add_zero]
          have hloc := localPN_D_short_odd hp2 hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb3J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          rw [show GaussDSharp.rC n = rC n by rfl] at hloc
          simpa only [hp3, ↓reduceIte, sub_zero] using hloc
      have hT := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      have hF := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨_, _, hT, hF, ?_⟩
      unfold dTargetG
      simp only [hp2, hp3, ↓reduceIte, sub_zero]
      rw [gN_pow, gN_pow, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          ← hkc_sum, ← hkb_sum]
      push_cast; ring_nf; exact le_rfl

#print axioms ineq_D
end GaussPivot
end
