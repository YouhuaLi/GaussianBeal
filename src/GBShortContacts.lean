/-
SPDX-License-Identifier: Apache-2.0
Adapted from the local and global estimates in CGandGameEngineLearner/goldbach-proofs,
Conjectures.GaussianBeal.SeventeenThreeHigh. The active chart at 3 remains
available when a prime of b occurs just once: 5/2 > 3/2.
-/
import SharpLimits
import FasterLocal

noncomputable section

namespace GaussDCloser
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open GaussPNSeven (Regular two_div_a_or_b b5_even_im_of_a_even normalize)


/- On the odd right side of a³ + b⁵ = cⁿ for n ≥ 7, use the improved
   two-adic unit estimate for a and the exact cost at derivative -1/4
   when the valuation of b is one. The three-adic estimates in the
   quartic proof also apply here. Separate contacts at n ≥ 11 and n ≥ 13. -/
open GaussDSharp (rB rC localPN_D_unit localPN_D_away_odd localPN_D_short_odd
  chart_three_two Free Estimate free_right)
def dTargetG (b c : GaussianInt) (n : ℕ) (p : Nat.Primes) : ℝ :=
  rC n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ 5)).factorization p.val : ℝ) -
    (if p.val = 2 then (0.141) else 0) -
    (if p.val = 3 then 0.093 else 0)
lemma sum_dTargetG (b c : GaussianInt) (n : ℕ) :
    HasPrimeSum (dTargetG b c n)
      (rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 5) : ℝ) -
        ((0.141)) * log 2 - (0.093) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rC n)).add
    ((HasPrimeSum.factorization (gN (b ^ 5))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul ((0.141)))).sub
    (HasPrimeSum.three.const_mul (0.093))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]
open OrderTriple.Column in
/-- A long chart at the exact threshold supplied by a fourth power. -/
private lemma baseL4 : 11/9*0.196 ≤ income (fee false) (1/2) 2 1 := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=2),cut_eval (z:=18/5),cut_eval (z:=4)]
      <;> norm_num [log_midPN,log_endPN]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  linarith only [fee_long,h4,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma bid_long4 {p : Nat.Primes} {c : ℝ} (hc : 2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1)
      (0.196 + (c - 2) * 0.141736) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    baseL4 Neighbours.baseL2 (c - 2) (by linarith)
  simpa only [show 2 + (c - 2) = c by ring,show 1 + (c - 2) = c - 1 by ring] using h

private lemma bid_short3 {p : Nat.Primes} {c : ℝ} (hc : 3/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (0.249024 + (c - 3/2) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS3 Neighbours.baseS2 (c - 3/2) (by linarith)
  simpa only [show (3:ℝ)/2 + (c - 3/2) = c by ring,
    show (1:ℝ)/2 + (c - 3/2) = c - 1 by ring] using h

private lemma bid_short5 {p : Nat.Primes} {c : ℝ} (hc : 5/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (0.628922 + (c - 5/2) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS5 Neighbours.baseS2 (c - 5/2) (by linarith)
  simpa only [show (5:ℝ)/2 + (c - 5/2) = c by ring,
    show (3:ℝ)/2 + (c - 5/2) = c - 1 by ring] using h

private lemma tighter_short {p : Nat.Primes} (hp2 : p.val ≠ 2) (hp : p.val = 3)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC n * m - (if p.val = 3 then 0.093 else 0)) := by
  have hm : 7 ≤ m := hn.trans hmn
  have he13 : 13 ≤ n → (13:ℝ) ≤ m := fun h => by exact_mod_cast h.trans hmn
  have he11 : 11 ≤ n → (11:ℝ) ≤ m := fun h => by exact_mod_cast h.trans hmn
  have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m : ℝ) / 2) := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x) ^ 2) m ((m : ℝ) - 1) := by
    rw [div_pow]; simpa only [sub_zero] using hy.div_loss (hx.mono (by norm_num))
  have hr : JExact (y / x) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (y / x) / (1 - y / x)) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (y / x)) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (1 - y / x) 0 (0 - 1) :=
      (JExact.one.sub_of_lt hr.bound (by linarith)).mono (le_min (by norm_num) (by linarith))
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - 1) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    rw [hz, show (x + y) / (x - y) - 1 = 2 * (y / x) / (1 - y / x) by
      have h1ne : 1 - y / x ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
      field_simp [hb.ne, hvx.ne, h1ne]; ring]
    exact h2r
  have hp3 : p.val = 3 := hp
  · have hch := Neighbours.chart_three hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch
    by_cases hh : 11 ≤ n
    · have hm11 := he11 hh
      have hbid := bid_short5 (p:=p) (c := (m : ℝ) / 2 - 3 / 2) (by linarith)
      refine hch.net (by linarith) (by linarith) hbid ?_
      simp only [hp3, ↓reduceIte]
      unfold rC
      split_ifs with hi
      · linarith [he13 hi]
      · linarith
    · have hbid := bid_short3 (p:=p) (c := (m : ℝ) / 2 - 3 / 2) (by linarith)
      refine hch.net (by linarith) (by linarith) hbid ?_
      simp only [hp3, ↓reduceIte, rC,hh,show ¬13≤n by omega]
      linarith

private lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) (5 * k : ℕ) (((5 * k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (5 * k : ℕ) - (if p.val = 3 ∧ k = 1 then 0.093 else 0)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) = 5 * k := by push_cast; ring
  have hvx : VExact p.val x ((5 * k : ℝ) / 2) := by
    rw [h5k] at hx; simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) (5 * (k : ℝ)) (5 * (k : ℝ) - 1) := by
    rw [h5k] at hx; rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [hp3, and_self, ↓reduceIte]
      have hch := chart_three_two hw hp3 (b := false) hzb (by norm_num)
      rw [show OrderTriple.contact3 false (5 * ((1:ℕ) : ℝ) / 2) = 2 by
            norm_num [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      exact hch.net (by norm_num) (by norm_num)
        (bid_long4 (p:=p) (c:=2) le_rfl) (by unfold rB; norm_num)
    · simp only [hk1, and_false, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false (5 * (k : ℝ) / 2) = 5 * (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long9_rate (p := p) (c := 5 * (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by rw [h5k]; unfold rB; linarith)
  · simp only [hp3, false_and, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := 5 * (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by rw [h5k]; unfold rB; linarith)

private lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) ((5 * k : ℕ) / 2 : ℝ) ((5 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (5 * k : ℕ) - 0.141) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) / 2 = 5 * (k : ℝ) / 2 := by push_cast; ring
  rw [h5k] at hx
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x (5 * (k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2 : JExact ((x / y) ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) (5 * (k : ℝ) / 4) (5 * (k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) (5 * (k : ℝ) / 4 + 1) (5 * (k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + 5 * (k : ℝ) / 4 = 5 * (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; split <;> linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 (5 * (k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) (5 * (k : ℝ) / 4 + 1) (5 * (k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) (5 * (k : ℝ) / 4 - D - 1) :=
      le_min (by dsimp [D]; split <;> linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 + 1 = 2 * (x / y) / (x / y - 1) := by
    rw [hz]; field_simp [hb.ne, hvy.ne]; ring
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    have hD1 : D = 3 / 2 := by simp [D, hnotE]
    rw [hD1] at hfrac
    have hzu : JExact (z ^ 3) 0 (-1 / 4) := by
      have h1 := JExact.one.neg.add_of_lt hfrac.bound (by norm_num)
      rw [show -1 + 2 * (x / y) / (x / y - 1) = z ^ 3 by linear_combination -hzeq] at h1
      exact h1.mono (by norm_num)
    have hnet := GaussCross.cross_two hw hp hzu (by norm_num)
    obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := hnet
    exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by norm_num [rB, GaussCross.two, GaussCross.w2, GaussCross.r2, GaussCross.f2, GaussCross.j2]) h4⟩
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    let meff : ℝ := 5 * (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 5 / 2 ≤ meff := by
      dsimp [meff, D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; split <;> linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    have h5kN : ((5 * k : ℕ) : ℝ) = 5 * k := by push_cast; ring
    rw [h5kN]; unfold rB; dsimp [meff, D]; split_ifs <;> linarith

lemma ineq_D {a b c : GaussianInt} {n : ℕ} (hn : 7 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hreg : Regular c n) (oddC : ¬2 ∣ gN c)
    (heqn : a ^ 3 + b ^ 5 = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ 5) = (r : Qbar) * embG i hi (c ^ n)) :
    rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 5) : ℝ) -
      ((0.141)) * log 2 - (0.093) * log 3 ≤
      log 2 / 2 + log (Real.sqrt (gN (b ^ 5) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6 +
        log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Shape.Root, Shape.e] using hi)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ 5)) (show 0 < 2 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 2 by decide)
  let A : Bool → Qbar := fun e => x e + y e
  let B : Bool → Qbar := fun e => x e - y e
  have hne : ∀ e : Bool, A e ≠ 0 ∧ B e ≠ 0 := by
    intro e
    have hdiff : x e ^ 2 - y e ^ 2 ≠ 0 := by
      rw [hx e, hy e, ← map_sub, show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero 3 ha0))
    rw [sq_sub_sq] at hdiff
    exact ⟨left_ne_zero_of_mul hdiff, right_ne_zero_of_mul hdiff⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (gN (b ^ 5) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6
  have hcomp := comparison_PN (ι := Bool) i w A B H (dTargetG b c n) hi2 hw hne ?_
    (sum_dTargetG b c n).fin ?_ ?_
  · rwa [(sum_dTargetG b c n).eq] at hcomp
  · intro e u hu
    have hv : u ^ 3 * (x e - y e) = x e + y e := (eq_div_iff (hne e).2).mp hu
    have hsp := d_split_gauss hw (hiB e) ha0 hb0 hc0 heqn (hno_neg (iB e) (hiB e)) (hx e) (hy e) hv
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
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (gN (b ^ 5) : ℝ) := by
        rw [← norm_pow, ← map_pow, hx e, embG_map, embG_complex_norm]
      have hny : ‖σ (y e)‖ ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
        rw [← norm_pow, ← map_pow, hy e, embG_map, embG_complex_norm]
      have hpos : 0 < ‖σ (x e)‖ ^ 2 + ‖σ (y e)‖ ^ 2 := by
        rw [hnx, hny]
        have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
        positivity
      have hle := termInfinity_parall (σ (x e)) (σ (y e)) hpos
      simp only [A, B, map_add, map_sub]
      rw [hnx, hny] at hle
      exact hle
    calc ∑ e : Bool, termInfinity (σ (A e)) (σ (B e))
        ≤ ∑ _e : Bool, H := Finset.sum_le_sum fun e _ => hpt e
      _ = 2 * H := by simp [Finset.sum_const]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hx_emb (e : Bool) : (σ (x e)) ^ 2 = embG (σ (iB e)) (hσiB e) (b ^ 5) := by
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
          · obtain ⟨hbre, hbim⟩ := b5_even_im_of_a_even ha2 hc_re hc_im heqn
            have hb5J : JExact ((σ (x e)) ^ 2) 0 0 := by
              rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
            have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
                ((3 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((3 * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub,
                  show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
              exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2).neg
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have hfac_b5 : (gN (b ^ 5)).factorization p.val = 0 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
            have hdT : dTargetG b c n p = -(0.141) := by
              unfold dTargetG
              rw [hfac_cn, hfac_b5]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
            rw [hdT]
            exact (GaussQuarticCross.localPN_D_two_a hp2 hσw hk_pos hb5J hcnJ hdiffJ).mono (by norm_num)
          · have hb5J : JExact ((σ (x e)) ^ 2) ((5 * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((5 * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by decide) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hfac_b5 : (gN (b ^ 5)).factorization p.val = 5 * (gN b).factorization 2 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hdT : dTargetG b c n p = rB * (5 * (gN b).factorization 2 : ℕ) - (0.141) := by
              unfold dTargetG
              rw [hfac_cn, hfac_b5]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
            rw [hdT]
            exact (localPN_D_two_b hp2 hσw hk_pos hb5J hcnJ).mono (by norm_num)
        exact ⟨dTargetG b c n p, dTargetG b c n p, hconj true, hconj false, by linarith⟩
      · exact (oddC hc2).elim
    · -- p = 3
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := 5) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_b5 : (gN (b ^ 5)).factorization p.val = 2 * (5 * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetG b c n p =
            2 * rC n * (n * kc : ℕ) + 2 * rB * (5 * kb : ℕ) - (0.093) := by
          unfold dTargetG
          rw [hfac_cn, hfac_b5]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rC n * ((n * 0 : ℕ) : ℝ) + 2 * rB * ((5 * 0 : ℕ) : ℝ) - (0.093) ≤
                -9 / 110 := by norm_num
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := GaussQuarticCross.localPN_D_unit (by omega) hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := GaussQuarticCross.localPN_D_away_odd (by omega) hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := localPN_D_long_odd (by omega) hσw (k := kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            split_ifs <;> unfold rB <;> linarith
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := tighter_short (by omega) hp3 hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          refine hloc.mono ?_
          rw [hdT, hkb0]
          norm_num [hp3]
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
          LocalPN p (σ w) (σ (A e)) (σ (B e)) (2 * rC n * (n * kc : ℕ) + 2 * rB * (5 * kb : ℕ)) := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        simp only [A, B, map_add, map_sub]
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := 5) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · simp only [hkc0, hkb0, mul_zero, Nat.cast_zero, add_zero]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ 5 - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd hp2 hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := localPN_D_long_odd hp2 hσw (k := kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            simpa [hp3] using h
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          simp only [hkb0, mul_zero, Nat.cast_zero, add_zero]
          have hloc := localPN_D_short_odd hp2 hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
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

theorem measured (a b c : GaussianInt) (n : ℕ) (hn : 7 ≤ n)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ 5 = c ^ n) (hf : Free 5 n) (oddC : ¬2 ∣ gN c) :
    Estimate rB (rC n) ((0.141)) (0.093) (↑(gN b ^ 5 : ℕ)) (↑(gN c ^ n : ℕ)) := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    normalize heqn
  rw [← hbN, ← hcN]
  have hab'' := hab' hab
  have hac'' := hac' hac
  have hbc'' := hbc' hbc
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have ha0 : a' ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b' ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c' ≠ 0 := gN_pos_iff.mp (by omega)
  have hline := hf a' b' c' ha' hb' hc' hab'' hac'' hbc'' heqn'
  have h := ineq_D hn ha0 hb0 hc0 hab'' hac'' hbc'' hreg (by rwa [hcN]) heqn' (free_right heqn' hline)
  unfold Estimate
  rw [gN_pow, gN_pow] at h
  exact h

#print axioms measured


end GaussDCloser
end
