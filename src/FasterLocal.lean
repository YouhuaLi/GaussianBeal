/-
SPDX-License-Identifier: Apache-2.0
Quartic specialization of the local and global arguments in
CGandGameEngineLearner/goldbach-proofs, Conjectures.GaussianBeal.SeventeenThreeHigh.
The upstream Core is imported unchanged in the Lean 4.36 build.
This specialization treats a^3+b^4=c^n without rotating b. It uses the
even exponent of b^2 at two and a separate optimization for n ≥ 7.
-/
import Conjectures.GaussianBeal.SeventeenThreeHigh.Core
import QSevenD
import FarView
import PivotLocal

noncomputable section

namespace GaussQuarticCross
open GaussCross (cross_two cross_three cross_away two w2 r2 j2 f2)
open GaussPNQSeven (two_div_a_or_b fourth_unit fourth_even unit_right unit_right_rough)
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

def rC : ℝ := 0.0702
def rB : ℝ := 0.0245

def fee2 (c : GaussianInt) : ℝ := if 2 ∣ gN c then 0.367 else 0.098

def dTargetG (b c : GaussianInt) (n : ℕ) (p : Nat.Primes) : ℝ :=
  rC * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ 4)).factorization p.val : ℝ) -
    (if p.val = 2 then fee2 c else 0) -
    (if p.val = 3 then 0.093 else 0)

lemma sum_dTargetG (b c : GaussianInt) (n : ℕ) :
    HasPrimeSum (dTargetG b c n)
      (rC * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 4) : ℝ) -
        (fee2 c) * log 2 - (0.093) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul rC).add
    ((HasPrimeSum.factorization (gN (b ^ 4))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul (fee2 c))).sub
    (HasPrimeSum.three.const_mul (0.093))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]

open OrderTriple.Column in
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

private lemma bid_long7 {p : Nat.Primes} {c : ℝ} (hc : 7/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1)
      (0.434678 + (c - 7/2) * 0.141736) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseL7 Neighbours.baseL2 (c - 7/2) (by linarith)
  simpa only [show (7:ℝ)/2 + (c - 7/2) = c by ring,
    show (5:ℝ)/2 + (c - 7/2) = c - 1 by ring] using h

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
/-! ### Section 5b: Local estimates and global bound for D-cover -/

lemma localPN_D_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0) (ht : VExact p.val (x ^ 2 - y ^ 2) 0) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have h1 := OrderTriple.square_unit hx hp2
  have h2 := OrderTriple.square_unit hy hp2
  obtain ⟨ha, hb⟩ := OrderTriple.unit_add_sub h1 h2 ht
  apply localPN_zeros ha.val hb.val
  intro z hz
  have hzu : JExact (z ^ 3) 0 0 := by rw [hz]; simpa using ha.div hb
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1z : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hz, show (x + y) / (x - y) - 1 = 2 * y / (x - y) by field_simp [hb.val.ne]; ring]
      simpa using ((OrderTriple.two_unit hp2).mul h2.val).div hb.val
    exact cross_three hw hp3 hzu h1z
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

lemma localPN_D_away_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 3 ≤ m) (hy : JExact (y ^ 2) 0 0)
    (ht : JExact (x ^ 2 - y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hfar : ∀ {a b : ℝ}, JExact (x + y) a (a - 1) → JExact (x - y) b (b - 1) →
      min a b = 0 → 3 ≤ |a - b| →
      LocalPN p w (x + y) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
    intro a b ha hb hmin hab
    refine localPN_given ha.val hb.val (r := if p.val = 3 then -9 / 110 else 0) ?_ (by simp [hmin])
    intro z hz
    have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact ha.div_loss hb
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      exact cross_away hw hp3 hzu hab
    · simp only [hp3, ↓reduceIte]
      have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := 0) hw hzu
        (fun h => (hp3 h).elim)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3])
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
      simpa using h
  rcases ht.peel_sq (OrderTriple.root_square hy) h2u (by linarith) (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · exact hfar (by simpa using ha) (by simpa using hb) (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
  · exact hfar (by simpa using ha) (by simpa using hb) (min_eq_right (by linarith))
      (le_trans (by linarith) (le_abs_self _))

/-- A short-place payment valid already at a contact of 5/4.
Combine half of the published 3/2 certificate with zero payment at
contact 1/2 and then apply the published diagonal increment. -/
private lemma base_short_quarter :
    11/9 * 0.124512 ≤ Neighbours.income (Shape.hex.weightLog true) (3933/20000) (5/4) (1/4) := by
  let s := Shape.hex.weightLog true
  have hz : Neighbours.income s 0 (1/2) 0 = 0 := by
    unfold Neighbours.income
    rw [OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num)]
    norm_num
  have h := Neighbours.income_add s ((1/2)*(3933/10000)) ((1/2)*(3/2)) ((1/2)*(1/2))
    0 (1/2) 0
  rw [Neighbours.income_scale _ _ _ _ _ (by norm_num), hz, add_zero,
      show 1/2 * (3933/10000 : ℝ) + 0 = 3933/20000 by norm_num,
      show 1/2 * (3/2 : ℝ) + 1/2 = 5/4 by norm_num,
      show 1/2 * (1/2 : ℝ) + 0 = 1/4 by norm_num] at h
  have h0 : 11/9 * 0.249024 ≤ Neighbours.income s (3933/10000) (3/2) (1/2) := Neighbours.baseS3
  change 11/9 * 0.124512 ≤ Neighbours.income s (3933/20000) (5/4) (1/4)
  linarith only [h0,h]

private lemma bid_short_quarter {p : Nat.Primes} {c : ℝ} (hc : 5/4 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c-1) (0.124512 + (c-5/4)*0.310092) := by
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    base_short_quarter Neighbours.baseS2 (c - 5/4) (by linarith)
  simpa only [show 5/4 + (c - 5/4) = c by ring,
    show 1/4 + (c - 5/4) = c - 1 by ring] using h

private lemma bid_short_seven {p : Nat.Primes} {c : ℝ} (hc : 7/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c-1) (0.983047 + (c-7/2)*0.310092) := by
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    Neighbours.baseS7 Neighbours.baseS2 (c - 7/2) (by linarith)
  simpa only [show 7/2 + (c - 7/2) = c by ring,
    show 5/2 + (c - 7/2) = c - 1 by ring] using h

lemma localPN_D_short_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 7 ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC * m - (if p.val = 3 then 0.093 else 0)) := by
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
  by_cases hp3 : p.val = 3
  · have hch := Neighbours.chart_three hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch
    have hbid := bid_short3 (p := p) (c := (m : ℝ) / 2 - 3 / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by simp only [hp3, ↓reduceIte]; unfold rC; linarith)
  · have hch := Neighbours.chart_ordinary hw hp3 (b := true) hzb (by linarith)
    have hbid := bid_short_seven (p := p) (c := (m : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by simp only [hp3, ↓reduceIte]; unfold rC; linarith)

lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) (4 * k : ℕ) (((4 * k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (4 * k : ℕ) - (if p.val = 3 ∧ k = 1 then 0.093 else 0)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4k : ((4 * k : ℕ) : ℝ) = 4 * k := by push_cast; ring
  have hvx : VExact p.val x ((4 * k : ℝ) / 2) := by
    rw [h4k] at hx; simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) (4 * (k : ℝ)) (4 * (k : ℝ) - 1) := by
    rw [h4k] at hx; rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) (4 * (k : ℝ) / 2) (4 * (k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) (4 * (k : ℝ) / 2) (4 * (k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) (4 * (k : ℝ) / 2) (4 * (k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) (4 * (k : ℝ) / 2) (4 * (k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [hp3, and_self, ↓reduceIte]
      have hch := GaussDSharp.chart_three_two hw hp3 (b:=false) hzb (by norm_num)
      rw [show OrderTriple.contact3 false (4 * ((1:ℕ) : ℝ) / 2) = 3 / 2 by
        norm_num [OrderTriple.contact3, OrderTriple.extra],
        show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := GaussPivot.bid_long3 (p:=p) (c:=3/2) le_rfl
      exact hch.net (by norm_num) (by norm_num) hbid (by norm_num [rB])
    · simp only [hk1, and_false, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false (4 * (k : ℝ) / 2) = 4 * (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long7 (p := p) (c := 4 * (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by rw [h4k]; unfold rB; linarith)
  · simp only [hp3, false_and, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := 4 * (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by rw [h4k]; unfold rB; linarith)

lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) ((4 * k : ℕ) / 2 : ℝ) ((4 * k : ℕ) / 2 - 1))
    (hy : JExact (y ^ 2) 0 (-1)) :
    LocalPN p w (x + y) (x - y) (rB * (4 * k : ℕ) - 0.098) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4k : ((4 * k : ℕ) : ℝ) / 2 = 4 * (k : ℝ) / 2 := by push_cast; ring
  rw [h4k] at hx
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x (4 * (k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := 1
  have hr2 : JExact ((x / y) ^ 2) (4 * (k : ℝ) / 2) (4 * (k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ -1 := by norm_num [D]
    have h := (show JExact (x ^ 2) (4 * (k : ℝ) / 2) (4 * (k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) (4 * (k : ℝ) / 4) (4 * (k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) (4 * (k : ℝ) / 4 + 1) (4 * (k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + 4 * (k : ℝ) / 4 = 4 * (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 (4 * (k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) (4 * (k : ℝ) / 4 + 1) (4 * (k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) (4 * (k : ℝ) / 4 - D - 1) :=
      le_min (by dsimp [D]; linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 + 1 = 2 * (x / y) / (x / y - 1) := by
    rw [hz]; field_simp [hb.ne, hvy.ne]; ring
  by_cases hk1 : k = 1
  · subst hk1
    rw [show D = 1 from rfl] at hfrac
    have hzu : JExact (z ^ 3) 0 (-1 / 4) := by
      have h1 := JExact.one.neg.add_of_lt hfrac.bound (by norm_num)
      rw [show -1 + 2 * (x / y) / (x / y - 1) = z ^ 3 by linear_combination -hzeq] at h1
      exact h1.mono (by norm_num)
    have hnet := cross_two hw hp hzu (by norm_num)
    obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := hnet
    exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by norm_num [rB,GaussCross.two,w2,r2,j2,f2]) h4⟩
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    let meff : ℝ := 4 * (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 2 ≤ meff := by dsimp [meff, D]; linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    have h4kN : ((4 * k : ℕ) : ℝ) = 4 * k := by push_cast; ring
    rw [h4kN]; unfold rB; dsimp [meff, D]; linarith

lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0)
    (hdiff : JExact (x ^ 2 - y ^ 2) ((3 * k : ℕ) / 2 : ℝ)
      ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (0) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3k : ((3 * k : ℕ) : ℝ) / 2 = 3 * (k : ℝ) / 2 := by push_cast; ring
  rw [h3k] at hdiff
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  let r := x / y
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2_unit : JExact (r ^ 2) 0 0 := by rw [div_pow]; simpa using hx.div hy
  have hrm1_sq : JExact (r ^ 2 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) := by
    have heq : r ^ 2 - 1 = (x ^ 2 - y ^ 2) / y ^ 2 := by
      dsimp [r]; rw [div_pow, sub_div, div_self hy.val.ne]
    rw [heq]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2 - y ^ 2) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) from hdiff).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    have hD1 : D = 3 / 2 := by simp [D, hnotE]
    rw [hD1] at hrm1_sq
    norm_num at hrm1_sq
    have h34 : VExact p.val (r - 1) (3 / 4) ∧ VExact p.val (r + 1) (3 / 4) := by
      have hprod : VExact p.val ((r - 1) * (r + 1)) (3 / 2) := by
        rw [show (r - 1) * (r + 1) = r ^ 2 - 1 by ring]; exact hrm1_sq.val
      obtain ⟨v, hv⟩ := VExact.exists (p := p.val) (left_ne_zero_of_mul hprod.ne)
      have hv_lt : v < 1 := by
        by_contra! hge
        have hb2 : VBound p.val (r + 1) 1 := by
          rw [show r + 1 = (r - 1) + 2 by ring]; exact (hv.bound.mono hge).add h2val.bound
        have := hprod.bound_iff.mp ((hv.bound.mono hge).mul hb2)
        linarith
      have hv2 : VExact p.val (r + 1) v := by
        rw [show r + 1 = (r - 1) + 2 by ring]; exact hv.add_of_lt h2val.bound hv_lt
      have heq := (hv.mul hv2).unique hprod
      have hv34 : v = 3 / 4 := by linarith
      subst hv34; exact ⟨hv, hv2⟩
    have hxy_p : VExact p.val (x + y) (3 / 4) := by
      rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul h34.2
    have hxy_m : VExact p.val (x - y) (3 / 4) := by
      rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul h34.1
    refine localPN_given hxy_p hxy_m (r := -47 / 220) ?_ (by norm_num)
    intro z hz
    have hrJ : JExact r 0 (-1) := by simpa using OrderTriple.root_square hr2_unit
    have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
    have hrm1J : JExact (r - 1) (3 / 4) (-1) :=
      (hrJ.bound.sub (JExact.one.bound.mono le_rfl (by norm_num))).exact h34.1
    have hq : JExact (2 / (r - 1)) (1 / 4) (-3 / 2) := by
      have h := h2J.div hrm1J
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have hzu : JExact (z ^ 3) 0 (-3 / 2) := by
      rw [hz, show (x + y) / (x - y) = 1 + 2 / (r - 1) by
        dsimp [r]; field_simp [hxy_m.ne, hvy.ne, h34.1.ne]; ring]
      exact (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
    have hnet := cross_two hw hp hzu (by norm_num)
    convert hnet using 1; norm_num [GaussCross.two,w2,r2,j2,f2]
  · have hk2 : 2 ≤ k := by omega
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hD_lt : D + 1 < 3 * (k : ℝ) / 2 := by
      dsimp [D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
    have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
    have hpeel : (JExact (r - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r + 1) 1 0) ∨
        (JExact (r + 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r - 1) 1 0) := by
      have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) →
          ‖t - 1‖ ≤ ‖t + 1‖ →
          JExact (t - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (t + 1) 1 0 := by
        intro t ht hle
        have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
          rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, max_eq_left hle])
        have hnear : VBound p.val (t - 1) (3 * (k : ℝ) / 2 - 1) := by
          apply h2val.cancel_left; rw [add_sub_cancel]
          apply ht.val.bound.of_norm_le
          rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
          exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
        have htp : VExact p.val (t + 1) 1 := by
          rw [show t + 1 = 2 + (t - 1) by ring]; exact h2val.add_of_lt hnear (by linarith)
        have htm : VExact p.val (t - 1) (3 * (k : ℝ) / 2 - 1) := by
          have h := ht.val.div htp
          rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by have := htp.ne; field_simp; ring] at h
          exact h
        have hjb := (ht.bound.mono (by linarith : 3 * (k : ℝ) / 2 - D + 1 ≤ 3 * (k : ℝ) / 2)
          (by linarith)).peel_one (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
          le_rfl (hnear.mono (by linarith)) (by linarith)
        have htmJ : JExact (t - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) :=
          ((hjb.tighten htm.bound).mono le_rfl (by linarith)).exact htm
        have htpJ : JExact (t + 1) 1 0 := by
          have h2J : JBound (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).tighten h2val.bound
          have hsumJ := h2J.add (htmJ.bound.mono (by linarith) (by linarith))
          rw [show (2 : PadicAlgCl p.val) + (t - 1) = t + 1 by ring] at hsumJ
          exact hsumJ.exact htp
        exact ⟨htmJ, htpJ⟩
      rcases le_total ‖r - 1‖ ‖r + 1‖ with hle | hle
      · exact Or.inl (haux r hrm1_sq hle)
      · right
        have h := haux (-r) (by rwa [neg_sq])
          (by rw [show -r - 1 = -(r + 1) by ring, show -r + 1 = -(r - 1) by ring,
              norm_neg, norm_neg]; exact hle)
        exact ⟨by rw [show r + 1 = -(-r - 1) by ring]; exact h.1.neg,
               by rw [show r - 1 = -(-r + 1) by ring]; exact h.2.neg⟩
    have hfinish : ∀ {a b : ℝ}, JExact (r + 1) a (a - D) → JExact (r - 1) b (b - D) →
        min a b = 1 → |a - b| = 3 * (k : ℝ) / 2 - 2 → LocalPN p w (x + y) (x - y) 0 := by
      intro a b ha hb hmin hab
      have hxy_p : VExact p.val (x + y) a := by
        rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul ha.val
      have hxy_m : VExact p.val (x - y) b := by
        rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul hb.val
      refine localPN_given hxy_p hxy_m (r := 19 / 55 * (-2 / 3)) ?_ ?_
      · intro z hz
        have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by
          rw [hz, show (x + y) / (x - y) = (r + 1) / (r - 1) by
            dsimp [r]; field_simp [hvy.ne, hb.val.ne]]
          exact ha.div_loss hb
        refine net_off_pn (p := p) (m := a - b) (D := D) (d := -2 / 3) hw hzu
          (fun h => by omega) ?_ ?_
        · simp [Shape.vd, Shape.wild, Shape.n, hp]; norm_num
        · simp [Shape.vd, Shape.wild, Shape.n, hp, hab]
          dsimp [D]; split_ifs with hev
          · linarith
          · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
            have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
            linarith
      · rw [hmin]; norm_num
    rcases hpeel with ⟨hm, hp1⟩ | ⟨hp1, hm⟩
    · exact hfinish (hp1.mono (by linarith)) hm (min_eq_left (by linarith))
        (by rw [abs_of_nonpos (by linarith)]; ring)
    · exact hfinish hp1 (hm.mono (by linarith)) (min_eq_right (by linarith))
        (by rw [abs_of_nonneg (by linarith)]; ring)

/-- For c even, the short place is the ramified one. A uniform jet loss
of 3/2 suffices for every exponent n ≥ 7 and every positive multiplicity. -/
lemma localPN_D_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 7 ≤ m)
    (hx : JExact (x ^ 2) 0 (-1))
    (hy : JExact (y ^ 2) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3/2)) :
    LocalPN p w (x + y) (x - y) (rC * (m:ℝ) - 0.367) := by
  have hmR : (7:ℝ) ≤ m := by exact_mod_cast hm
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m:ℝ) / 4) := by
    have h := hy.val.of_pow (by decide : 2 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x)^2) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3/2) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0:ℝ)-3/2 ≤ -1 by norm_num))
    rwa [sub_zero] at h
  have hr : JExact (y / x) ((m:ℝ) / 4) ((m:ℝ) / 4 - 3/2 - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (y / x)) ((m:ℝ) / 4 + 1) ((m:ℝ) / 4 - 3/2) := by
    have h := h2J.mul hr
    rw [show (1:ℝ) + (m:ℝ)/4 = (m:ℝ)/4 + 1 by ring] at h
    exact h.mono (le_min (by linarith) (by linarith))
  have hden : JExact (1 - y / x) 0 (min 0 ((m:ℝ)/4 - 3/2 - 1)) :=
    JExact.one.sub_of_lt hr.bound (by linarith)
  have hfrac : JExact (2 * (y / x) / (1 - y / x)) ((m:ℝ)/4 + 1) ((m:ℝ)/4 - 3/2) := by
    have h := h2r.div hden
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -(3/2:ℝ) - 1 ≤ min 0 ((m:ℝ)/4 - 3/2 - 1) :=
      le_min (by linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  let t : ℝ := (m:ℝ)/4 - 1/2
  have ht : 5/4 ≤ t := by dsimp [t]; linarith
  have hzb : JBound (z ^ 3 - 1) t (t - 1) := by
    rw [hz, show (x + y) / (x - y) - 1 = 2 * (y / x) / (1 - y / x) by
      have h1ne : 1 - y / x ≠ 0 := hden.val.ne
      field_simp [hb.ne, hvx.ne, h1ne]; ring]
    exact hfrac.bound.mono (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  have hch := Neighbours.chart_ordinary hw (by omega) (b:=true) hzb (by linarith)
  have hbid := bid_short_quarter (p:=p) ht
  refine hch.net (by linarith) (by linarith) hbid ?_
  unfold rC
  dsimp [t]
  linarith


end GaussQuarticCross
