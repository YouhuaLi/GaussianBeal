import PairN
import PairLine
import PairSector
import PairBridge
import CrossAway

noncomputable section

namespace GaussDSharp18
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open GaussPNSeven (Regular)
open PairN

def rB : ℝ := 0.028146
def rC (n : ℕ) : ℝ := if 13 ≤ n then 0.07479 else if 11 ≤ n then 0.0743 else 0.0702
def d2 (n : ℕ) : ℝ := if 13 ≤ n then 59/220 else if 11 ≤ n then 17/50 else 0.367

lemma d2_lb (n : ℕ) : (59:ℝ)/220 ≤ d2 n := by unfold d2; split_ifs <;> norm_num

def dTargetG (b c : GaussianInt) (m n : ℕ) (p : Nat.Primes) : ℝ :=
  rC n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ m)).factorization p.val : ℝ) -
    (if p.val = 2 then d2 n else 0) -
    (if p.val = 3 then 19 / 110 else 0)
lemma sum_dTargetG (b c : GaussianInt) (m n : ℕ) :
    HasPrimeSum (dTargetG b c m n)
      (rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ m) : ℝ) -
        (d2 n) * log 2 - (19 / 110) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rC n)).add
    ((HasPrimeSum.factorization (gN (b ^ m))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul (d2 n))).sub
    (HasPrimeSum.three.const_mul (19 / 110))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]

section
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w u : PadicAlgCl p} {b : Bool} {m : ℝ}

lemma chart_three_two (hw : hex.Root w) (hp : p = 3)
    (hz : JBound (u^3 - ε b) m (m-1)) (hm : 2 ≤ m) :
    Chart w u (hex.weightLog b) (OrderTriple.contact3 b m)
      (OrderTriple.contact3 b m-1) (OrderTriple.extra b) := by
  have h := chart_active hw hz (c:=OrderTriple.contact3 b m)
    (by norm_num [vd,wild,n,hp]; linarith)
    (by cases b <;> norm_num [depth,vf,vd,wild,n,hp,OrderTriple.contact3,OrderTriple.extra] <;> ring)
  have hv : hex.vf p b = OrderTriple.extra b := by
    cases b <;> norm_num [vf,vd,wild,n,hp,OrderTriple.extra]
  rwa [hv] at h
end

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

lemma localPN_D_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0) (ht : VExact p.val (x ^ 2 - y ^ 2) 0) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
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
    exact net_three_unit_pn hw hp3 hzu h1z
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

lemma localPN_D_away_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 3 ≤ m) (hy : JExact (y ^ 2) 0 0)
    (ht : JExact (x ^ 2 - y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hfar : ∀ {a b : ℝ}, JExact (x + y) a (a - 1) → JExact (x - y) b (b - 1) →
      min a b = 0 → 3 ≤ |a - b| →
      LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
    intro a b ha hb hmin hab
    refine localPN_given ha.val hb.val (r := if p.val = 3 then -19 / 110 else 0) ?_ (by simp [hmin])
    intro z hz
    have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact ha.div_loss hb
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := -1 / 2) hw hzu
        (fun _ h0 => by rw [h0, abs_zero] at hab; linarith)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; norm_num)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
      simpa [show (19 : ℝ) / 55 * (-1 / 2) = -19 / 110 by norm_num] using h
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
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC n * m - (if p.val = 3 then 19 / 110 else 0)) := by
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
  by_cases hp3 : p.val = 3
  · have hch := Neighbours.chart_three hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch
    have hbid := bid_short_quarter (p := p) (c := (m : ℝ) / 2 - 3 / 2) (by linarith)
    refine hch.net (by linarith) (by linarith) hbid ?_
    simp only [hp3, ↓reduceIte]
    unfold rC
    split_ifs with hi hj
    · linarith [he13 hi]
    · linarith [he11 hj]
    · linarith
  · have hch := Neighbours.chart_ordinary hw hp3 (b := true) hzb (by linarith)
    by_cases hh : 11 ≤ n
    · have he : (11:ℝ) ≤ m := by exact_mod_cast hh.trans hmn
      have hbid := bid_short_rate (p:=p) (c:=(m:ℝ)/2) (by linarith)
      refine hch.net (by linarith) (by linarith) hbid ?_
      simp only [hp3, ↓reduceIte]
      unfold rC
      split_ifs with hi
      · linarith [he13 hi]
      · linarith
    · have hbid := bid_short_seven (p:=p) (c:=(m:ℝ)/2) (by linarith)
      refine hch.net (by linarith) (by linarith) hbid ?_
      simp only [hp3, ↓reduceIte, rC,hh,show ¬13≤n by omega]
      linarith
private lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 11 ≤ k) (hx : JExact (x ^ 2) (k : ℕ) (((k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (k : ℕ) - (if p.val = 3 ∧ k = 1 then 19 / 110 else 0)) := by
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hvx : VExact p.val x ((k : ℝ) / 2) := by
    simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) ((k : ℝ)) ((k : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · have hk1 : k ≠ 1 := by omega
    · simp only [hk1, and_false, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false ((k : ℝ) / 2) = (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long9_rate (p := p) (c := (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by unfold rB; linarith)
  · simp only [hp3, false_and, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rB; linarith)

private lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {j k : ℕ} (hk : 11 ≤ k)
    (hx : JExact (x ^ 2) ((k : ℕ) / 2 : ℝ) ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (k : ℕ) - 59 / 220) := by
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x ((k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := if Even j then 1 else 3 / 2
  have hr2 : JExact ((x / y) ^ 2) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) ((k : ℝ) / 4) ((k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) ((k : ℝ) / 4 + 1) ((k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + (k : ℝ) / 4 = (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; split <;> linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 ((k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) ((k : ℝ) / 4 + 1) ((k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) ((k : ℝ) / 4 - D - 1) :=
      le_min (by dsimp [D]; split <;> linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 + 1 = 2 * (x / y) / (x / y - 1) := by
    rw [hz]; field_simp [hb.ne, hvy.ne]; ring
  · have hk2 : (2 : ℝ) ≤ k := by linarith
    let meff : ℝ := (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 2 ≤ meff := by dsimp [meff, D]; split <;> linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; split <;> linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    unfold rB; dsimp [meff, D]; split_ifs <;> linarith

private lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0)
    (hdiff : JExact (x ^ 2 - y ^ 2) ((3 * k : ℕ) / 2 : ℝ)
      ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (-59 / 220) := by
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
    refine localPN_given hxy_p hxy_m (r := -57 / 110) ?_ (by norm_num)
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
    have hnet := net_two_unit_pn hw hp hzu (by norm_num)
    convert hnet using 1; norm_num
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
        min a b = 1 → |a - b| = 3 * (k : ℝ) / 2 - 2 → LocalPN p w (x + y) (x - y) (-59 / 220) := by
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
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m)
    (hx : JExact (x ^ 2) 0 (-1))
    (hy : JExact (y ^ 2) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3/2)) :
    LocalPN p w (x + y) (x - y) (rC n * (m:ℝ) - d2 n) := by
  have hm := hn.trans hmn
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
  by_cases h13 : 13 ≤ n
  · have he : (13:ℝ) ≤ m := by exact_mod_cast h13.trans hmn
    have hbid := bid_short5 (p:=p) (c:=t) (by dsimp [t]; linarith)
    refine hch.net (by linarith) (by linarith) hbid ?_
    simp only [rC,d2,h13,↓reduceIte]
    dsimp [t]; linarith
  by_cases h11 : 11 ≤ n
  · have he : (11:ℝ) ≤ m := by exact_mod_cast h11.trans hmn
    have hbid := bid_short3 (p:=p) (c:=t) (by dsimp [t]; linarith)
    refine hch.net (by linarith) (by linarith) hbid ?_
    simp only [rC,d2,h13,h11,↓reduceIte]
    dsimp [t]; linarith
  have hbid := bid_short_quarter (p:=p) ht
  refine hch.net (by linarith) (by linarith) hbid ?_
  simp only [rC,d2,h13,h11,↓reduceIte]
  dsimp [t]; linarith

private lemma not_sq_three_gauss {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : ((u : K) + (v : K) * i) ^ 2 = 3) : False := by
  have heq : ((u ^ 2 - v ^ 2 - 3 : ℚ) : K) + ((2 * u * v : ℚ) : K) * i = 0 := by
    push_cast; linear_combination h - (v : K) ^ 2 * hi
  have him : 2 * u * v = 0 := by
    by_contra hne
    have hneK : ((2 * u * v : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_rat : i = -(((u ^ 2 - v ^ 2 - 3) / (2 * u * v) : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK,
          div_eq_zero_iff]
      left; linear_combination heq
    have hsq : (((u ^ 2 - v ^ 2 - 3) / (2 * u * v) : ℚ) : K) ^ 2 = -1 := by
      have := congrArg (fun z : K => z ^ 2) hi_rat
      rw [hi, neg_sq] at this
      exact this.symm
    have hq : ((u ^ 2 - v ^ 2 - 3) / (2 * u * v)) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact hsq
    nlinarith [sq_nonneg ((u ^ 2 - v ^ 2 - 3) / (2 * u * v))]
  have hre : u ^ 2 - v ^ 2 - 3 = 0 := by
    rw [him, Rat.cast_zero, zero_mul, add_zero] at heq
    exact Rat.cast_injective (α := K) (by simpa using heq)
  rcases mul_eq_zero.mp (show u * v = 0 by linarith) with hu | hv
  · subst hu; nlinarith [sq_nonneg v]
  · subst hv
    have hs : IsSquare ((3 : ℕ) : ℚ) := ⟨u, by push_cast; linarith⟩
    exact (irrational_sqrt_natCast_iff.mp Nat.prime_three.irrational_sqrt)
      (Rat.isSquare_natCast_iff.mp hs)

private lemma split_rat_add_i_eq_zero {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : (u : K) + (v : K) * i = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    have hneK : (v : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_eq : i = -((u / v : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK, div_eq_zero_iff]
      left; linear_combination h
    have hq : (u / v) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      have := congrArg (fun z : K => z ^ 2) hi_eq
      rw [hi, neg_sq] at this
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact this.symm
    nlinarith [sq_nonneg (u / v)]
  subst hv
  rw [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (α := K) (by simpa using h), rfl⟩

private lemma gauss_div_rat {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    (X Y : GaussianInt) (hY : Y ≠ 0) :
    ∃ q₀ q₁ : ℚ, embG i hi X / embG i hi Y = (q₀ : K) + (q₁ : K) * i := by
  let q₀ : ℚ := (X.re * Y.re + X.im * Y.im : ℤ) / (gN Y : ℚ)
  let q₁ : ℚ := (X.im * Y.re - X.re * Y.im : ℤ) / (gN Y : ℚ)
  refine ⟨q₀, q₁, ?_⟩
  have hYne := embG_ne_zero i hi hY
  have hNpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY
  have hNne : ((gN Y : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hNpos.ne'
  have hmul := embG_mul_conj i hi Y
  rw [div_eq_iff hYne]
  dsimp only [q₀, q₁]
  push_cast
  have hNeq : (gN Y : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
    have : ((gN Y : ℤ) : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
      rw [gN_eq_sq]; push_cast; ring
    simpa using this
  field_simp [show (gN Y : K) ≠ 0 by simpa using hNne]
  simp only [embG_apply]
  linear_combination ((X.re : K) * (Y.im : K) ^ 2 - (X.im : K) * (Y.re : K) * (Y.im : K)) * hi +
    ((X.re : K) + (X.im : K) * i) * hNeq

lemma pair_split {w i x y u : Qbar} {a b c : GaussianInt} {m n : ℕ}
    (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (heqn : a ^ 3 + b ^ m = c ^ n)
    (hno_neg : ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ m) = (r : Qbar) * embG i hi (c ^ n))
    (hx : x ^ 2 = embG i hi (b ^ m)) (hy : y ^ 2 = embG i hi (c ^ n))
    (hv : u ^ 3 * (x - y) = x + y) :
    Nonrational w u ∧ CanSplit i w (Quadratic.slope w u) := by
  let X := b ^ m
  let Y := c ^ n
  have hX0 : X ≠ 0 := pow_ne_zero m hb0
  have hY0 : Y ≠ 0 := pow_ne_zero n hc0
  have hdiff_eq : X - Y = -(a ^ 3) := by dsimp [X, Y]; linear_combination heqn
  have hXY_ne : X - Y ≠ 0 := by rw [hdiff_eq]; exact neg_ne_zero.mpr (pow_ne_zero 3 ha0)
  have hXY_emb : embG i hi X - embG i hi Y ≠ 0 := by
    rw [← map_sub]; exact embG_ne_zero i hi hXY_ne
  have hxy_ne : x - y ≠ 0 := by
    intro h0
    apply hXY_emb
    rw [← hx, ← hy, sq_sub_sq, h0, mul_zero]
  have hu : u ^ 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hv
    have hxy : x = -y := eq_neg_of_add_eq_zero_left hv.symm
    apply hXY_emb
    rw [← hx, ← hy, hxy, neg_sq, sub_self]
  obtain ⟨u₀, u₁, hz_rat⟩ := gauss_div_rat hi X Y hY0
  have hz_ne1 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 1 := by
    intro h1
    rw [← hz_rat, div_eq_one_iff_eq (embG_ne_zero i hi hY0)] at h1
    exact hXY_emb (sub_eq_zero.mpr h1)
  have hz_ne0 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 0 := by
    rw [← hz_rat]; exact div_ne_zero (embG_ne_zero i hi hX0) (embG_ne_zero i hi hY0)
  have hrel (ρ r : Qbar) (hρ : ρ ^ 2 = -3) (he : (u ^ 3) ^ 2 - 1 = ρ * r * u ^ 3) :
      r ^ 2 = (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) := by
    have hv' : ((u ^ 3) ^ 2 - 1) * (x - y) ^ 2 = 4 * x * y := by
      rw [sub_mul, ← mul_pow, hv]; ring
    have ht : 4 * x * y = ρ * r * (embG i hi X - embG i hi Y) := by
      rw [← hv', he, ← hx, ← hy, sq_sub_sq, show (x - y) ^ 2 = (x - y) * (x - y) by ring]
      linear_combination ρ * r * (x - y) * hv
    have hh := congrArg (fun z : Qbar => z ^ 2) ht
    simp only [mul_pow, hx, hy, hρ] at hh
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))]
    linear_combination hh
  obtain ⟨q₀, q₁, hq_rat⟩ := gauss_div_rat hi (-16 * X * Y) (3 * (X - Y) ^ 2)
    (mul_ne_zero (by decide) (pow_ne_zero 2 hXY_ne))
  have hq_eq : (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) =
      (q₀ : Qbar) + (q₁ : Qbar) * i := by
    simpa [map_mul, map_neg, map_sub, map_pow, map_ofNat] using hq_rat
  by_cases hq1 : q₁ = 0
  · have hnsq : ¬ IsSquare q₀ := by
      have hz_inv : ∃ s : ℚ, ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 /
          ((u₀ : Qbar) + (u₁ : Qbar) * i) = (s : Qbar) := by
        have hq0_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
          have hnum := (div_eq_zero_iff.mp hq_eq).resolve_right
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))
          exact mul_ne_zero (mul_ne_zero (by norm_num) (embG_ne_zero i hi hX0))
            (embG_ne_zero i hi hY0) hnum
        refine ⟨-16 / (3 * q₀), ?_⟩
        rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
        rw [← hz_rat]
        have hY_ne := embG_ne_zero i hi hY0
        have hX_ne := embG_ne_zero i hi hX0
        have hq0K : (q₀ : Qbar) ≠ 0 := Rat.cast_ne_zero.mpr hq0_ne
        push_cast
        rw [eq_div_iff (mul_ne_zero (by norm_num) hq0K)]
        have hq' := (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))).mp hq_eq
        field_simp [hY_ne, hX_ne]
        linear_combination -hq'
      obtain ⟨s, hs⟩ := hz_inv
      have hnorm_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by
        by_contra! hle
        have h0 : u₀ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        have h1 : u₁ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        apply hz_ne0
        simp [h0, h1]
      have him_eq : u₁ * (u₀ ^ 2 + u₁ ^ 2 - 1) = 0 := by
        have hclear : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 =
            (s : Qbar) * ((u₀ : Qbar) + (u₁ : Qbar) * i) :=
          (div_eq_iff hz_ne0).mp hs
        have hpair := split_rat_add_i_eq_zero hi
          (u := u₀ ^ 2 - u₁ ^ 2 - 2 * u₀ + 1 - s * u₀)
          (v := 2 * u₀ * u₁ - 2 * u₁ - s * u₁) (by
            push_cast; linear_combination hclear - (u₁ : Qbar) ^ 2 * hi)
        by_cases hu1 : u₁ = 0
        · simp [hu1]
        · have hs_eq : s = 2 * u₀ - 2 := by
            have := hpair.2
            have : u₁ * (2 * u₀ - 2 - s) = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_left hu1
            linarith
          rw [hs_eq] at hpair
          have hu01 : u₀ ^ 2 + u₁ ^ 2 - 1 = 0 := by linarith [hpair.1]
          rw [hu01, mul_zero]
      rcases mul_eq_zero.mp him_eq with hu1 | hunit
      · have hu0_pos : 0 < u₀ := by
          have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
            rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
            exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          have hu0_ne : u₀ ≠ 0 := by
            rintro rfl; rw [Rat.cast_zero, zero_mul] at hXeq
            exact embG_ne_zero i hi hX0 hXeq
          rcases lt_or_gt_of_ne hu0_ne with hlt | hgt
          · exact (hno_neg ⟨u₀, hlt, hXeq⟩).elim
          · exact hgt
        have hq0_eq : q₀ = -16 * u₀ / (3 * (u₀ - 1) ^ 2) := by
          have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
            rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
            exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          rw [hq1, Rat.cast_zero, zero_mul, add_zero, hXeq] at hq_eq
          have hY_ne := embG_ne_zero i hi hY0
          have hu1_ne : (u₀ : Qbar) - 1 ≠ 0 := by
            intro h0; apply hXY_emb; rw [hXeq]; linear_combination embG i hi Y * h0
          have h1 : (q₀ : Qbar) = ((-16 * u₀ / (3 * (u₀ - 1) ^ 2) : ℚ) : Qbar) := by
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hu1_ne]
          exact Rat.cast_injective (α := Qbar) h1
        rintro ⟨r, hr⟩
        have hden : 0 < 3 * (u₀ - 1) ^ 2 := by
          have : u₀ ≠ 1 := by
            rintro rfl; apply hz_ne1; simp [hu1]
          positivity
        have hneg : q₀ < 0 := by
          rw [hq0_eq]
          exact div_neg_of_neg_of_pos (by linarith) hden
        nlinarith [sq_nonneg r]
      · have hN_ratio : ((gN X : ℚ) / (gN Y : ℚ)) = u₀ ^ 2 + u₁ ^ 2 := by
          have hXeq : embG i hi X = ((u₀ : Qbar) + (u₁ : Qbar) * i) * embG i hi Y :=
            (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hXeq
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ ((u₀ : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 = ((u₀ ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hNX_eq_NY : gN X = gN Y := by
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          have : (gN X : ℚ) = (gN Y : ℚ) := by
            rw [← div_eq_one_iff_eq hYpos.ne', hN_ratio]; linarith
          exact_mod_cast this
        have hNa_ratio : ((gN (X - Y) : ℚ) / (gN Y : ℚ)) = (u₀ - 1) ^ 2 + u₁ ^ 2 := by
          have hsub : embG i hi (X - Y) = (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i) * embG i hi Y := by
            have hXeq := (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
            rw [map_sub, hXeq]; push_cast; ring
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hsub
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 =
              (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hq0_val : q₀ = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
          have h1 : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 / ((u₀ : Qbar) + (u₁ : Qbar) * i) =
              -(((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) := by
            rw [div_eq_iff hz_ne0]
            push_cast
            have hunit' : (u₀ : Qbar) ^ 2 + (u₁ : Qbar) ^ 2 - 1 = 0 := by exact_mod_cast hunit
            linear_combination ((u₁ : Qbar) ^ 2) * hi + ((u₀ : Qbar) - 1 + (u₁ : Qbar) * i) * hunit'
          have h2 : (q₀ : Qbar) = ((16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) : ℚ) : Qbar) := by
            rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
            rw [← hz_rat] at h1
            have hY_ne := embG_ne_zero i hi hY0
            have hX_ne := embG_ne_zero i hi hX0
            have hNa_ne : (gN (X - Y) : Qbar) ≠ 0 := by
              exact_mod_cast (gN_pos_iff.mpr hXY_ne).ne'
            have hNa_eq : (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) = (gN (X - Y) : Qbar) / (gN Y : Qbar) := by
              rw [← hNa_ratio]; push_cast; rfl
            rw [hNa_eq] at h1
            have hYpos' : (gN Y : Qbar) ≠ 0 := by exact_mod_cast (gN_pos_iff.mpr hY0).ne'
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hX_ne, hXY_emb, hNa_ne, hYpos'] at h1 ⊢
            linear_combination -h1
          exact Rat.cast_injective (α := Qbar) h2
        rintro ⟨r, hr⟩
        rw [← sq] at hr
        have hr_eq : (r.num : ℚ) ^ 2 * (3 * (gN (X - Y) : ℚ)) =
            (r.den : ℚ) ^ 2 * (16 * (gN Y : ℚ)) := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
          have hna : (gN (X - Y) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gN_pos_iff.mpr hXY_ne).ne'
          have h1 : (r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2 = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
            rw [← div_pow, Rat.num_div_den, ← hr, hq0_val]
          field_simp [hden, hna] at h1
          linarith
        have hnat : r.num.natAbs ^ 2 * (3 * gN (X - Y)) = r.den ^ 2 * (16 * gN Y) := by
          have hint : (r.num ^ 2 : ℤ) * (3 * gN (X - Y) : ℤ) = (r.den ^ 2 : ℤ) * (16 * gN Y : ℤ) := by
            exact_mod_cast hr_eq
          have h := congrArg Int.natAbs hint
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h
        have hr_num_ne : r.num.natAbs ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide), zero_mul] at hnat
          have : 0 < r.den ^ 2 * (16 * gN Y) := by
            have := r.pos
            have := gN_pos_iff.mpr hY0
            positivity
          omega
        have hfac := congrArg (fun m : ℕ => m.factorization 3) hnat
        rw [Nat.factorization_mul (pow_ne_zero 2 hr_num_ne) (mul_ne_zero (by decide) (gN_pos_iff.mpr hXY_ne).ne'),
            Nat.factorization_mul (pow_ne_zero 2 r.den_ne_zero) (mul_ne_zero (by decide) (gN_pos_iff.mpr hY0).ne'),
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hXY_ne).ne',
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hY0).ne',
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 16)] at hfac
        obtain ⟨k1, hk1⟩ := three_val_even (X - Y) hXY_ne
        obtain ⟨k2, hk2⟩ := three_val_even Y hY0
        omega
    have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
      have hrq : r ^ 2 = q₀ := Rat.cast_injective (α := Qbar) (by push_cast; exact hsq)
      exact hnsq ⟨r, by rw [← sq]; exact hrq.symm⟩
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inr (Or.inr ?_)⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    have hsq := hrel (w - w ^ 2) (Quadratic.code (Quadratic.slope w u)) hρ hcode
    rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
    exact ⟨none, q₀, hnsq, hsq⟩
  · have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq] at hsq
      have h0 := split_rat_add_i_eq_zero hi (u := q₀ - r ^ 2) (v := q₁) (by push_cast; linear_combination -hsq)
      exact hq1 h0.2
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inl ?_⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    let t := Quadratic.slope w u
    have hsq := hrel (w - w ^ 2) (Quadratic.code t) hρ hcode
    rw [hq_eq] at hsq
    intro σ τ hst
    have hcm (η : Qbar →+* ℂ) : η (Quadratic.code t) = Quadratic.code (η t) := by
      simpa [Quadratic.value] using Quadratic.value_map none η t
    have hσ := congrArg σ hsq
    have hτ := congrArg τ hsq
    simp only [map_pow, map_add, map_mul, map_ratCast, hcm] at hσ hτ
    rw [hst] at hσ
    have hdiff : (q₁ : ℂ) * σ i = (q₁ : ℂ) * τ i := by linear_combination hσ.symm.trans hτ
    exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hq1) hdiff



lemma ineq_D {a b c : GaussianInt} {m n : ℕ} (hm : 11 ≤ m) (hn : 7 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hreg : Regular c n)
    (heqn : a ^ 3 + b ^ m = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ m) = (r : Qbar) * embG i hi (c ^ n)) :
    rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ m) : ℝ) -
      (d2 n) * log 2 - (19 / 110) * log 3 ≤
      log 2 / 2 + log (Real.sqrt (gN (b ^ m) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6 +
        log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Shape.Root, Shape.e] using hi)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ m)) (show 0 < 2 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 2 by decide)
  let A : Bool → Qbar := fun e => x e + y e
  let B : Bool → Qbar := fun e => x e - y e
  have hne : ∀ e : Bool, A e ≠ 0 ∧ B e ≠ 0 := by
    intro e
    have hdiff : x e ^ 2 - y e ^ 2 ≠ 0 := by
      rw [hx e, hy e, ← map_sub, show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero 3 ha0))
    rw [sq_sub_sq] at hdiff
    exact ⟨left_ne_zero_of_mul hdiff, right_ne_zero_of_mul hdiff⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (gN (b ^ m) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6
  have hcomp := comparison_PN (ι := Bool) i w A B H (dTargetG b c m n) hi2 hw hne ?_
    (sum_dTargetG b c m n).fin ?_ ?_
  · rwa [(sum_dTargetG b c m n).eq] at hcomp
  · intro e u hu
    have hv : u ^ 3 * (x e - y e) = x e + y e := (eq_div_iff (hne e).2).mp hu
    have hsp := pair_split hw (hiB e) ha0 hb0 hc0 heqn (hno_neg (iB e) (hiB e)) (hx e) (hy e) hv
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
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (gN (b ^ m) : ℝ) := by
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
    have hx_emb (e : Bool) : (σ (x e)) ^ 2 = embG (σ (iB e)) (hσiB e) (b ^ m) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 2 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hy e, embG_map]
    have hpair : (∃ dT dF : ℝ,
        LocalPN p (σ w) (σ (A true)) (σ (B true)) dT ∧
        LocalPN p (σ w) (σ (A false)) (σ (B false)) dF ∧
        2 * dTargetG b c m n p ≤ dT + dF) →
        ∃ d : Bool → ℝ, (∀ e, LocalPN p (σ w) (σ (A e)) (σ (B e)) (d e)) ∧
          2 * dTargetG b c m n p ≤ ∑ e, d e := by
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
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          have hcnJ : JExact ((σ (y e)) ^ 2) 0 0 := by
            rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
          rcases two_div_a_or_b hm hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, _⟩
          · obtain ⟨hbre, hbim⟩ := b5_even_im_of_a_even ha2 hc_re hc_im heqn
            have hb5J : JExact ((σ (x e)) ^ 2) 0 0 := by
              rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
            have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
                ((3 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((3 * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub,
                  show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
              exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2).neg
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have hfac_b5 : (gN (b ^ m)).factorization p.val = 0 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
            have hdT : dTargetG b c m n p = -d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_b5]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
            rw [hdT]
            exact (localPN_D_two_a hp2 hσw hk_pos hb5J hcnJ hdiffJ).mono (by linarith only [d2_lb n])
          · have hb5J : JExact ((σ (x e)) ^ 2) ((m * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((m * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by omega) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hfac_b5 : (gN (b ^ m)).factorization p.val = m * (gN b).factorization 2 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hdT : dTargetG b c m n p = rB * (m * (gN b).factorization 2 : ℕ) - d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_b5]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
            rw [hdT]
            exact (localPN_D_two_b hp2 hσw (j := (gN b).factorization 2) (k := m * (gN b).factorization 2) (by nlinarith) hb5J hcnJ).mono (by linarith only [d2_lb n])
        exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
      · have hb_nd := not_two_dvd_both hbc.symm hc2
        have hb5nd : ¬2 ∣ gN (b^m) := by
          rw [gN_pow]
          exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
        have hk : 1 ≤ (gN c).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
        have hprod : n ≤ n * (gN c).factorization 2 := by nlinarith
        have hfac_cn : (gN (c ^ n)).factorization p.val = n * (gN c).factorization 2 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hfac_b5 : (gN (b ^ m)).factorization p.val = 0 := by
          rw [hp2, Nat.factorization_eq_zero_of_not_dvd hb5nd]
        have hdT : dTargetG b c m n p = rC n * (n * (gN c).factorization 2 : ℕ) - d2 n := by
          unfold dTargetG
          rw [hfac_cn, hfac_b5]
          simp [hp2]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          have hcnJ : JExact ((σ (y e)) ^ 2) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - (3:ℝ)/2) := by
            rw [hy_emb e]
            refine (embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2).mono ?_
            split <;> linarith
          have hb5J : JExact ((σ (x e)) ^ 2) 0 (-1) := by
            rw [hx_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hb5nd
          rw [hdT]
          exact localPN_D_two_c hp2 hσw hn hprod hb5J hcnJ
        exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
    · -- p = 3
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_b5 : (gN (b ^ m)).factorization p.val = 2 * (m * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetG b c m n p =
            2 * rC n * (n * kc : ℕ) + 2 * rB * (m * kb : ℕ) - (19 / 110) := by
          unfold dTargetG
          rw [hfac_cn, hfac_b5]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rC n * ((n * 0 : ℕ) : ℝ) + 2 * rB * ((m * 0 : ℕ) : ℝ) - (19 / 110) ≤
                -19 / 110 := by norm_num
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit (by omega) hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd (by omega) hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := localPN_D_long_odd (by omega) hσw (k := m * kb) (by nlinarith [show 1 ≤ kb by omega])
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            split_ifs <;> unfold rB <;> linarith
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := localPN_D_short_odd (by omega) hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          refine hloc.mono ?_
          rw [hdT, hkb0]; unfold rB; norm_num [hp3] <;> linarith
      exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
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
          LocalPN p (σ w) (σ (A e)) (σ (B e)) (2 * rC n * (n * kc : ℕ) + 2 * rB * (m * kb : ℕ)) := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        simp only [A, B, map_add, map_sub]
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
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
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd hp2 hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := localPN_D_long_odd hp2 hσw (k := m * kb) (by nlinarith [show 1 ≤ kb by omega])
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
end GaussDSharp18
end

noncomputable section

namespace GaussDSharp18
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical


/-- Excludes lines through the origin, including after normalization by units. -/
def Free (p n : ℕ) : Prop :=
  ∀ (a b c : GaussianInt), 2 ≤ gN a → 2 ≤ gN b → 2 ≤ gN c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c → a^3+b^p=c^n →
      (a^3).re * (b^p).im - (a^3).im * (b^p).re ≠ 0


private lemma rat_add_i_eq_zero {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : (u : K) + (v : K) * i = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    have hneK : (v : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_eq : i = -((u / v : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK, div_eq_zero_iff]
      left; linear_combination h
    have hq : (u / v) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      have := congrArg (fun z : K => z ^ 2) hi_eq
      rw [hi, neg_sq] at this
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact this.symm
    nlinarith [sq_nonneg (u / v)]
  subst hv
  rw [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (α := K) (by simpa using h), rfl⟩

lemma same_line {K : Type*} [Field K] [CharZero K] {i : K} {hi : i ^ 2 = -1}
    {X Y : GaussianInt} {r : ℚ} (h : embG i hi X = (r : K) * embG i hi Y) :
    X.re * Y.im - X.im * Y.re = 0 := by
  rw [embG_apply, embG_apply] at h
  have hh : (((X.re : ℚ) - r * (Y.re : ℚ) : ℚ) : K) +
      (((X.im : ℚ) - r * (Y.im : ℚ) : ℚ) : K) * i = 0 := by
    push_cast
    linear_combination h
  obtain ⟨hr, ht⟩ := rat_add_i_eq_zero hi hh
  have zz : (X.re : ℚ) * Y.im - (X.im : ℚ) * Y.re = 0 := by
    linear_combination (Y.im : ℚ) * hr - (Y.re : ℚ) * ht
  exact_mod_cast zz

lemma free_right {A B C : GaussianInt} (he : A + B = C)
    (hf : A.re * B.im - A.im * B.re ≠ 0)
    {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    ¬ ∃ r : ℚ, r < 0 ∧ embG i hi B = (r : K) * embG i hi C := by
  rintro ⟨r, -, h⟩
  have e := same_line h
  rw [← he] at e
  change B.re * (A.im+B.im) - B.im * (A.re+B.re) = 0 at e
  apply hf
  linear_combination -e

lemma free_left {A B C : GaussianInt} (he : A + B = C)
    (hf : A.re * B.im - A.im * B.re ≠ 0)
    {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1) :
    ¬ ∃ r : ℚ, r < 0 ∧ embG i hi A = (r : K) * embG i hi C := by
  rintro ⟨r, -, h⟩
  have e := same_line h
  rw [← he] at e
  change A.re * (A.im+B.im) - A.im * (A.re+B.re) = 0 at e
  apply hf
  linear_combination e

/-- A two-variable inequality. U and V are powered norms. -/
def Estimate (r s x y U V : ℝ) : Prop :=
  s * log V + r * log U - x * log 2 - y * log 3 ≤
    log 2 / 2 + log (Real.sqrt U + Real.sqrt V) / 6 + log 3 / 4 - 0.3028927

theorem measured (a b c : GaussianInt) (m n : ℕ) (hm : 11 ≤ m) (hn : 7 ≤ n) (om : Odd m)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ m = c ^ n) (hf : Free m n) :
    Estimate rB (rC n) (d2 n) (19/110) (↑(gN b ^ m : ℕ)) (↑(gN c ^ n : ℕ)) := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    PairN.normalize om heqn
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
  have h := ineq_D hm hn ha0 hb0 hc0 hab'' hac'' hbc'' hreg heqn' (free_right heqn' hline)
  unfold Estimate
  rw [gN_pow, gN_pow] at h
  exact h

#print axioms measured

end GaussDSharp18


end

noncomputable section

namespace GaussDSharp18
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

variable {r s x y U V : ℝ}

lemma Estimate.swap (h : Estimate r s x y U V) : Estimate s r x y V U := by
  unfold Estimate at *
  rw [add_comm (r * log U), add_comm (Real.sqrt V)]
  exact h

def Charge (x y : ℝ) : ℝ :=
  (x + 1/2) * log 2 + (y + 1/4) * log 3 - 0.3028927

lemma Estimate.uniform (h : Estimate r s x y U V) (hu : 0 < U) (huv : U ≤ V) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + log 2 / 6 := by
  have hv := hu.trans_le huv
  have a := Real.sqrt_le_sqrt huv
  have b : Real.sqrt U + Real.sqrt V ≤ 2 * Real.sqrt V := by linarith
  have d := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_sqrt hv.le] at d
  unfold Estimate at h
  unfold Charge
  linarith only [d,h]

lemma Estimate.far (h : Estimate r s x y U V) (hu : 0 < U) (hv : 0 < V)
    (k : ℕ) (hl : log U + 2 * k * log 2 ≤ log V) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + (1 / 2^k) / 6 := by
  have t : Real.sqrt U ≤ (1 / 2^k) * Real.sqrt V := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by norm_num) (by positivity),log_one,log_pow,log_sqrt hu.le,log_sqrt hv.le]
    linarith
  have b : Real.sqrt U + Real.sqrt V ≤ (1 + 1 / 2^k) * Real.sqrt V := by linarith
  have d := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_sqrt hv.le] at d
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/2^k by positivity)
  unfold Estimate at h
  unfold Charge
  linarith only [h,e,d]


end GaussDSharp18

end

noncomputable section

namespace GaussCross18
open GaussCross (cross_away cross_three cross_two f2 j2 r2 w2)
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

/-! ### Section 5: Local estimates and global bounds for X-cover and D-cover -/

def rA : ℝ := 1.16925 / 24
def xTwoDef (a b : GaussianInt) : ℝ :=
  if Even ((gN a).factorization 2) ∧ Even ((gN b).factorization 2) then 0.277 else 151 / 440

def xTargetG (a b : GaussianInt) (p : Nat.Primes) : ℝ :=
  rA * ((gN (a ^ 3)).factorization p.val : ℝ) -
    (if p.val = 2 then xTwoDef a b else 0) -
    (if p.val = 3 then 9 / 110 else 0)

lemma sum_xTargetG (a b : GaussianInt) :
    HasPrimeSum (xTargetG a b)
      (rA * log (gN (a ^ 3) : ℝ) - xTwoDef a b * log 2 - (9 / 110) * log 3) := by
  have h := (((HasPrimeSum.factorization (gN (a ^ 3))).const_mul rA).sub
    (HasPrimeSum.two.const_mul (xTwoDef a b))).sub
    (HasPrimeSum.three.const_mul (9 / 110))
  refine h.congr fun p => ?_
  simp [xTargetG, mul_ite]

private def rot4 {K : Type*} [CommRing K] (i y : K) : Fin 4 → K
  | 0 => y
  | 1 => i * y
  | 2 => -y
  | 3 => -(i * y)

private lemma rot4_pow {K : Type*} [CommRing K] (i y : K) (hi : i ^ 2 = -1) (k : Fin 4) :
    rot4 i y k ^ 4 = y ^ 4 := by
  fin_cases k
  · rfl
  · simp only [rot4]; rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]; ring
  · simp only [rot4]; ring
  · simp only [rot4]; rw [neg_pow, show (-1 : K) ^ 4 = 1 by norm_num, one_mul, mul_pow,
        show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi]; ring

private lemma rot4_map {K L : Type*} [CommRing K] [CommRing L] (σ : K →+* L) (i y : K) (k : Fin 4) :
    σ (rot4 i y k) = rot4 (σ i) (σ y) k := by
  fin_cases k <;> simp [rot4]

private def orbitPN {p : Nat.Primes} (w i r : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ d0 d1 d2 d3 : ℝ,
    LocalPN p w (i * (1 + r)) (1 - r) d0 ∧
    LocalPN p w (i * (1 + i * r)) (1 - i * r) d1 ∧
    LocalPN p w (i * (1 + -r)) (1 - -r) d2 ∧
    LocalPN p w (i * (1 + -(i * r))) (1 - -(i * r)) d3 ∧
    g ≤ d0 + d1 + d2 + d3

private lemma orbitPN_neg {p : Nat.Primes} {w i r : PadicAlgCl p.val} {g : ℝ}
    (h : orbitPN (p := p) w i (-r) g) : orbitPN (p := p) w i r g := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  simp only [mul_neg, neg_neg] at h1 h2 h3
  exact ⟨d2, d3, d0, d1, h2, h3, h0, h1, by linarith⟩

private lemma orbitPN_i {p : Nat.Primes} {w i r : PadicAlgCl p.val} {g : ℝ}
    (hi : i ^ 2 = -1) (h : orbitPN (p := p) w i (i * r) g) : orbitPN (p := p) w i r g := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  rw [show i * (i * r) = -r by rw [← mul_assoc, ← sq, hi, neg_one_mul]] at h1 h3
  rw [neg_neg] at h3
  exact ⟨d3, d0, d1, d2, h3, h0, h1, h2, by linarith⟩

private lemma orbitPN_to_fin4 {p : Nat.Primes} {w i x y : PadicAlgCl p.val} {g : ℝ}
    (hx : VExact p.val x 0) (h : orbitPN (p := p) w i (y / x) g) :
    ∃ d : Fin 4 → ℝ, (∀ k, LocalPN p w (i * (x + rot4 i y k)) (x - rot4 i y k) (d k)) ∧
      g ≤ ∑ k : Fin 4, d k := by
  obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, hg⟩ := h
  refine ⟨![d0, d1, d2, d3], ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [rot4] using localPN_lift hx h0
    · have h1' : LocalPN p w (i * (1 + i * y / x)) (1 - i * y / x) d1 := by
        simpa [mul_div_assoc] using h1
      simpa [rot4] using localPN_lift hx h1'
    · have h2' : LocalPN p w (i * (1 + (-y) / x)) (1 - (-y) / x) d2 := by
        simpa [neg_div] using h2
      simpa [rot4] using localPN_lift hx h2'
    · have h3' : LocalPN p w (i * (1 + (-(i * y)) / x)) (1 - (-(i * y)) / x) d3 := by
        simpa [neg_div, mul_div_assoc] using h3
      simpa [rot4] using localPN_lift hx h3'
  · simp [Fin.sum_univ_four]; linarith

private lemma localPN_X_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) 0 0) (ht : VExact p.val (x ^ 4 - y ^ 4) 0) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hu := OrderTriple.fourth_unit hx hp2
  have hv := OrderTriple.fourth_unit hy hp2
  have hu2 : JExact (x ^ 2) 0 0 := by rw [sq]; simpa using hu.mul hu
  have hv2 : JExact (y ^ 2) 0 0 := by rw [sq]; simpa using hv.mul hv
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul] at ht
  obtain ⟨ha, hb⟩ := OrderTriple.unit_add_sub hu2 hv2 ht
  obtain ⟨hc, hd⟩ := OrderTriple.unit_add_sub hu hv hb.val
  have he : JExact (i * x) 0 0 := by simpa using (OrderTriple.i_jet hi hp2).mul hu
  have hf : VExact p.val ((i * x) ^ 2 - y ^ 2) 0 := by
    rw [mul_pow, hi, neg_one_mul, ← neg_add']; exact ha.val.neg
  have hg := (OrderTriple.unit_add_sub he hv hf).1
  apply localPN_zeros (by simpa using (OrderTriple.i_val hi).mul hc.val) hd.val
  intro z hz
  have hzu : JExact (z ^ 3) 0 0 := by
    rw [hz]; simpa using ((OrderTriple.i_jet hi hp2).mul hc).div hd
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hz, show i * (x + y) / (x - y) - 1 = (1 + i) * (i * x + y) / (x - y) by
        field_simp [hd.val.ne]; linear_combination -x * hi]
      simpa using ((OrderTriple.val_one_i hi (OrderTriple.two_unit hp2)).mul hg.val).div hd.val
    exact cross_three hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

private lemma localPN_X_off_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m) (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) m ((m : ℝ) - 1)) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy := hy.val.of_pow (by decide)
  have hpos : (0 : ℝ) < (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    simpa using (OrderTriple.i_val hi).mul (hvx.add_of_lt hvy.bound hpos)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound hpos
  have hr4 : JExact ((y / x) ^ 4) m ((m : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (by norm_num))
  have hr : JExact (y / x) ((m : ℝ) / 4) ((m : ℝ) / 4 - 1) := by
    have h4 : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [hp2] using (OrderTriple.four_val (p := p.val))
    simpa using hr4.of_pow h4
  have hr0 : JExact (y / x) ((m : ℝ) / 4) 0 := hr.mono (by linarith)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = i * (1 + y / x) / (1 - y / x) := by
    rw [hz]; field_simp [hvx.ne]
  have hzu : JExact (z ^ 3) 0 0 := by
    have h := OrderTriple.unit_quotient (r := y / x) (t := (m : ℝ) / 4) (d := 0) (v := 0) (L := 0)
      (by linarith) le_rfl hr0 (OrderTriple.two_unit hp2)
      (by simpa using OrderTriple.i_jet hi hp2) le_rfl (by norm_num) hzeq
    simpa using h
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hzeq, show i * (1 + y / x) / (1 - y / x) - 1 =
          ((i - 1) + (i + 1) * (y / x)) / (1 - y / x) by
        have h1ne : 1 - y / x ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
        field_simp [h1ne]; ring]
      have hi1 : VExact p.val (i - 1) 0 := by
        have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) (OrderTriple.two_unit hp2)
        have hneg := this.neg
        rw [show -(1 + -i) = i - 1 by ring] at hneg
        simpa using hneg
      have hnum : VExact p.val ((i - 1) + (i + 1) * (y / x)) 0 := by
        have hbd : VBound p.val ((i + 1) * (y / x)) ((m : ℝ) / 4) := by
          have hb1 : VBound p.val (i + 1) 0 :=
            (OrderTriple.i_val hi).bound.add VExact.one.bound
          simpa using hb1.mul hr.val.bound
        exact hi1.add_of_lt hbd (by linarith)
      simpa using hnum.div (VExact.one.sub_of_lt hr.val.bound (by linarith))
    exact cross_three hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

private lemma localPN_X_off_odd_swap {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 4 ≤ m) (hx : JExact (x ^ 4) m ((m : ℝ) - 1)) (hy : JExact (y ^ 4) 0 0) :
    LocalPN p w (i * (x + y)) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx := hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have hpos : (0 : ℝ) < (m : ℝ) / ((4 : ℕ) : ℝ) := by norm_num; linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    rw [add_comm]
    simpa using (OrderTriple.i_val hi).mul (hvy.add_of_lt hvx.bound hpos)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]
    exact (hvy.sub_of_lt hvx.bound hpos).neg
  have hr4 : JExact ((x / y) ^ 4) m ((m : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) ((m : ℝ) / 4) 0 := by
    have h4 : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [hp2] using (OrderTriple.four_val (p := p.val))
    exact (by simpa using hr4.of_pow h4 : JExact (x / y) ((m : ℝ) / 4) ((m : ℝ) / 4 - 1)).mono
      (by linarith)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = (-i) * (1 + x / y) / (1 - x / y) := by
    have h1ne : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
    rw [hz, eq_div_iff h1ne, div_mul_eq_mul_div, div_eq_iff hb.ne]
    field_simp [hvy.ne]; ring
  have hzu : JExact (z ^ 3) 0 0 := by
    have h := OrderTriple.unit_quotient (i := -i) (r := x / y) (t := (m : ℝ) / 4) (d := 0) (v := 0) (L := 0)
      (by linarith) le_rfl hr (OrderTriple.two_unit hp2)
      (by simpa using (OrderTriple.i_jet hi hp2).neg) le_rfl (by norm_num) hzeq
    simpa using h
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1 : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hzeq, show (-i) * (1 + x / y) / (1 - x / y) - 1 =
          ((-i - 1) + (1 - i) * (x / y)) / (1 - x / y) by
        have h1ne : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
        field_simp [h1ne]; ring]
      have hi1 : VExact p.val (-i - 1) 0 := by
        have := (OrderTriple.val_one_i hi (OrderTriple.two_unit hp2)).neg
        rw [show -(1 + i) = -i - 1 by ring] at this
        simpa using this
      have hnum : VExact p.val ((-i - 1) + (1 - i) * (x / y)) 0 := by
        have hbd : VBound p.val ((1 - i) * (x / y)) ((m : ℝ) / 4) := by
          have hb1 : VBound p.val (1 - i) 0 :=
            VExact.one.bound.sub (OrderTriple.i_val hi).bound
          simpa using hb1.mul hr.val.bound
        exact hi1.add_of_lt hbd (by linarith)
      simpa using hnum.div (VExact.one.sub_of_lt hr.val.bound (by linarith))
    exact cross_three hw hp3 hzu h1
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu
private lemma orbitPN_on_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w i r : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 1 ≤ k) (hr4 : JExact (r ^ 4 - 1) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1)) :
    orbitPN (p := p) w i r
      (1.16925 * k - (if p.val = 3 then 18 / 55 else 0)) := by
  have hm3 : 3 ≤ 3 * k := by omega
  have hmR : (3 : ℝ) ≤ (3 * k : ℕ) := by exact_mod_cast hm3
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hchosen : ∀ {r' : PadicAlgCl p.val},
      JExact (r' - 1) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1) →
      JExact (r' + 1) 0 (0 - 1) →
      orbitPN (p := p) w i r' (1.16925 * k - (if p.val = 3 then 18 / 55 else 0)) := by
    intro r' hr1 hr2
    have h1m : JExact (1 - r') (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1) := by
      rw [← neg_sub]; exact hr1.neg
    have h1p : JExact (1 + r') 0 (0 - 1) := add_comm r' 1 ▸ hr2
    have hfar : ∀ {s : PadicAlgCl p.val} {a b : ℝ},
        JExact (1 + s) a (a - 1) → JExact (1 - s) b (b - 1) →
        min a b = 0 → 3 ≤ |a - b| →
        LocalPN p w (i * (1 + s)) (1 - s) (if p.val = 3 then -9 / 110 else 0) := by
      intro s a b ha hb hmin hab
      have hi' : JExact i 0 (0 - 1) := OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
      have hia : JExact (i * (1 + s)) a (a - 1) := by simpa only [zero_add] using hi'.mul_loss ha
      refine localPN_given hia.val hb.val (r := if p.val = 3 then -9 / 110 else 0) ?_ (by simp [hmin])
      intro z hz
      have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact hia.div_loss hb
      by_cases hp3 : p.val = 3
      · simp only [hp3, ↓reduceIte]
        exact cross_away hw hp3 hzu hab
      · simp only [hp3, ↓reduceIte]
        have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := 0) hw hzu
          (fun h => (hp3 h).elim)
          (by simp [Shape.vd, Shape.wild, Shape.n, hp3])
          (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
        simpa using h
    have hfar0 := hfar h1p h1m (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
    have hfar2 : LocalPN p w (i * (1 + -r')) (1 - -r') (if p.val = 3 then -9 / 110 else 0) :=
      hfar (s := -r') (a := (3 * k : ℕ)) (b := 0)
        (by rw [← sub_eq_add_neg]; exact h1m) (by rw [sub_neg_eq_add]; exact h1p)
        (min_eq_right (by linarith)) (le_trans (by linarith) (le_abs_self _))
    obtain ⟨haT, hbT, hcT⟩ := OrderTriple.chart_X hi true h2u (by linarith) (by linarith) hr1
    obtain ⟨haF, hbF, hcF⟩ := OrderTriple.chart_X hi false h2u (by linarith) (by linarith) hr1
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg, zero_div] at haT hbT hcT haF hbF hcF
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      have hL3 : Neighbours.Lease3 (Neighbours.Bid p) (3 * k : ℕ)
          (if k = 1 then 1.030488 else 2.066245 + 0.45182 * ((3 * k : ℕ) - 5)) := by
        by_cases hk1 : k = 1
        · subst hk1; simp; exact Neighbours.tri_three le_rfl
        · simp only [hk1, ↓reduceIte]
          have h5 : (5 : ℝ) ≤ (3 * k : ℕ) := by exact_mod_cast (show 5 ≤ 3 * k by omega)
          exact Neighbours.tri_five h5 le_rfl
      obtain ⟨aS, aL, hbS, hbL, hsum⟩ := hL3
      have hloc3 : LocalPN p w (i * (1 + -(i * r'))) (1 - -(i * r')) (aS + 1 / 2) := by
        apply localPN_zeros haT hbT
        intro z hz
        have hch := Neighbours.chart_three hw hp3 (b := true) (by rwa [hz]) hmR
        rw [show OrderTriple.contact3 true (3 * k : ℕ) = (3 * k : ℕ) - 3 / 2 by
              norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
            show OrderTriple.extra true = 1 / 2 by rfl] at hch
        exact hch.net (by linarith) (by linarith) hbS le_rfl
      have hloc1 : LocalPN p w (i * (1 + i * r')) (1 - i * r') aL := by
        apply localPN_zeros haF hbF
        intro z hz
        have hzb : JBound (z ^ 3 - Shape.ε false) (3 * k : ℕ) ((3 * k : ℕ) - 1) := by
          rw [hz, Shape.ε]; simpa only [Bool.false_eq_true, ↓reduceIte] using hcF
        have hch := Neighbours.chart_three hw hp3 (b := false) hzb hmR
        rw [show OrderTriple.contact3 false (3 * k : ℕ) = (3 * k : ℕ) - 1 / 2 by
              simp [OrderTriple.contact3, OrderTriple.extra],
            show OrderTriple.extra false = 0 by rfl] at hch
        exact hch.net (by linarith) (by linarith) hbL (by linarith)
      refine ⟨-9 / 110, aL, -9 / 110, aS + 1 / 2, by simpa [hp3] using hfar0, hloc1,
        by simpa [hp3] using hfar2, hloc3, ?_⟩
      by_cases hk1 : k = 1
      · subst hk1; simp at hsum; linarith
      · simp only [hk1, ↓reduceIte] at hsum
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have h3k : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
        rw [h3k] at hsum
        linarith
    · simp only [hp3, ↓reduceIte]
      obtain ⟨aS, aL, hbS, hbL, hsum⟩ := Neighbours.lease_base (p := p) (3 * k) hm3
      have hloc3 : LocalPN p w (i * (1 + -(i * r'))) (1 - -(i * r')) aS := by
        apply localPN_zeros haT hbT
        intro z hz
        have hch := Neighbours.chart_ordinary hw hp3 (b := true) (by rwa [hz]) (by linarith)
        exact hch.net (by linarith) (by linarith) hbS (by linarith)
      have hloc1 : LocalPN p w (i * (1 + i * r')) (1 - i * r') aL := by
        apply localPN_zeros haF hbF
        intro z hz
        have hch := Neighbours.chart_ordinary hw hp3 (b := false)
          (by simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) _ _)) (by linarith)
        exact hch.net (by linarith) (by linarith) hbL (by linarith)
      have h3k : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
      rw [h3k] at hsum
      refine ⟨0, aL, 0, aS, by simpa [hp3] using hfar0, hloc1, by simpa [hp3] using hfar2, hloc3, ?_⟩
      linarith
  have hsq : ∀ {r' : PadicAlgCl p.val},
      JExact (r' ^ 2 - 1) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1) →
      orbitPN (p := p) w i r' (1.16925 * k - (if p.val = 3 then 18 / 55 else 0)) := by
    intro r' hr2
    rcases hr2.peel_sq_one h2u (by linarith) (by linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hchosen (by simpa using ha) (by simpa using hb)
    · apply orbitPN_neg
      exact hchosen (by rw [show -r' - 1 = -(r' + 1) by ring]; simpa using ha.neg)
        (by rw [show -r' + 1 = -(r' - 1) by ring]; simpa using hb.neg)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at hr4
  rcases hr4.peel_sq_one h2u (by linarith) (by linarith) with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact hsq (by simpa using ha)
  · apply orbitPN_i hi
    apply hsq
    rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
    simpa using ha.neg

private lemma localPN_X_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {j k : ℕ} (hk : 11 ≤ k) (hx : JExact (x ^ 4) 0 0)
    (hy : JExact (y ^ 4) ((k : ℕ) / 2 : ℝ) ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (i * (x + y)) (x - y) (-(if Even j then 9 / 110 else 151 / 440)) := by
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((k : ℝ) / 8) := by
    have h := hy.val.of_pow (by decide : 4 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hpos : (0 : ℝ) < (k : ℝ) / 8 := by linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    have h := (OrderTriple.i_val hi).mul (hvx.add_of_lt hvy.bound hpos)
    rwa [zero_add] at h
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound hpos
  let D : ℝ := if Even j then 1 else 3 / 2
  have hD_le : D ≤ 3 / 2 := by dsimp [D]; split <;> norm_num
  have hD_ge : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hr4 : JExact ((y / x) ^ 4) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0 : ℝ) - D ≤ 0 by linarith))
    rwa [sub_zero] at h
  have hr : JExact (y / x) ((k : ℝ) / 8) ((k : ℝ) / 8 - D - 2) := by
    have h := hr4.of_pow h4val
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  let L : ℝ := if Even j then 1 else 15 / 8
  have hL1 : 1 ≤ L := by dsimp [L]; split <;> norm_num
  have hLd : -L ≤ 1 + ((k : ℝ) / 8 - D - 2) := by
    dsimp [L, D]
    split_ifs with hev
    · obtain ⟨q, hq⟩ := hev
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith
    · linarith
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = i * (1 + y / x) / (1 - y / x) := by rw [hz]; field_simp [hvx.ne]
  have hiL : JExact i 0 (0 - L) :=
    (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
  have hzu : JExact (z ^ 3) 0 (-L) := by
    simpa using OrderTriple.unit_quotient hpos (by norm_num) hr h2val hiL (by linarith) hLd hzeq
  have hnet := cross_two hw hp hzu (by linarith)
  have hval : GaussCross.two (-L) = -(if Even j then 9 / 110 else 151 / 440) := by
    dsimp [L]; split <;> norm_num [GaussCross.two,w2,r2,j2,f2]
  rwa [hval] at hnet

private lemma localPN_X_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 4) 0 0) (hy : JExact (y ^ 4) 0 0)
    (hdiff : JExact (x ^ 4 - y ^ 4) ((3 * k : ℕ) / 2 : ℝ)
      ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    orbitPN (p := p) w i (y / x)
      (4 * (rA * (3 * k : ℕ) - (if Even k then 0.277 else 151 / 440))) := by
  have h3k : ((3 * k : ℕ) : ℝ) / 2 = 3 * (k : ℝ) / 2 := by push_cast; ring
  rw [h3k] at hdiff
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have h1i : VExact p.val (1 + i) (1 / 2) := OrderTriple.val_one_i hi h2val
  have h1ni : VExact p.val (1 - i) (1 / 2) := by
    have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) h2val
    simpa [sub_eq_add_neg] using this
  let r := y / x
  let D : ℝ := if Even k then 1 else 3 / 2
  have hD_le : D ≤ 3 / 2 := by dsimp [D]; split <;> norm_num
  have hD_ge : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hr4_unit : JExact (r ^ 4) 0 0 := by rw [div_pow]; simpa using hy.div hx
  have h1mr4 : JExact (r ^ 4 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) := by
    have heq : r ^ 4 - 1 = -(x ^ 4 - y ^ 4) / x ^ 4 := by
      dsimp [r]; rw [div_pow, neg_sub, sub_div, div_self hx.val.ne]
    rw [heq]
    have h := hdiff.neg.div_loss (hx.mono (show (0 : ℝ) - D ≤ 0 by linarith))
    rwa [sub_zero] at h
  have hr_unit : VExact p.val r 0 := by simpa using hr4_unit.val.of_pow (by decide)
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    simp only [hnotE, ↓reduceIte, Nat.cast_one, mul_one] at h1mr4 ⊢
    have hD1 : D = 3 / 2 := by simp [D]
    rw [hD1] at h1mr4
    have hall_38 : ∀ s : PadicAlgCl p.val, s ^ 4 = r ^ 4 → VExact p.val (1 - s) (3 / 8) := by
      intro s hs4
      have hprod : VExact p.val ((1 - s) * (1 + s) * (1 - i * s) * (1 + i * s)) (3 / 2) := by
        have heq : (1 - s) * (1 + s) * (1 - i * s) * (1 + i * s) = -(r ^ 4 - 1) := by
          rw [← hs4]; linear_combination -(1 - s ^ 2) * s ^ 2 * hi
        rw [heq]; exact h1mr4.val.neg
      have hne0 : 1 - s ≠ 0 := fun e => hprod.ne (by simp [e])
      obtain ⟨v, hv⟩ := VExact.exists (p := p.val) hne0
      have hlt_half : v < 1 / 2 := by
        by_contra! hge
        have hb1 : VBound p.val (1 - s) (1 / 2) := hv.bound.mono hge
        have hb2 : VBound p.val (1 + s) (1 / 2) := by
          rw [show 1 + s = 2 - (1 - s) by ring]
          exact (h2val.bound.mono (by norm_num)).sub hb1
        have hb3 : VBound p.val (1 - i * s) (1 / 2) := by
          rw [show 1 - i * s = (1 - i) + i * (1 - s) by ring]
          exact h1ni.bound.add (by simpa using (OrderTriple.i_val hi).bound.mul hb1)
        have hb4 : VBound p.val (1 + i * s) (1 / 2) := by
          rw [show 1 + i * s = (1 + i) - i * (1 - s) by ring]
          exact h1i.bound.sub (by simpa using (OrderTriple.i_val hi).bound.mul hb1)
        have htot := (((hb1.mul hb2).mul hb3).mul hb4)
        have hle := hprod.bound_iff.mp htot
        norm_num at hle
      have hv2 : VExact p.val (1 + s) v := by
        rw [show 1 + s = -(1 - s) + 2 by ring]
        exact hv.neg.add_of_lt h2val.bound (by linarith)
      have hv3 : VExact p.val (1 - i * s) v := by
        have h3 : VExact p.val (i * (1 - s)) v := by simpa using (OrderTriple.i_val hi).mul hv
        rw [show 1 - i * s = i * (1 - s) + (1 - i) by ring]
        exact h3.add_of_lt h1ni.bound hlt_half
      have hv4 : VExact p.val (1 + i * s) v := by
        have h4 : VExact p.val (-(i * (1 - s))) v := by simpa using ((OrderTriple.i_val hi).mul hv).neg
        rw [show 1 + i * s = -(i * (1 - s)) + (1 + i) by ring]
        exact h4.add_of_lt h1i.bound hlt_half
      have hsum := (((hv.mul hv2).mul hv3).mul hv4).unique hprod
      rwa [show v = 3 / 8 by linarith] at hv
    have hrJ : JExact r 0 (-2) := by
      have := (show JExact (r ^ 4) 0 (0 - 0) by simpa using hr4_unit).of_pow h4val
      simpa using this
    have hpt : ∀ s : PadicAlgCl p.val, s ^ 4 = r ^ 4 → JExact s 0 (-2) →
        LocalPN p w (i * (1 + s)) (1 - s) (1 / 8 - 3 / 10) := by
      intro s hs4 hsJ
      have h1ms := hall_38 s hs4
      have h1ps : VExact p.val (1 + s) (3 / 8) := by
        simpa [sub_neg_eq_add] using hall_38 (-s) (by rw [neg_pow, show (-1 : PadicAlgCl p.val) ^ 4 = 1 by norm_num, one_mul, hs4])
      have hia : VExact p.val (i * (1 + s)) (3 / 8) := by
        simpa using (OrderTriple.i_val hi).mul h1ps
      refine localPN_given hia h1ms (r := -3 / 10) ?_ (by norm_num)
      intro z hz
      have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
      have h2s : JExact (2 * s) 1 (-1) := by
        have h := h2J.mul hsJ
        rw [add_zero] at h
        exact h.mono (le_min (by norm_num) (by norm_num))
      have h1msJ : JExact (1 - s) (3 / 8) (-2) :=
        ((JExact.one.bound.mono le_rfl (by norm_num)).sub hsJ.bound).exact h1ms
      have hq : JExact (2 * s / (1 - s)) (5 / 8) (-7 / 4) := by
        have h := h2s.div h1msJ
        rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num] at h
        exact h.mono (le_min (by norm_num) (by norm_num))
      have h1q : JExact (1 + 2 * s / (1 - s)) 0 (-7 / 4) :=
        (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
      have hiJ : JExact i 0 (-1) := by
        simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
      have hzu : JExact (z ^ 3) 0 (-7 / 4) := by
        rw [hz, show i * (1 + s) / (1 - s) = i * (1 + 2 * s / (1 - s)) by
          field_simp [h1ms.ne]; ring]
        simpa using (hiJ.mul h1q).mono (by norm_num)
      have hnet := cross_two hw hp hzu (by norm_num)
      convert hnet using 1; norm_num [GaussCross.two,w2,r2,j2,f2]
    have hiJ : JExact i 0 (-1) := by
      simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
    have hirJ : JExact (i * r) 0 (-2) := by
      simpa using (hiJ.mul hrJ).mono (by norm_num)
    refine ⟨1 / 8 - 3 / 10, 1 / 8 - 3 / 10, 1 / 8 - 3 / 10, 1 / 8 - 3 / 10,
      hpt r rfl hrJ,
      hpt (i * r) (by calc (i * r) ^ 4 = (i ^ 2) ^ 2 * r ^ 4 := by ring
                           _ = r ^ 4 := by rw [hi]; ring) hirJ,
      hpt (-r) (by rw [neg_pow]; norm_num) hrJ.neg,
      hpt (-(i * r)) (by calc (-(i * r)) ^ 4 = (i ^ 2) ^ 2 * r ^ 4 := by ring
                              _ = r ^ 4 := by rw [hi]; ring) hirJ.neg,
      ?_⟩
    unfold rA; norm_num
  · by_cases hk2 : k = 2
    · subst hk2
      have hE2 : Even (2 : ℕ) := ⟨1, rfl⟩
      simp only [hE2, ↓reduceIte, Nat.cast_ofNat] at h1mr4 ⊢
      have hD2 : D = 1 := by simp [D]
      rw [hD2] at h1mr4
      norm_num at h1mr4
      have hsq_case : ∀ s : PadicAlgCl p.val, JExact (s ^ 2 - 1) 2 1 →
          orbitPN (p := p) w i s (4 * (rA * (3 * 2 : ℕ) - 0.277)) := by
        intro s hs2
        have hv1 : VExact p.val (1 - s) 1 ∧ VExact p.val (1 + s) 1 := by
          have hprod : VExact p.val ((1 - s) * (1 + s)) 2 := by
            rw [show (1 - s) * (1 + s) = -(s ^ 2 - 1) by ring]; exact hs2.val.neg
          obtain ⟨v, hv⟩ := VExact.exists (p := p.val) (left_ne_zero_of_mul hprod.ne)
          have hveq : v = 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hv2 : VExact p.val (1 + s) v := by
                rw [show 1 + s = -(1 - s) + 2 by ring]; exact hv.neg.add_of_lt h2val.bound hlt
              have := (hv.mul hv2).unique hprod
              linarith
            · have hv2 : VExact p.val (1 + s) 1 := by
                rw [show 1 + s = 2 - (1 - s) by ring]; exact h2val.sub_of_lt hv.bound hgt
              have := (hv.mul hv2).unique hprod
              linarith
          subst hveq
          refine ⟨hv, ?_⟩
          have hv2 := hprod.div hv
          rw [mul_div_cancel_left₀ _ hv.ne] at hv2
          rwa [show (2 : ℝ) - 1 = 1 by norm_num] at hv2
        have hs2J : JExact (s ^ 2) 0 0 := by
          have h := JExact.one.add_of_lt hs2.bound (by norm_num : (0 : ℝ) < 2)
          rw [add_sub_cancel] at h
          exact h.mono (by norm_num)
        have hsJ : JExact s 0 (-1) := by simpa using OrderTriple.root_square hs2J
        have hiJ : JExact i 0 (-1) := by
          simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
        have hisJ : JExact (i * s) 0 (-1) := by
          simpa using (show JExact i 0 (0 - 1) by simpa using hiJ).mul_loss
            (show JExact s 0 (0 - 1) by simpa using hsJ)
        have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
        have hfar_k2 : ∀ t : PadicAlgCl p.val, VExact p.val (1 - t) 1 → VExact p.val (1 + t) 1 →
            JExact t 0 (-1) → LocalPN p w (i * (1 + t)) (1 - t) (1 / 3 - 17 / 44) := by
          intro t h1mt h1pt htJ
          have hia : VExact p.val (i * (1 + t)) 1 := by simpa using (OrderTriple.i_val hi).mul h1pt
          refine localPN_given hia h1mt (r := -17 / 44) ?_ (by norm_num)
          intro z hz
          have h2t : JExact (2 * t) 1 0 := by
            have h := h2J.mul htJ; rw [add_zero] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1mtJ : JExact (1 - t) 1 (-1) :=
            ((JExact.one.bound.mono le_rfl (by norm_num)).sub htJ.bound).exact h1mt
          have hq : JExact (2 * t / (1 - t)) 0 (-2) := by
            have h := h2t.div h1mtJ; rw [sub_self] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1q : JExact (1 + 2 * t / (1 - t)) 0 (-2) := by
            have hv0 : VExact p.val (1 + 2 * t / (1 - t)) 0 := by
              have : 1 + 2 * t / (1 - t) = (1 + t) / (1 - t) := by field_simp [h1mt.ne]; ring
              rw [this]; simpa using h1pt.div h1mt
            exact ((JExact.one.bound.mono le_rfl (by norm_num)).add hq.bound).exact hv0
          have hzu : JExact (z ^ 3) 0 (-2) := by
            rw [hz, show i * (1 + t) / (1 - t) = i * (1 + 2 * t / (1 - t)) by
              field_simp [h1mt.ne]; ring]
            simpa using (hiJ.mul h1q).mono (by norm_num)
          have hnet := cross_two hw hp hzu (by norm_num)
          convert hnet using 1; norm_num [GaussCross.two,w2,r2,j2,f2]
        have hmid_k2 : ∀ t : PadicAlgCl p.val, VExact p.val (1 - t) (1 / 2) →
            VExact p.val (1 + t) (1 / 2) → JExact t 0 (-1) →
            LocalPN p w (i * (1 + t)) (1 - t) (1 / 6 - 9 / 110) := by
          intro t h1mt h1pt htJ
          have hia : VExact p.val (i * (1 + t)) (1 / 2) := by
            simpa using (OrderTriple.i_val hi).mul h1pt
          refine localPN_given hia h1mt (r := -9 / 110) ?_ (by norm_num)
          intro z hz
          have h2t : JExact (2 * t) 1 0 := by
            have h := h2J.mul htJ; rw [add_zero] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1mtJ : JExact (1 - t) (1 / 2) (-1) :=
            ((JExact.one.bound.mono le_rfl (by norm_num)).sub htJ.bound).exact h1mt
          have hq : JExact (2 * t / (1 - t)) (1 / 2) (-1) := by
            have h := h2t.div h1mtJ; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
            exact h.mono (le_min (by norm_num) (by norm_num))
          have h1q : JExact (1 + 2 * t / (1 - t)) 0 (-1) :=
            (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
          have hzu : JExact (z ^ 3) 0 (-1) := by
            rw [hz, show i * (1 + t) / (1 - t) = i * (1 + 2 * t / (1 - t)) by
              field_simp [h1mt.ne]; ring]
            simpa using (hiJ.mul h1q).mono (by norm_num)
          have hnet := cross_two hw hp hzu (by norm_num)
          convert hnet using 1; norm_num [GaussCross.two,w2,r2,j2,f2]
        have h1m_is : VExact p.val (1 - i * s) (1 / 2) := by
          rw [show 1 - i * s = (1 - i) + i * (1 - s) by ring]
          exact h1ni.add_of_lt (by simpa using (OrderTriple.i_val hi).bound.mul hv1.1.bound) (by norm_num)
        have h1p_is : VExact p.val (1 + i * s) (1 / 2) := by
          rw [show 1 + i * s = (1 + i) - i * (1 - s) by ring]
          exact h1i.sub_of_lt (by simpa using (OrderTriple.i_val hi).bound.mul hv1.1.bound) (by norm_num)
        refine ⟨1 / 3 - 17 / 44, 1 / 6 - 9 / 110, 1 / 3 - 17 / 44, 1 / 6 - 9 / 110,
          hfar_k2 s hv1.1 hv1.2 hsJ,
          hmid_k2 (i * s) h1m_is h1p_is hisJ,
          hfar_k2 (-s) (by simpa [sub_neg_eq_add] using hv1.2)
            (by simpa [← sub_eq_add_neg] using hv1.1) hsJ.neg,
          hmid_k2 (-(i * s)) (by simpa [sub_neg_eq_add] using h1p_is)
            (by simpa [← sub_eq_add_neg] using h1m_is) hisJ.neg,
          ?_⟩
        unfold rA; norm_num
      have h1mr4' : JExact ((r ^ 2) ^ 2 - 1) 3 (3 - 1) := by
        rw [← pow_mul, show 2 * 2 = 4 by decide]; norm_num; exact h1mr4
      rcases h1mr4'.peel_sq_one h2val (by norm_num) (by norm_num) with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hsq_case r (by norm_num at ha; exact ha)
      · apply orbitPN_i hi
        apply hsq_case (i * r)
        rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
        norm_num at ha; exact ha.neg
    · -- k >= 3
      have hk3 : 3 ≤ k := by omega
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hpeel : ∀ {s : PadicAlgCl p.val} {m : ℝ},
          JExact (s ^ 2 - 1) m (m - D) → D + 1 < m →
          (JExact (s - 1) (m - 1) (m - 1 - D) ∧ JExact (s + 1) 1 0) ∨
          (JExact (s + 1) (m - 1) (m - 1 - D) ∧ JExact (s - 1) 1 0) := by
        intro s m hs hm
        have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
        have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) m (m - D) →
            ‖t - 1‖ ≤ ‖t + 1‖ → JExact (t - 1) (m - 1) (m - 1 - D) ∧ JExact (t + 1) 1 0 := by
          intro t ht hle
          have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
            rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (by rw [norm_neg, max_eq_left hle])
          have hnear : VBound p.val (t - 1) (m - 1) := by
            apply h2val.cancel_left
            rw [add_sub_cancel]
            apply ht.val.bound.of_norm_le
            rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
            exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
          have htp : VExact p.val (t + 1) 1 := by
            rw [show t + 1 = 2 + (t - 1) by ring]
            exact h2val.add_of_lt hnear (by linarith)
          have htm : VExact p.val (t - 1) (m - 1) := by
            have h := ht.val.div htp
            rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by
              have := htp.ne; field_simp; ring] at h
            exact h
          have hjb : JBound (t - 1) (m - D) (m - D - 1) := by
            have h1 := (ht.bound.mono (by linarith : m - D + 1 ≤ m) (by linarith)).peel_one
              (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
              le_rfl (hnear.mono (by linarith)) (by linarith)
            simpa only [add_sub_cancel_right] using h1
          have htmJ : JExact (t - 1) (m - 1) (m - 1 - D) :=
            ((hjb.tighten htm.bound).mono le_rfl (by linarith)).exact htm
          have htpJ : JExact (t + 1) 1 0 := by
            have h2J : JBound (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).tighten h2val.bound
            have hsumJ := h2J.add (htmJ.bound.mono (by linarith) (by linarith))
            rw [show (2 : PadicAlgCl p.val) + (t - 1) = t + 1 by ring] at hsumJ
            exact hsumJ.exact htp
          exact ⟨htmJ, htpJ⟩
        rcases le_total ‖s - 1‖ ‖s + 1‖ with hle | hle
        · exact Or.inl (haux s hs hle)
        · right
          have h := haux (-s) (by rwa [neg_sq])
            (by rw [show -s - 1 = -(s + 1) by ring, show -s + 1 = -(s - 1) by ring,
                norm_neg, norm_neg]; exact hle)
          exact ⟨by rw [show s + 1 = -(-s - 1) by ring]; exact h.1.neg,
                 by rw [show s - 1 = -(-s + 1) by ring]; exact h.2.neg⟩
      have hchosen : ∀ {s : PadicAlgCl p.val},
          JExact (s - 1) (3 * (k : ℝ) / 2 - 2) (3 * (k : ℝ) / 2 - 2 - D) →
          JExact (s + 1) 1 0 →
          orbitPN (p := p) w i s (4 * (rA * (3 * k : ℕ) - (if Even k then 0.277 else 151 / 440))) := by
        intro s hs1 hsp1
        have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
        have h1ms : JExact (1 - s) (3 * (k : ℝ) / 2 - 2) (3 * (k : ℝ) / 2 - 2 - D) := by
          rw [← neg_sub]; exact hs1.neg
        have h1ps : JExact (1 + s) 1 (1 - D) := (add_comm s 1 ▸ hsp1).mono (by linarith)
        have hfar : ∀ {t : PadicAlgCl p.val} {a b : ℝ},
            JExact (1 + t) a (a - D) → JExact (1 - t) b (b - D) →
            min a b = 1 → |a - b| = 3 * (k : ℝ) / 2 - 3 →
            LocalPN p w (i * (1 + t)) (1 - t) (1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) := by
          intro t a b ha hb hmin hab
          have hiJ : JExact i 0 (0 - D) :=
            (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
          have hia : JExact (i * (1 + t)) a (a - D) := by simpa only [zero_add] using hiJ.mul_loss ha
          refine localPN_given hia.val hb.val (r := 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) ?_ (by rw [hmin]; linarith)
          intro z hz
          have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by rw [hz]; exact hia.div_loss hb
          refine net_off_pn (p := p) (m := a - b) (D := D)
            (d := min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) hw hzu (fun h => by omega)
            (le_trans (min_le_left _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp]))
            (le_trans (min_le_right _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp, hab]))
        have hfar0 := hfar h1ps h1ms (min_eq_left (by linarith)) (by
          rw [abs_of_nonpos (by linarith)]; ring)
        have hfar2 : LocalPN p w (i * (1 + -s)) (1 - -s)
            (1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3)) :=
          hfar (t := -s) (a := 3 * (k : ℝ) / 2 - 2) (b := 1)
            (by rw [← sub_eq_add_neg]; exact h1ms) (by rw [sub_neg_eq_add]; exact h1ps)
            (min_eq_right (by linarith)) (by rw [abs_of_nonneg (by linarith)]; ring)
        let meff : ℝ := 3 * (k : ℝ) / 2 - 2 - (D - 1)
        have hmeff_ge2 : 2 ≤ meff := by dsimp [meff, D]; split <;> linarith
        have hmeff_le : meff ≤ 3 * (k : ℝ) / 2 - 2 := by dsimp [meff, D]; split <;> linarith
        have hs1_bd : JBound (s - 1) meff (meff - 1) :=
          hs1.bound.mono hmeff_le (by dsimp [meff]; linarith)
        have hturn : ∀ j : Bool,
            VExact p.val (i * (1 + -Shape.ε j * i * s)) (1 / 2) ∧
            VExact p.val (1 - -Shape.ε j * i * s) (1 / 2) ∧
            JBound (i * (1 + -Shape.ε j * i * s) / (1 - -Shape.ε j * i * s) - Shape.ε j)
              meff (meff - 1) := by
          intro j
          have he : (Shape.ε j : PadicAlgCl p.val) ^ 2 = 1 := by cases j <;> simp [Shape.ε]
          have h1 : VExact p.val (1 + -Shape.ε j * i * s) (1 / 2) :=
            OrderTriple.turn_val (by rw [mul_pow, neg_sq, he, hi, one_mul]) h2val hs1.val
              (by linarith)
          have h2 : VExact p.val (1 - -Shape.ε j * i * s) (1 / 2) := by
            rw [sub_eq_add_neg, ← neg_mul]
            exact OrderTriple.turn_val (by rw [neg_sq, mul_pow, neg_sq, he, hi, one_mul])
              h2val hs1.val (by linarith)
          refine ⟨by simpa using (OrderTriple.i_val hi).mul h1, h2, ?_⟩
          let q := (s - 1) / 2
          have heq : s = 1 + 2 * q := by unfold q; ring
          have hq := hs1_bd.div_loss (JExact.two_of h2val)
          have hq0 : JBound q 0 (0 - 1) := hq.mono (by linarith) (by linarith)
          have h1q : JBound (1 + q) 0 (0 - 1) := (JExact.one.bound.mono le_rfl (by norm_num)).add hq0
          have h2q : JBound (2 * q) meff (meff - 1) := by
            rw [show 2 * q = s - 1 by unfold q; ring]; exact hs1_bd
          have h4 : JBound (2 * q * (1 + q)) meff (meff - 1) := by
            simpa only [add_zero] using h2q.mul_loss h1q
          have hd : JExact (1 + 2 * q * (1 + q)) 0 (0 - 1) :=
            (JExact.one.add_of_lt h4 (by linarith)).mono (le_min (by norm_num) (by linarith))
          have hi' : JBound i 0 (0 - 1) :=
            (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).bound
          have heJ : JBound (Shape.ε j : PadicAlgCl p.val) 0 (0 - 1) := by
            cases j
            · simpa [Shape.ε] using JExact.one.neg.bound.mono le_rfl (by norm_num)
            · simpa [Shape.ε] using JExact.one.bound.mono le_rfl (by norm_num)
          have h5 : JBound (i * (1 + q) + Shape.ε j * q) 0 (0 - 1) := by
            simpa only [add_zero] using (hi'.mul_loss h1q).add (heJ.mul_loss hq0)
          have hne_t : 1 - -Shape.ε j * i * (1 + 2 * q) ≠ 0 := by rw [← heq]; exact h2.ne
          rw [heq, OrderTriple.turn_formula hi he hd.val.ne hne_t]
          simpa only [add_zero, sub_zero] using (h2q.neg.mul_loss h5).div_loss hd
        obtain ⟨haT, hbT, hcT⟩ := hturn true
        obtain ⟨haF, hbF, hcF⟩ := hturn false
        simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] at haT hbT hcT haF hbF hcF
        have hloc_active : ∃ aS aL : ℝ,
            LocalPN p w (i * (1 + -(i * s))) (1 - -(i * s)) (aS + 1 / 6) ∧
            LocalPN p w (i * (1 + i * s)) (1 - i * s) (aL + 1 / 6) ∧
            (if k = 3 then 0.249024 else if k = 4 then 1.6603 else 2.13706 + 0.45182 * (meff - 5)) ≤ aS + aL := by
          by_cases hk3' : k = 3
          · refine ⟨0.249024, 0, ?_, ?_, by simp [hk3']⟩
            · refine localPN_given haT hbT (r := 0.249024) ?_ (by norm_num)
              intro z hz
              have hzb : JBound (z ^ 3 - 1) (3 / 2) (3 / 2 - 1) :=
                (by rwa [hz] : JBound (z ^ 3 - 1) meff (meff - 1)).mono (by linarith) (by linarith)
              have hch := Neighbours.chart_ordinary hw (by omega) (b := true) hzb (by norm_num)
              rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] at hch
              exact hch.net (by norm_num) (by norm_num)
                (Neighbours.Bid.of_income (by norm_num) Neighbours.baseS3) (by norm_num)
            · refine localPN_given haF hbF (r := 0) ?_ (by norm_num)
              intro z hz
              have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
                simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) meff (meff - 1))
              have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
              have hbid0 : Neighbours.Bid p (Shape.hex.weightLog false) meff (meff - 1) 0 := by
                apply Neighbours.Bid.of_income (w := 0) le_rfl
                unfold Neighbours.income
                rw [OrderTriple.cut_zero (by norm_num) (by norm_num),
                    OrderTriple.cut_zero (by norm_num) (by norm_num),
                    OrderTriple.cut_zero (by norm_num) (by norm_num),
                    OrderTriple.cut_zero (by norm_num) (by norm_num),
                    min_eq_left (by linarith : (0 : ℝ) ≤ meff),
                    min_eq_left (by linarith : (0 : ℝ) ≤ meff - 1),
                    min_eq_left (by linarith : (0 : ℝ) ≤ 2 * meff - (meff - 1))]
                norm_num
              exact hch.net (by linarith) (by linarith) hbid0 (by norm_num)
          · by_cases hk4 : k = 4
            · have hme4 : meff = 4 := by
                subst hk4; dsimp [meff, D]; have hE4 : Even (4 : ℕ) := ⟨2, rfl⟩
                simp only [hE4, ↓reduceIte]; norm_num
              obtain ⟨aS, aL, hbS, hbL, hsum⟩ := Neighbours.lease_four (p := p) (g := 1.6603) le_rfl
              refine ⟨aS, aL, ?_, ?_, by simp [hk4]; exact hsum⟩
              · refine localPN_given haT hbT (r := aS) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := true)
                  (by rw [hme4] at hcT; rwa [hz]) (by norm_num)
                exact hch.net (by norm_num) (by norm_num) hbS (by norm_num)
              · refine localPN_given haF hbF (r := aL) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := false)
                  (by rw [hme4] at hcF; simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) 4 (4 - 1)))
                  (by norm_num)
                exact hch.net (by norm_num) (by norm_num) hbL (by norm_num)
            · have hk5 : 5 ≤ k := by omega
              have hk5R : (5 : ℝ) ≤ k := by exact_mod_cast hk5
              have hme5 : 5 ≤ meff := by dsimp [meff, D]; split <;> linarith
              obtain ⟨aS, aL, hbS, hbL, hsum⟩ :=
                Neighbours.lease_five (p := p) hme5 (g := 2.13706 + 0.45182 * (meff - 5)) le_rfl
              refine ⟨aS, aL, ?_, ?_, by simp [hk3', hk4]; exact hsum⟩
              · refine localPN_given haT hbT (r := aS) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := true)
                  (by rwa [hz]) (by linarith)
                exact hch.net (by linarith) (by linarith) hbS (by norm_num)
              · refine localPN_given haF hbF (r := aL) ?_ (by norm_num)
                intro z hz
                have hch := Neighbours.chart_ordinary hw (by omega) (b := false)
                  (by simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) meff (meff - 1)))
                  (by linarith)
                exact hch.net (by linarith) (by linarith) hbL (by norm_num)
        obtain ⟨aS, aL, hloc3, hloc1, hact⟩ := hloc_active
        refine ⟨1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3), aL + 1 / 6,
          1 / 3 + 19 / 55 * min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3), aS + 1 / 6,
          hfar0, hloc1, hfar2, hloc3, ?_⟩
        by_cases hk3' : k = 3
        · subst hk3'
          have hnotE : ¬ Even (3 : ℕ) := by decide
          have hD3 : D = 3 / 2 := by simp [D, hnotE]
          simp only [hnotE, ↓reduceIte, hD3] at hact ⊢
          norm_num [rA] at hact ⊢; linarith
        · by_cases hk4 : k = 4
          · subst hk4
            have hE4 : Even (4 : ℕ) := ⟨2, rfl⟩
            have hD4 : D = 1 := by simp [D, hE4]
            simp only [hk3', ↓reduceIte, hE4, hD4] at hact ⊢
            norm_num [rA] at hact ⊢; linarith
          · have hk5 : 5 ≤ k := by omega
            have hk5R : (5 : ℝ) ≤ k := by exact_mod_cast hk5
            have hmin0 : min 0 (-D + (3 * (k : ℝ) / 2 - 3) / 3) = 0 :=
              min_eq_left (by dsimp [D]; split <;> linarith)
            rw [hmin0, mul_zero, add_zero]
            simp only [hk3', hk4, ↓reduceIte] at hact
            have h3kR : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
            rw [h3kR]
            unfold rA
            dsimp [meff, D] at hact ⊢
            split_ifs at hact ⊢ <;> linarith
      have hsq_step : ∀ {s : PadicAlgCl p.val},
          JExact (s ^ 2 - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) →
          orbitPN (p := p) w i s (4 * (rA * (3 * k : ℕ) - (if Even k then 0.277 else 151 / 440))) := by
        intro s hs2
        rcases hpeel hs2 (by dsimp [D]; split <;> linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hchosen (by simpa [show 3 * (k : ℝ) / 2 - 1 - 1 = 3 * (k : ℝ) / 2 - 2 by ring] using ha) hb
        · apply orbitPN_neg
          exact hchosen
            (by rw [show -s - 1 = -(s + 1) by ring]
                simpa [show 3 * (k : ℝ) / 2 - 1 - 1 = 3 * (k : ℝ) / 2 - 2 by ring] using ha.neg)
            (by rw [show -s + 1 = -(s - 1) by ring]; exact hb.neg)
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at h1mr4
      rcases hpeel h1mr4 (by dsimp [D]; split <;> linarith) with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hsq_step ha
      · apply orbitPN_i hi
        apply hsq_step
        rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
        exact ha.neg

open GaussPNSeven (Regular)
open PairN

private lemma localPN_X_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w i x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {m : ℕ} (hm : 7 ≤ m)
    (hx : JExact (x ^ 4) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3 / 2))
    (hy : JExact (y ^ 4) 0 (-1)) :
    LocalPN p w (i * (x + y)) (x - y) (-(0.277)) := by
  have hmR : (7:ℝ) ≤ m := by exact_mod_cast hm
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h4val : VExact p.val ((4 : ℕ) : PadicAlgCl p.val) 2 := by
    simpa [hp] using (OrderTriple.four_val (p := p.val))
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have hvx : VExact p.val x ((m : ℝ) / 8) := by
    have h := hx.val.of_pow (by decide : 4 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hpos : (0 : ℝ) < (m : ℝ) / 8 := by linarith
  have ha : VExact p.val (i * (x + y)) 0 := by
    have h := (OrderTriple.i_val hi).mul (hvy.add_of_lt hvx.bound hpos)
    rwa [zero_add, add_comm y x] at h
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]
    exact (hvy.sub_of_lt hvx.bound hpos).neg
  have hr4 : JExact ((x / y) ^ 4) ((m : ℝ) / 2) ((m:ℝ) / 2 - 3/2) := by
    rw [div_pow]
    have h := hx.div_loss (hy.mono (show (0:ℝ) - 3/2 ≤ -1 by norm_num))
    rwa [sub_zero] at h
  have hr : JExact (x / y) ((m : ℝ) / 8) ((m:ℝ) / 8 - 3/2 - 2) := by
    have h := hr4.of_pow h4val
    rwa [Nat.cast_ofNat, div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 = (-i) * (1 + x / y) / (1 - x / y) := by
    rw [hz]
    have h0 : y - x ≠ 0 := (hvy.sub_of_lt hvx.bound hpos).ne
    have h1 : 1 - x / y ≠ 0 := (VExact.one.sub_of_lt hr.val.bound hpos).ne
    field_simp [hvy.ne, hb.ne, h0, h1]
    <;> ring
  have hiL : JExact (-i) 0 (0 - 13/8) :=
    ((OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by norm_num)).neg
  have hzu : JExact (z ^ 3) 0 (-(13/8)) := by
    have hld : -(13/8:ℝ) ≤ 1 + ((m:ℝ)/8 - 3/2 - 2) := by linarith
    simpa using OrderTriple.unit_quotient hpos (by norm_num) hr h2val hiL (by norm_num) hld hzeq
  obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := cross_two hw hp hzu (by norm_num)
  exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by norm_num [GaussCross.two,w2,r2,j2,f2]) h4⟩

lemma ineq_X {a b c : GaussianInt} {m n : ℕ} (hm : 11 ≤ m) (hn : 7 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hreg : Regular c n)
    (heqn : a ^ 3 + b ^ m = c ^ n) :
    rA * log (gN (a ^ 3) : ℝ) - xTwoDef a b * log 2 - 9 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
        Real.sqrt (Real.sqrt (gN (b ^ m) : ℝ))) / 6 + log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := by
    change i ^ 2 + ((0 : ℕ) : Qbar) * i + 1 = 0 at hi
    simp only [Nat.cast_zero, zero_mul, add_zero] at hi
    linear_combination hi
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 4 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ m)) (show 0 < 4 by decide)
  let A : Bool × Fin 4 → Qbar := fun p => iB p.1 * (x p.1 + rot4 (iB p.1) (y p.1) p.2)
  let B : Bool × Fin 4 → Qbar := fun p => x p.1 - rot4 (iB p.1) (y p.1) p.2
  have hXY_ne : c ^ n ≠ b ^ m := by
    intro h; apply pow_ne_zero 3 ha0; linear_combination heqn + h
  have hne : ∀ q : Bool × Fin 4, A q ≠ 0 ∧ B q ≠ 0 := by
    rintro ⟨e, k⟩
    have hy4 : rot4 (iB e) (y e) k ^ 4 = embG (iB e) (hiB e) (b ^ m) :=
      (rot4_pow (iB e) (y e) (hiB e) k).trans (hy e)
    have hdiff : x e ^ 4 - rot4 (iB e) (y e) k ^ 4 ≠ 0 := by
      rw [hx e, hy4, ← map_sub]; exact embG_ne_zero _ _ (sub_ne_zero.mpr hXY_ne)
    have hi_ne : iB e ≠ 0 := fun h0 => by have := hiB e; rw [h0] at this; norm_num at this
    have hsum_ne : x e + rot4 (iB e) (y e) k ≠ 0 := by
      intro h0; apply hdiff
      have : x e = -rot4 (iB e) (y e) k := eq_neg_of_add_eq_zero_left h0
      rw [this, neg_pow, show (-1 : Qbar) ^ 4 = 1 by norm_num, one_mul, sub_self]
    have hsub_ne : x e - rot4 (iB e) (y e) k ≠ 0 := by
      intro h0; apply hdiff; rw [sub_eq_zero.mp h0, sub_self]
    exact ⟨mul_ne_zero hi_ne hsum_ne, hsub_ne⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) +
    Real.sqrt (Real.sqrt (gN (b ^ m) : ℝ))) / 6
  have hcomp := comparison_PN (ι := Bool × Fin 4) i w A B H (xTargetG a b) hi2 hw hne ?_
    (sum_xTargetG a b).fin ?_ ?_
  · rwa [(sum_xTargetG a b).eq] at hcomp
  · rintro ⟨e, k⟩ u hu
    have hy4 : rot4 (iB e) (y e) k ^ 4 = embG (iB e) (hiB e) (b ^ m) :=
      (rot4_pow (iB e) (y e) (hiB e) k).trans (hy e)
    have hv : u ^ 3 * (x e - rot4 (iB e) (y e) k) = iB e * (x e + rot4 (iB e) (y e) k) :=
      (eq_div_iff (hne (e, k)).2).mp hu
    have hu0 : u ^ 3 ≠ 0 := hu.symm ▸ div_ne_zero (hne (e, k)).1 (hne (e, k)).2
    have hsp := x_split_gauss hw (hiB e) hXY_ne (hx e) hy4 hv hu0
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
    have hcard : (Fintype.card (Bool × Fin 4) : ℝ) = 8 := by simp
    rw [hcard]
    have hpt : ∀ q : Bool × Fin 4, termInfinity (σ (A q)) (σ (B q)) ≤ H := by
      rintro ⟨e, k⟩
      have hσi : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (Real.sqrt (gN (c ^ n) : ℝ)) := by
        have h4 : (‖σ (x e)‖ ^ 2) ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← norm_pow, ← map_pow, hx e, embG_map,
              embG_complex_norm]
        rw [← Real.sqrt_sq (sq_nonneg ‖σ (x e)‖), h4]
      have hny : ‖σ (rot4 (iB e) (y e) k)‖ ^ 2 = Real.sqrt (Real.sqrt (gN (b ^ m) : ℝ)) := by
        have h4 : (‖σ (rot4 (iB e) (y e) k)‖ ^ 2) ^ 2 = Real.sqrt (gN (b ^ m) : ℝ) := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← norm_pow, ← map_pow,
              rot4_pow (iB e) (y e) (hiB e) k, hy e, embG_map, embG_complex_norm]
        rw [← Real.sqrt_sq (sq_nonneg _), h4]
      have hpos : 0 < ‖σ (x e)‖ ^ 2 + ‖σ (rot4 (iB e) (y e) k)‖ ^ 2 := by
        rw [hnx, hny]
        have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
        positivity
      have hle := termInfinity_parall_i hσi (σ (x e)) (σ (rot4 (iB e) (y e) k)) hpos
      simp only [A, B, map_mul, map_add, map_sub]
      rw [hnx, hny] at hle
      exact hle
    calc ∑ q : Bool × Fin 4, termInfinity (σ (A q)) (σ (B q))
        ≤ ∑ _q : Bool × Fin 4, H := Finset.sum_le_sum fun q _ => hpt q
      _ = 8 * H := by simp [Finset.sum_const, Finset.card_univ]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card (Bool × Fin 4) : ℝ) = 8 := by simp
    rw [hcard]
    have hsplit_pair : (∃ dT dF : Fin 4 → ℝ,
        (∀ k, LocalPN p (σ w) (σ (A (true, k))) (σ (B (true, k))) (dT k)) ∧
        (∀ k, LocalPN p (σ w) (σ (A (false, k))) (σ (B (false, k))) (dF k)) ∧
        8 * xTargetG a b p ≤ (∑ k, dT k) + (∑ k, dF k)) →
        ∃ d : Bool × Fin 4 → ℝ, (∀ q, LocalPN p (σ w) (σ (A q)) (σ (B q)) (d q)) ∧
          8 * xTargetG a b p ≤ ∑ q, d q := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun q => if q.1 then dT q.2 else dF q.2, ?_, ?_⟩
      · rintro ⟨e, k⟩; cases e <;> simp [hT, hF]
      · rw [Fintype.sum_prod_type]; simp; linarith
    apply hsplit_pair
    have hx_emb (e : Bool) : (σ (x e)) ^ 4 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 4 = embG (σ (iB e)) (hσiB e) (b ^ m) := by
      rw [← map_pow, hy e, embG_map]
    have hAB_eq (e : Bool) (k : Fin 4) :
        σ (A (e, k)) = σ (iB e) * (σ (x e) + rot4 (σ (iB e)) (σ (y e)) k) ∧
        σ (B (e, k)) = σ (x e) - rot4 (σ (iB e)) (σ (y e)) k := by
      simp [A, B, rot4_map]
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    · -- p = 2
      have hconj : ∀ e : Bool, ∃ d : Fin 4 → ℝ,
          (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
          4 * xTargetG a b p ≤ ∑ k, d k := by
        intro e
        rcases hreg with ⟨hc2, hc_re, hc_im⟩ | hc2
        · have hcnJ : JExact ((σ (x e)) ^ 4) 0 0 := by
            rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
          rcases two_div_a_or_b hm hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, ha_nd⟩
          · obtain ⟨hbre, hbim⟩ := b5_even_im_of_a_even ha2 hc_re hc_im heqn
            have hb5J : JExact ((σ (y e)) ^ 4) 0 0 := by
              rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
            have hdiffJ : JExact ((σ (x e)) ^ 4 - (σ (y e)) ^ 4)
                ((3 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((3 * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ 3 by linear_combination -heqn]
              exact embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have horb := localPN_X_two_a hp2 hσw (hσiB e) hk_pos hcnJ hb5J hdiffJ
            have hvx : VExact p.val (σ (x e)) 0 := by simpa using hcnJ.val.of_pow (by decide)
            obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
            refine ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, ?_⟩
            have hfac_a3 : (gN (a ^ 3)).factorization 2 = 3 * (gN a).factorization 2 := by
              rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hb_even : Even ((gN b).factorization 2) := by
              rw [Nat.factorization_eq_zero_of_not_dvd hb_nd]; exact ⟨0, rfl⟩
            have hdef_eq : xTwoDef a b = if Even ((gN a).factorization 2) then 0.277 else 151 / 440 := by
              unfold xTwoDef; simp [hb_even]
            have hxT : xTargetG a b p = rA * (3 * (gN a).factorization 2 : ℕ) -
                (if Even ((gN a).factorization 2) then 0.277 else 151 / 440) := by
              unfold xTargetG; simp only [hp2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, sub_zero, hdef_eq, hfac_a3]
            rw [hxT]; exact hsum
          · have hb5J : JExact ((σ (y e)) ^ 4) ((m * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((m * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hy_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by omega) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k)))
                (-(if Even ((gN b).factorization 2) then 9 / 110 else 151 / 440)) := by
              rw [(hAB_eq e k).1, (hAB_eq e k).2]
              have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
                rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
              exact localPN_X_two_b hp2 hσw (hσiB e) (j := (gN b).factorization 2) (k := m * (gN b).factorization 2) (by nlinarith) hcnJ (hyk.symm ▸ hb5J)
            refine ⟨fun _ => -(if Even ((gN b).factorization 2) then 9 / 110 else 151 / 440), hloc, ?_⟩
            have hfac_a3 : (gN (a ^ 3)).factorization 2 = 0 := by
              rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd ha_nd, mul_zero]
            have ha_even : Even ((gN a).factorization 2) := by
              rw [Nat.factorization_eq_zero_of_not_dvd ha_nd]; exact ⟨0, rfl⟩
            have hdef_eq : xTwoDef a b = if Even ((gN b).factorization 2) then 0.277 else 151 / 440 := by
              unfold xTwoDef; simp [ha_even]
            have hxT : xTargetG a b p = -(if Even ((gN b).factorization 2) then 0.277 else 151 / 440) := by
              unfold xTargetG
              simp only [hp2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, hdef_eq, hfac_a3, Nat.cast_zero, mul_zero, zero_sub, sub_zero]
            rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; split_ifs <;> norm_num
        · have ha_nd := not_two_dvd_both hac.symm hc2
          have hb_nd := not_two_dvd_both hbc.symm hc2
          have hb5nd : ¬2 ∣ gN (b^m) := by
            rw [gN_pow]
            exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
          have hcnJ : JExact ((σ (x e)) ^ 4) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - (3:ℝ)/2) := by
            rw [hx_emb e]
            refine (embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2).mono ?_
            split <;> linarith
          have hb5J : JExact ((σ (y e)) ^ 4) 0 (-1) := by
            rw [hy_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hb5nd
          have hk : 1 ≤ (gN c).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
          have hprod : 7 ≤ n * (gN c).factorization 2 := by nlinarith
          have hloc : ∀ k : Fin 4, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (-(0.277)) := by
            intro k
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            exact localPN_X_two_c hp2 hσw (hσiB e) hprod hcnJ (hyk.symm ▸ hb5J)
          refine ⟨fun _ => -(0.277), hloc, ?_⟩
          have hfac_a3 : (gN (a ^ 3)).factorization 2 = 0 := by
            rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.factorization_eq_zero_of_not_dvd ha_nd, mul_zero]
          have hxT : xTargetG a b p = -(0.277) := by
            simp [xTargetG, xTwoDef, hp2, hfac_a3, Nat.factorization_eq_zero_of_not_dvd ha_nd,
              Nat.factorization_eq_zero_of_not_dvd hb_nd]
          rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      obtain ⟨dT, hT, hsT⟩ := hconj true
      obtain ⟨dF, hF, hsF⟩ := hconj false
      exact ⟨dT, dF, hT, hF, by linarith⟩
    · -- p = 3
      have hconj : ∀ e : Bool, ∃ d : Fin 4 → ℝ,
          (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
          4 * xTargetG a b p ≤ ∑ k, d k := by
        intro e
        obtain ⟨ka, hka_eq, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hcnJ
        rw [← hy_emb e] at hb5J
        have hfac_a3 : (gN (a ^ 3)).factorization 3 = 6 * ka := by
          rw [gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]; omega
        have hxT : xTargetG a b p = rA * (6 * ka : ℕ) - 9 / 110 := by
          unfold xTargetG; simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hfac_a3]; ring
        by_cases hka0 : ka = 0
        · rw [hka0] at hxT
          have hval_diff : VExact p.val ((σ (x e)) ^ 4 - (σ (y e)) ^ 4) 0 := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ 3 by linear_combination -heqn]
            simpa [hka0] using ha3J.val
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (-9 / 110) := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            by_cases hkb0 : kb = 0
            · by_cases hkc0 : kc = 0
              · have h := localPN_X_unit (by omega) hσw (hσiB e)
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                  (by rw [hyk]; exact hval_diff)
                simpa [hp3] using h
              · have h := localPN_X_off_odd_swap (by omega) hσw (hσiB e) (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                simpa [hp3] using h
            · have hkc0 : kc = 0 := by
                by_contra hne
                exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
                  ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
              have h := localPN_X_off_odd (by omega) hσw (hσiB e) (m := m * kb) (by nlinarith [show 1 ≤ kb by omega])
                (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
              simpa [hp3] using h
          refine ⟨fun _ => -9 / 110, hloc, ?_⟩
          rw [hxT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
        · have hka1 : 1 ≤ ka := by omega
          have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hab hkaJ.val hkbJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kb by omega)⟩
          have hkc0 : kc = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hac hkaJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hx0 : JExact ((σ (x e)) ^ 4) 0 0 := by simpa [hkc0] using hcnJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hx0.val.of_pow (by decide)
          have hr4 : JExact ((σ (y e) / σ (x e)) ^ 4 - 1) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
            rw [div_pow, show (σ (y e)) ^ 4 / (σ (x e)) ^ 4 - 1 =
                -(((σ (x e)) ^ 4 - (σ (y e)) ^ 4) / (σ (x e)) ^ 4) by
              field_simp [hvx.ne]; ring]
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ 3 by linear_combination -heqn,
                ← hx_emb e]
            simp only [hka0, ↓reduceIte] at ha3J
            simpa only [sub_zero] using (ha3J.div_loss (hx0.mono (by norm_num))).neg
          have horb := orbitPN_on_odd (by omega) hσw (hσiB e) hka1 hr4
          simp only [hp3, ↓reduceIte] at horb
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          refine ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, ?_⟩
          rw [hxT]
          have h6k : ((6 * ka : ℕ) : ℝ) = 6 * ka := by push_cast; ring
          rw [h6k]; unfold rA at *; linarith
      obtain ⟨dT, hT, hsT⟩ := hconj true
      obtain ⟨dF, hF, hsF⟩ := hconj false
      exact ⟨dT, dF, hT, hF, by linarith⟩
    · -- p >= 5
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, hka_sum, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, _, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, _, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          ∃ d : Fin 4 → ℝ, (∀ k, LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) (d k)) ∧
            1.16925 * ka ≤ ∑ k, d k := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hcnJ
        rw [← hy_emb e] at hb5J
        by_cases hka0 : ka = 0
        · subst hka0
          have hval_diff : VExact p.val ((σ (x e)) ^ 4 - (σ (y e)) ^ 4) 0 := by
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ 3 by linear_combination -heqn]
            simpa using ha3J.val
          have hloc (k : Fin 4) : LocalPN p (σ w) (σ (A (e, k))) (σ (B (e, k))) 0 := by
            rw [(hAB_eq e k).1, (hAB_eq e k).2]
            have hyk : (rot4 (σ (iB e)) (σ (y e)) k) ^ 4 = (σ (y e)) ^ 4 :=
              rot4_pow (σ (iB e)) (σ (y e)) (hσiB e) k
            by_cases hkb0 : kb = 0
            · by_cases hkc0 : kc = 0
              · have h := localPN_X_unit hp2 hσw (hσiB e)
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                  (by rw [hyk]; exact hval_diff)
                simpa [hp3] using h
              · have h := localPN_X_off_odd_swap hp2 hσw (hσiB e) (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
                  (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
                simpa [hp3] using h
            · have hkc0 : kc = 0 := by
                by_contra hne
                exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
                  ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
              have h := localPN_X_off_odd hp2 hσw (hσiB e) (m := m * kb) (by nlinarith [show 1 ≤ kb by omega])
                (by simpa [hkc0] using hcnJ) (by rw [hyk]; simpa [hkb0] using hb5J)
              simpa [hp3] using h
          refine ⟨fun _ => 0, hloc, by simp⟩
        · have hka1 : 1 ≤ ka := by omega
          have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hab hkaJ.val hkbJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kb by omega)⟩
          have hkc0 : kc = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hac hkaJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < ka by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hx0 : JExact ((σ (x e)) ^ 4) 0 0 := by simpa [hkc0] using hcnJ
          have hvx : VExact p.val (σ (x e)) 0 := by simpa using hx0.val.of_pow (by decide)
          have hr4 : JExact ((σ (y e) / σ (x e)) ^ 4 - 1) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
            rw [div_pow, show (σ (y e)) ^ 4 / (σ (x e)) ^ 4 - 1 =
                -(((σ (x e)) ^ 4 - (σ (y e)) ^ 4) / (σ (x e)) ^ 4) by
              field_simp [hvx.ne]; ring]
            rw [hx_emb e, hy_emb e, ← map_sub, show c ^ n - b ^ m = a ^ 3 by linear_combination -heqn,
                ← hx_emb e]
            simp only [hka0, ↓reduceIte] at ha3J
            simpa only [sub_zero] using (ha3J.div_loss (hx0.mono (by norm_num))).neg
          have horb := orbitPN_on_odd hp2 hσw (hσiB e) hka1 hr4
          simp only [hp3, ↓reduceIte, sub_zero] at horb
          obtain ⟨d, hd, hsum⟩ := orbitPN_to_fin4 hvx horb
          exact ⟨d, fun k => by rw [(hAB_eq e k).1, (hAB_eq e k).2]; exact hd k, hsum⟩
      obtain ⟨dT, hT, hsT⟩ := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      obtain ⟨dF, hF, hsF⟩ := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨dT, dF, hT, hF, ?_⟩
      have hxT : xTargetG a b p = rA * (3 * (ka1 + ka2) : ℕ) := by
        unfold xTargetG
        simp only [hp2, hp3, ↓reduceIte, sub_zero, gN_pow, Nat.factorization_pow,
            Finsupp.smul_apply, smul_eq_mul, ← hka_sum]
      rw [hxT]
      have hcast : ((3 * (ka1 + ka2) : ℕ) : ℝ) = 3 * ((ka1 : ℝ) + (ka2 : ℝ)) := by push_cast; ring
      rw [hcast]; unfold rA; linarith


end GaussCross18
end

noncomputable section

namespace GaussCross18
open SeventeenThreeHighMaster
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical


structure XView (A U V : ℝ) : Prop where
  ha : 0 < A
  hu : 0 < U
  hv : 0 < V
  tri : |Real.sqrt U - Real.sqrt V| ≤ Real.sqrt A
  log_bound :
    rA * log A - 151 / 440 * log 2 - 9 / 110 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U)) / 6 +
        log 3 / 4 - 0.3028927

variable {A U V : ℝ}

lemma XView.flip (h : XView A U V) : XView A V U := by
  refine ⟨h.ha,h.hv,h.hu,?_,?_⟩
  · rw [abs_sub_comm];exact h.tri
  · rw [add_comm (Real.sqrt (Real.sqrt U))]
    exact h.log_bound

lemma observed (a b c : GaussianInt) (m n : ℕ) (hm : 11 ≤ m) (hn : 7 ≤ n) (om : Odd m)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ m = c ^ n) :
    XView (gN a^3 : ℕ) (gN b^m : ℕ) (gN c^n : ℕ) := by
  obtain ⟨a', b', c', haN, hbN, hcN, hab', hac', hbc', hreg, heqn'⟩ :=
    PairN.normalize om heqn
  rw [← haN, ← hbN, ← hcN]
  have hab'' := hab' hab
  have hac'' := hac' hac
  have hbc'' := hbc' hbc
  have ha' : 2 ≤ gN a' := haN ▸ ha
  have hb' : 2 ≤ gN b' := hbN ▸ hb
  have hc' : 2 ≤ gN c' := hcN ▸ hc
  have ha0 : a' ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b' ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c' ≠ 0 := gN_pos_iff.mp (by omega)
  rw [← gN_pow,← gN_pow,← gN_pow]
  refine ⟨by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 3 ha0),
    by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero m hb0),
    by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0),?_,?_⟩
  · have t := abs_norm_sub_norm_le (embG Complex.I Complex.I_sq (b' ^ m))
      (embG Complex.I Complex.I_sq (c' ^ n))
    rw [← map_sub, show b'^m-c'^n=-(a'^3) by linear_combination heqn',map_neg,norm_neg,
      embG_complex_norm,embG_complex_norm,embG_complex_norm] at t
    exact t
  · have hX := ineq_X hm hn ha0 hb0 hc0 hab'' hac'' hbc'' hreg heqn'
    have hl : xTwoDef a' b' ≤ 151 / 440 := by unfold xTwoDef;split_ifs <;> norm_num
    have h₂ := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    linarith only [h₂,hX]

lemma XView.gap (h : XView A U V) (k : ℝ) (hk : 1 < k)
    (hd : log V + 4 * log k ≤ log U) :
    rA * (log U - 2/(k^2-1)) - 151/440*log 2 - 9/110*log 3 ≤
      log 2/2 + (1/k + log U/4)/6 + log 3/4 - 0.3028927 := by
  have hu := h.hu
  have hv := h.hv
  have hp : 0 < k := by linarith
  have hq : 0 < k^2 - 1 := by nlinarith
  have hs : k * Real.sqrt (Real.sqrt V) ≤ Real.sqrt (Real.sqrt U) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul hp.ne' (by positivity),
        log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity),log_sqrt (by positivity)]
    linarith only [hd]
  have hs2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hs2
  have ratio : (1-1/k^2) * Real.sqrt U ≤ Real.sqrt A := by
    have t := (le_abs_self _).trans h.tri
    have he : Real.sqrt V ≤ Real.sqrt U / k^2 :=
      (le_div_iff₀' (by positivity)).mpr hs2
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [he,t]
  have pos : 0 < (1-1/k^2) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  have log_ratio := log_le_log (by positivity) ratio
  rw [log_mul pos.ne' (by positivity),log_sqrt hu.le,log_sqrt h.ha.le] at log_ratio
  have lx := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv,show (1-1/k^2)⁻¹-1=1/(k^2-1) by field_simp;ring] at lx
  have sy : Real.sqrt (Real.sqrt V) + Real.sqrt (Real.sqrt U) ≤
      (1+1/k) * Real.sqrt (Real.sqrt U) := by
    have he := (le_div_iff₀' hp).mpr hs
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [he]
  have ls := log_le_log (by positivity) sy
  rw [log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_sqrt hu.le] at ls
  have ly := Real.log_le_sub_one_of_pos (show 0 < 1+1/k by positivity)
  have hx := h.log_bound
  unfold rA at hx ⊢
  rw [show (2:ℝ)/(k^2-1)=2*(1/(k^2-1)) by ring]
  linarith only [log_ratio,lx,ls,ly,hx]

lemma XView.cap135 (h : XView A U V) (hd : log V + 16 * log 2 ≤ log U) :
    log U < 135 * log 2 := by
  have e := h.gap (2^4) (by norm_num) (by rw [log_pow];push_cast;linarith)
  norm_num [rA] at e
  linarith only [e,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma XView.cap137 (h : XView A U V) (hd : log V + 12 * log 2 ≤ log U) :
    log U < 137 * log 2 := by
  have e := h.gap (2^3) (by norm_num) (by rw [log_pow];push_cast;linarith)
  norm_num [rA] at e
  linarith only [e,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

#print axioms observed
#print axioms XView.cap135
end GaussCross18


end

noncomputable section
namespace DualHeight
open Real SeventeenThreeHighMaster GaussDSharp18 GaussCross18
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

lemma logs {A U V : ℝ} {n : ℕ} (hn : 11 ≤ n) (hu : 1 ≤ U) (huv : U ≤ V)
    (h : XView A U V) (d : Estimate rB (rC n) (d2 n) (19/110) U V) :
    log U < 82*log 2 ∧ log V < 135*log 2 := by
  have ld : Estimate 0.028146 0.0743 (17/50) (19/110) U V := by
    have r : 0.0743 ≤ rC n := by unfold rC; simp only [hn, ite_true]; split <;> norm_num
    have x : d2 n ≤ 17/50 := by unfold d2; simp only [hn, ite_true]; split <;> norm_num
    have rv := mul_le_mul_of_nonneg_right r (log_nonneg (hu.trans huv))
    have xx := mul_le_mul_of_nonneg_right x (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
    unfold Estimate rB at d
    unfold Estimate
    linarith only [d,rv,xx]
  by_cases f : log U + 16*log 2 ≤ log V
  · have c := h.flip.cap135 f
    have b := ld.far h.hu h.hv 8 (by norm_num; exact f)
    norm_num [Charge] at b
    exact ⟨by linarith only [b,c,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9],c⟩
  · have b := ld.uniform h.hu huv
    unfold Charge at b
    constructor <;> linarith only [b,f,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

lemma logBound {z k : ℕ} (hz : 0 < (z:ℝ)) (h : log z < k*log 2) : z < 2^k := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff hz (pow_pos (by norm_num : (0:ℝ)<2) k)).mp h

theorem bound {a b c : GaussianInt} {m n : ℕ} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pm : m.Prime) (pn : n.Prime)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a ^ 3 + b ^ m = c ^ n) (le : gN b ^ m ≤ gN c ^ n) :
    gN b ^ m < 2^82 ∧ gN c ^ n < 2^135 := by
  have om := pm.odd_of_ne_two (by omega)
  have on' := pn.odd_of_ne_two (by omega)
  have free : Free m n := by
    intro x y z
    exact PairLine.area (a:=x) (b:=y) (c:=z) hm hn pm pn (by omega) on'
  have h := observed a b c m n hm (by omega) om ha hb hc ab ac bc he
  have d := measured a b c m n hm (by omega) om ha hb hc ab ac bc he free
  have t : 1 ≤ gN b ^ m := Nat.succ_le_of_lt (pow_pos (by omega : 0 < gN b) m)
  obtain ⟨f,g⟩ := logs hn (by exact_mod_cast t) (by exact_mod_cast le) h d
  exact ⟨logBound h.hu (by simpa only [Nat.cast_ofNat] using f), logBound h.hv (by simpa only [Nat.cast_ofNat] using g)⟩
#print axioms bound
end DualHeight

namespace Dual
open GaussianBealOdd
set_option maxHeartbeats 1600000

theorem ordered {a b c : G} {m n : Nat} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n)
    (le : N b ^ m ≤ N c ^ n) : False := by
  obtain ⟨a',c',b',s',le',sector⟩ := sectorPair (pn.odd_of_ne_two (by omega)) (swapPair s) le
  have f := swapPair s'
  have bound := DualHeight.bound hm hn pm pn f.ha f.hb f.hc f.ab f.ac f.bc f.eqn le'
  exact finite hm hn pm pn f bound.1 bound.2 sector

theorem solve {a b c : G} {m n : Nat} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 3 m n) : False := by
  rcases le_total (N b ^ m) (N c ^ n) with h|h
  · exact ordered hm hn pm pn s h
  · exact ordered hn hm pn pm (swapPair s) h
end Dual

theorem Conjectures.GaussianBeal.CubeLargePair : (by
  classical
  exact ∀ q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime q → Nat.Prime r → 11 ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ q ≠ c ^ r) := by
  intro q r a b c
  dsimp only
  intro pq pr hq qr ha hb hc ab ac bc eq
  exact Dual.solve hq (hq.trans qr) pq pr (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,le_rfl,by omega,by omega,ab,ac,bc,eq⟩

#print axioms Conjectures.GaussianBeal.CubeLargePair


end
