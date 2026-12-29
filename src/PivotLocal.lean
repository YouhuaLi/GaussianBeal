/-
SPDX-License-Identifier: Apache-2.0
Based on CGandGameEngineLearner/goldbach-proofs, SeventeenThreeHigh.
The long place now comes from a cube, and the short place from c^n.
-/
import SharpRows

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

def rB : ℝ := 0.01718
def rC (n : ℕ) : ℝ := if 13 ≤ n then 0.07479 else if 11 ≤ n then 0.0743 else 0.0702
def d2 (n : ℕ) : ℝ := if 13 ≤ n then 0.311 else if 11 ≤ n then 17/50 else 0.367

lemma d2_lb (n : ℕ) : (0.311:ℝ) ≤ d2 n := by unfold d2; split_ifs <;> norm_num

def dTargetG (b c : GaussianInt) (n : ℕ) (p : Nat.Primes) : ℝ :=
  rC n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ 3)).factorization p.val : ℝ) -
    (if p.val = 2 then d2 n else 0) -
    (if p.val = 3 then 19 / 110 else 0)
lemma sum_dTargetG (b c : GaussianInt) (n : ℕ) :
    HasPrimeSum (dTargetG b c n)
      (rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ 3) : ℝ) -
        (d2 n) * log 2 - (19 / 110) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rC n)).add
    ((HasPrimeSum.factorization (gN (b ^ 3))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul (d2 n))).sub
    (HasPrimeSum.three.const_mul (19 / 110))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]


open OAI.NumberTheory.Beal.Cyclic.Shape
open OAI.NumberTheory.Beal.Spectral

/-- At the limiting depth 3/2 the long pivot has strictly smaller
valuation than the error. The derivative comparison can be non-strict. -/
lemma on_three_edge {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p}
    (hw : hex.Root w) (hp : p = 3)
    (hz : JBound (z^3 - ε false) (3/2) (3/2-1)) :
    Chart w z (hex.weightLog false) 1 0 0 := by
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b:=false) hz (by norm_num [wild,n,hp])
  have he := h.pivot_err hw hx
  have hs : hex.vf p false < 3 / 2 - hex.wild p := by norm_num [vf,vd,wild,n,hp]
  have hδ : hex.vd p ≤ 3 / 2 - hex.wild p := by norm_num [vd,wild,n,hp]
  have hu := (exact_target h.pow).val.add_of_lt hx.val (by norm_num [wild,n,hp])
  have hpv := h.content.jet.val.add_of_lt he.val hs
  rw [add_sub_cancel] at hu hpv
  have hd : JExact (M * F.pivot (hex.row w z)) (2*hex.vf p false) (2*hex.vf p false-1) := by
    rw [show M * F.pivot (hex.row w z) = M^2 + M * (F.pivot (hex.row w z)-M) by ring]
    exact (h.content.sq.add_of_lt (h.content.jet.bound.mul he) (by linarith)).mono
      (le_min le_rfl (le_min (by linarith) (by linarith)))
  have hsl : JBound (F.slope (hex.row w z)) (hex.depth p false (3/2))
      (hex.depth p false (3/2)-1) := by
    rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne,h.cross_eq,mul_comm (hex.det w)]
    exact (hx.mul_loss hw.jet_det.bound).div_loss hd
  rw [← h.penalty]
  rw [show hex.vf p false = 0 by norm_num [vf,vd,hp]] at hpv
  rw [show hex.depth p false (3/2) = 1 by norm_num [depth,vf,vd,wild,n,hp],sub_self] at hsl
  exact chart hu le_rfl (by norm_num) hpv hsl

open OrderTriple.Column in
lemma baseL3 : 11/9*0.10308 ≤ income (fee false) (53/200) (3/2) (1/2) := by
  have t : 634878271/1000000000 ≤ log ((100:ℝ)/53) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
      (enclose 100 53 634878271 634878274 (by decide) (by decide +kernel)).1
  rw [income,cut_eval (z:=10/7),cut_eval (z:=100/53),cut_eval (z:=18/5),cut_eval (z:=5)]
    <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,t,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

lemma bid_long3 {p : Nat.Primes} {c : ℝ} (hc : 3/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1)
      (0.10308 + (c - 3/2) * 0.141736) := by
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    baseL3 Neighbours.baseL2 (c - 3/2) (by linarith)
  simpa only [show 3/2 + (c - 3/2) = c by ring,show 1/2 + (c - 3/2) = c - 1 by ring] using h

open GaussDSharp (localPN_D_unit localPN_D_away_odd localPN_D_short_odd)

lemma localPN_D_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m)
    (hx : JExact (x ^ 2) 0 (-1))
    (hy : JExact (y ^ 2) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3/2)) :
    LocalPN p w (x + y) (x - y) (rC n * (m:ℝ) - d2 n) := by
  refine (GaussDSharp.localPN_D_two_c hp hw hn hmn hx hy).mono ?_
  change rC n * (m:ℝ) - d2 n ≤ rC n * (m:ℝ) - GaussDSharp.d2 n
  unfold d2 GaussDSharp.d2
  split_ifs <;> linarith

lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) (3 * k : ℕ) (((3 * k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (3 * k : ℕ) - (if p.val = 3 ∧ k = 1 then 19 / 110 else 0)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3k : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
  have hvx : VExact p.val x ((3 * k : ℝ) / 2) := by
    rw [h3k] at hx; simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) (3 * (k : ℝ)) (3 * (k : ℝ) - 1) := by
    rw [h3k] at hx; rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [hp3, and_self, ↓reduceIte]
      have hch := on_three_edge hw hp3 (by norm_num at hzb ⊢; exact hzb)
      exact hch.net (by norm_num) (by norm_num)
        (bid_neg _ (by norm_num) (by norm_num)) (by unfold rB; norm_num)
    · simp only [hk1, and_false, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false (3 * (k : ℝ) / 2) = 3 * (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long_rate (p := p) (c := 3 * (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by rw [h3k]; unfold rB; linarith)
  · simp only [hp3, false_and, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long3 (p := p) (c := 3 * (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by rw [h3k]; unfold rB; linarith)

lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) ((3 * k : ℕ) / 2 : ℝ) ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (3 * k : ℕ) - 0.311) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3k : ((3 * k : ℕ) : ℝ) / 2 = 3 * (k : ℝ) / 2 := by push_cast; ring
  rw [h3k] at hx
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x (3 * (k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2 : JExact ((x / y) ^ 2) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) (3 * (k : ℝ) / 4) (3 * (k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) (3 * (k : ℝ) / 4 + 1) (3 * (k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + 3 * (k : ℝ) / 4 = 3 * (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; split <;> linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 (3 * (k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) (3 * (k : ℝ) / 4 + 1) (3 * (k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) (3 * (k : ℝ) / 4 - D - 1) :=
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
    have hzu : JExact (z ^ 3) 0 (-3 / 4) := by
      have h1 := JExact.one.neg.add_of_lt hfrac.bound (by norm_num)
      rw [show -1 + 2 * (x / y) / (x / y - 1) = z ^ 3 by linear_combination -hzeq] at h1
      exact h1.mono (by norm_num)
    have hnet := net_two_unit_pn hw hp hzu (by norm_num)
    obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := hnet
    exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by unfold rB; norm_num) h4⟩
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    let meff : ℝ := 3 * (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 3 / 2 ≤ meff := by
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
    have hbid := bid_long3 (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    have h3kN : ((3 * k : ℕ) : ℝ) = 3 * k := by push_cast; ring
    rw [h3kN]; unfold rB; dsimp [meff, D]; split_ifs <;> linarith

lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0)
    (hdiff : JExact (x ^ 2 - y ^ 2) ((5 * k : ℕ) / 2 : ℝ)
      ((5 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (-59 / 220) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) / 2 = 5 * (k : ℝ) / 2 := by push_cast; ring
  rw [h5k] at hdiff
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  let r := x / y
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2_unit : JExact (r ^ 2) 0 0 := by rw [div_pow]; simpa using hx.div hy
  have hrm1_sq : JExact (r ^ 2 - 1) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) := by
    have heq : r ^ 2 - 1 = (x ^ 2 - y ^ 2) / y ^ 2 := by
      dsimp [r]; rw [div_pow, sub_div, div_self hy.val.ne]
    rw [heq]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2 - y ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) from hdiff).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hD_lt : D ≤ 5 * (k : ℝ) / 2 - 1 := by dsimp [D]; split <;> linarith
  have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hpeel : (JExact (r - 1) (5 * (k : ℝ) / 2 - 1) (5 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r + 1) 1 0) ∨
      (JExact (r + 1) (5 * (k : ℝ) / 2 - 1) (5 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r - 1) 1 0) := by
    have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) →
        ‖t - 1‖ ≤ ‖t + 1‖ →
        JExact (t - 1) (5 * (k : ℝ) / 2 - 1) (5 * (k : ℝ) / 2 - 1 - D) ∧ JExact (t + 1) 1 0 := by
      intro t ht hle
      have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
        rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, max_eq_left hle])
      have hnear : VBound p.val (t - 1) (5 * (k : ℝ) / 2 - 1) := by
        apply h2val.cancel_left; rw [add_sub_cancel]
        apply ht.val.bound.of_norm_le
        rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
        exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
      have htp : VExact p.val (t + 1) 1 := by
        rw [show t + 1 = 2 + (t - 1) by ring]; exact h2val.add_of_lt hnear (by linarith)
      have htm : VExact p.val (t - 1) (5 * (k : ℝ) / 2 - 1) := by
        have h := ht.val.div htp
        rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by have := htp.ne; field_simp; ring] at h
        exact h
      have hjb := (ht.bound.mono (by linarith : 5 * (k : ℝ) / 2 - D + 1 ≤ 5 * (k : ℝ) / 2)
        (by linarith)).peel_one (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
        le_rfl (hnear.mono (by linarith)) (by linarith)
      have htmJ : JExact (t - 1) (5 * (k : ℝ) / 2 - 1) (5 * (k : ℝ) / 2 - 1 - D) :=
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
      min a b = 1 → |a - b| = 5 * (k : ℝ) / 2 - 2 → LocalPN p w (x + y) (x - y) (-59 / 220) := by
    intro a b ha hb hmin hab
    have hxy_p : VExact p.val (x + y) a := by
      rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul ha.val
    have hxy_m : VExact p.val (x - y) b := by
      rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul hb.val
    refine localPN_given hxy_p hxy_m (r := 19 / 55 * (-4 / 3)) ?_ ?_
    · intro z hz
      have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by
        rw [hz, show (x + y) / (x - y) = (r + 1) / (r - 1) by
          dsimp [r]; field_simp [hvy.ne, hb.val.ne]]
        exact ha.div_loss hb
      refine net_off_pn (p := p) (m := a - b) (D := D) (d := -4 / 3) hw hzu
        (fun h => by omega) ?_ ?_
      · simp [Shape.vd, Shape.wild, Shape.n, hp]; norm_num
      · simp [Shape.vd, Shape.wild, Shape.n, hp, hab]
        dsimp [D]; split <;> linarith
    · rw [hmin]; norm_num
  rcases hpeel with ⟨hm, hp1⟩ | ⟨hp1, hm⟩
  · exact hfinish (hp1.mono (by linarith)) hm (min_eq_left (by linarith))
      (by rw [abs_of_nonpos (by linarith)]; ring)
  · exact hfinish hp1 (hm.mono (by linarith)) (min_eq_right (by linarith))
      (by rw [abs_of_nonneg (by linarith)]; ring)

#print axioms on_three_edge
#print axioms localPN_D_two_a
#print axioms localPN_D_long_odd

end GaussPivot

