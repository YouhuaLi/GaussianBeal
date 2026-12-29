/- Adapted from Conjectures.GaussianBeal.CubesEleven.Sum on Goldbach. -/
import S5Split
import S5Bridge

noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Cubes335
open Real SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

def spin {K : Type*} [Field K] (w : K) (j : Bool) := if j then w else -w-1

lemma spin_root {K : Type*} [Field K] {w : K} (hw : hex.Root w) (j : Bool) :
    hex.Root (spin w j) := by
  cases j
  · simp [Root,Shape.e,spin] at *
    linear_combination hw
  · exact hw

def turn {K : Type*} [Field K] (i : K) (j : Bool) := if j then i else -i

lemma turn_sq {K : Type*} [Field K] {i : K} (hi : i^2 = -1) (j : Bool) :
    (turn i j)^2 = -1 := by cases j <;> simp [turn,hi]

abbrev Ix := Bool × Bool

namespace Data
variable (s : Data)
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

def A (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :=
  s.lhs b (embG (turn i j.1) (turn_sq hi j.1)) (spin w j.2)

def B (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :=
  s.rhs b (embG (turn i j.1) (turn_sq hi j.1)) (spin w j.2)

lemma transport (σ : K →+* L) (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :
    let hi' : (σ i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    σ (s.A b hi w j) = s.A b hi' (σ w) j ∧ σ (s.B b hi w j) = s.B b hi' (σ w) j := by
  obtain ⟨j,l⟩ := j
  cases b <;> cases j <;> cases l <;>
    simp [A,B,lhs,rhs,X,Y,Z,turn,spin,det,vel,Shape.e,embG_apply]

def U (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :=
  if j.1 then s.A b hi w j else s.B b hi w j

def V (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :=
  if j.1 then s.B b hi w j else s.A b hi w j

lemma transportUV (σ : K →+* L) (b : Bool) {i : K} (hi : i^2 = -1) (w : K) (j : Ix) :
    let hi' : (σ i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    σ (s.U b hi w j) = s.U b hi' (σ w) j ∧ σ (s.V b hi w j) = s.V b hi' (σ w) j := by
  have h := s.transport σ b hi w j
  unfold U V
  split <;> exact (by first | exact h | exact h.symm)

lemma family {i w : Qbar} (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) :
    SquareFamily5 i (s.U b hi w) (s.V b hi w) := by
  have all (j : Ix) : s.U b hi w j ≠ 0 ∧ s.V b hi w j ≠ 0 ∧ s.U b hi w j ≠ s.V b hi w j := by
    have h : s.A b hi w j ≠ 0 ∧ s.B b hi w j ≠ 0 ∧ s.A b hi w j ≠ s.B b hi w j :=
      s.incident b _ (spin_root hw j.2) (embG_ne_zero _ (turn_sq hi j.1) s.hd0)
        (embG_ne_zero _ _ s.he0)
    unfold U V
    split
    · exact h
    · exact ⟨h.2.1,h.1,Ne.symm h.2.2⟩
  refine ⟨fun j => (all j).1,fun j => (all j).2.1,fun j => (all j).2.2,?_⟩
  intro σ j
  have hi' : (σ i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have sq : square.Root i := by simp [Root,Shape.e,hi]
  have sq' : square.Root (σ i) := by simp [Root,Shape.e,hi']
  obtain ⟨u,hu⟩ : ∃ u, spin (σ w) j.2 = spin w u := by
    rcases hw.cases (hw.map σ) with e|e
    · exact ⟨j.2,by rw [e]⟩
    have hw' : σ w = -w-1 := by simpa [Shape.e] using e
    exact ⟨!j.2,by cases j.2 <;> simp [spin,hw'] <;> ring⟩
  rw [map_div₀,(s.transportUV σ b hi w j).1,(s.transportUV σ b hi w j).2]
  constructor
  · intro h
    refine ⟨(j.1,u),?_⟩
    have he : embG (turn (σ i) j.1) (turn_sq hi' j.1)=embG (turn i j.1) (turn_sq hi j.1) := by
      ext
      simp [embG_apply,h]
    simp only [U,V,A,B,he,hu]
  · intro h
    have hi'' : σ i = -i := by simpa [Shape.e] using (sq.cases sq').resolve_left h
    have he : embG (turn (σ i) j.1) (turn_sq hi' j.1)=embG (turn i (!j.1)) (turn_sq hi (!j.1)) := by
      ext
      cases j.1 <;> simp [embG_apply,hi'',turn]
    refine ⟨(!j.1,u),?_⟩
    rw [inv_div]
    simp only [U,V,A,B,he,hu]
    cases j.1 <;> rfl

def level (b : Bool) : ℝ :=
  if b then log (gN (s.d^s.r) : ℝ)/2 - (s.k:ℝ)*(3*(log 3/2))
  else log (gN (s.e^s.r) : ℝ)/4

def price (b : Bool) (p : Nat.Primes) : ℝ :=
  0.56758 * (if b then ((gN (s.d^s.r)).factorization p.val : ℝ)/2 - correction s.k p.val
    else ((gN (s.e^s.r)).factorization p.val : ℝ)/4) - fee s.k p.val

lemma price_sum (b : Bool) :
    HasPrimeSum (s.price b) (0.56758 * s.level b - (1.42*log 2 + cost3 s.k * log 3)) := by
  have h3 : HasPrimeSum (fun p => hex.vd p.val) (log 3/2) :=
    HasPrimeSum.three.div_const 2
  have ht : HasPrimeSum (fun p => fee s.k p.val) (1.42*log 2 + cost3 s.k * log 3) :=
    ((HasPrimeSum.two.const_mul 1.42).add (HasPrimeSum.three.const_mul (cost3 s.k))).congr
      (fun p => by simp [fee,mul_ite])
  cases b
  · exact (((HasPrimeSum.factorization (gN (s.e^s.r))).div_const 4).const_mul _).sub ht
  · exact ((((HasPrimeSum.factorization (gN (s.d^s.r))).div_const 2).sub
      ((h3.const_mul 3).const_mul s.k)).const_mul _).sub ht

variable {p : Nat.Primes} {i w : PadicAlgCl p.val}

private lemma both_weights (hi : i^2 = -1) (z : GaussianInt) (hz : z ≠ 0) (r : ℕ) :
    weight r (embG i hi z) + weight r (embG (-i) (by rw [neg_sq]; exact hi) z) =
      ((gN (z^r)).factorization p.val : ℝ) := by
  have a := exact_weight r (embG_ne_zero i hi hz)
  have b := exact_weight r (embG_ne_zero (-i) (by rw [neg_sq]; exact hi) hz)
  have h := a.mul b
  rw [← map_pow,← map_pow,embG_mul_conj] at h
  have v := OrderTriple.int_jet (p:=p.val) (X:=gN (z^r)) (Int.natAbs_natCast _)
    (gN_pos_iff.mpr (pow_ne_zero _ hz))
  rw [Int.cast_natCast] at v
  exact h.unique v.val

private lemma x_total (hi : i^2 = -1) (hw : hex.Root w) :
    padVal (s.X (embG i hi) w) + padVal (s.X (embG i hi) (-w-1)) =
      weight s.r (embG i hi s.e) := by
  obtain ⟨_,_,_,_,_,tot⟩ := s.split hi hw
  rw [s.X_flip]
  have eq : ∀ z : PadicAlgCl p.val, padVal ((-1:PadicAlgCl p.val)^s.k * z) = padVal z :=
    fun z => by simp [padVal,norm_mul]
  rw [eq]
  exact tot

lemma finite (hc : four.Valid 5 0.56758) (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) :
    ∃ u : Ix → ℝ, (∀ j, Ticket p (s.U b hi w j) (s.V b hi w j) (u j)) ∧
      Fintype.card Ix * s.price b p ≤ ∑ j, u j := by
  let u (j : Ix) := 0.56758*s.earning b (embG _ (turn_sq hi j.1)) (spin w j.2) - fee s.k p.val
  refine ⟨u,?_,?_⟩
  · intro j
    unfold U V
    split
    · exact s.at_place hc b (turn_sq hi j.1) (spin_root hw j.2)
    · exact s.at_place_swap hc b (turn_sq hi j.1) (spin_root hw j.2)
  have card : (Fintype.card Ix : ℝ) = 4 := by norm_num [Ix]
  rw [card,Fintype.sum_prod_type]
  cases b
  · simp only [Fintype.sum_bool,u,earning,price,turn,spin,Bool.false_eq_true,↓reduceIte]
    linarith only [s.x_total hi hw,s.x_total (by rw [neg_sq]; exact hi : (-i)^2 = -1) hw,
      both_weights hi s.e s.he0 s.r]
  · simp only [Fintype.sum_bool,u,earning,price,turn,vy,Bool.false_eq_true,↓reduceIte]
    linarith only [both_weights hi s.d s.hd0 s.r]

#print axioms finite
#print axioms family
end Data
end Cubes335
