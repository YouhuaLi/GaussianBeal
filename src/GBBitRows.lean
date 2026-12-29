/-
A bit per candidate real coordinate, a row per imaginary coordinate.
All masks can be supplied by an untrusted search. The kernel checks every
bit that must be present, both axes of the box, and emptiness of all rows.
-/
import GBResidues
import GBCaps

namespace GBCrowdBits
open GBCrowdResidues
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

structure Rule where
  p : ℕ
  e : ℕ
  bits : ℕ

def width (R : ℕ) := 2 * R + 1

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && every f k

theorem applyEvery {f : ℕ → Bool} {m k : ℕ}
    (h : every f m = true) (lt : k < m) : f k = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with le|eq
    · exact ih h.2 le
    · exact eq.symm ▸ h.1

def gauss (x y : ℕ) : GaussianInt := ⟨x,y⟩

/-- The bit indexed by t corresponds to b ↦ t modulo p. Include zero cubes. -/
def candidate (n x y p e t : ℕ) : Bool :=
  let d := ((x + y*e)^n % p + p - t^5 % p) % p
  d == 0 || d^((p-1)/3) % p == 1 % p

def valid (R n x y : ℕ) (f : Rule) : Bool :=
  decide f.p.Prime && decide (3 ∣ f.p-1) &&
    decide ((f.e : ZMod f.p) * f.e = -1) &&
    every (fun t => f.bits.testBit t || !candidate n x y f.p f.e t) (width R + f.p)

def shift (R j : ℕ) (f : Rule) : ℕ :=
  (f.e*j + f.p - ((1+f.e)*R) % f.p) % f.p

def row (R j : ℕ) : List Rule → ℕ
  | [] => 2 ^ (width R) - 1
  | f :: fs => (f.bits >>> shift R j f) &&& row R j fs

def emptyBox (R n x y : ℕ) (fs : List Rule) : Bool :=
  fs.all (valid R n x y) && every (fun j => row R j fs == 0) (width R)

lemma cast_mod {p : ℕ} [NeZero p] (z : ℕ) :
    ((z%p : ℕ) : ZMod p) = (z : ZMod p) := by
  rw [← ZMod.val_natCast p z,ZMod.natCast_zmod_val]

variable {a b : GaussianInt} {n x y R i j p e t : ℕ}

lemma at_candidate (hp : p.Prime) (d : 3 ∣ p-1) (he : (e : ZMod p) * e = -1)
    (eqn : a^3 + b^5 = gauss x y ^ n)
    (hb : (t : ZMod p) = evalAt (e : ZMod p) b) :
    candidate n x y p e t = true := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h := (sieve hp d he eqn).1
  let z := ((x+y*e)^n%p+p-t^5%p)%p
  have zz : (z : ZMod p) =
      (evalAt (e : ZMod p) (gauss x y))^n - (evalAt (e : ZMod p) b)^5 := by
    have hi : t^5 % p ≤ (x+y*e)^n % p + p :=
      (Nat.mod_lt _ hp.pos).le.trans (Nat.le_add_left _ _)
    dsimp [z]
    rw [cast_mod,Nat.cast_sub hi,Nat.cast_add,cast_mod,cast_mod,
      ZMod.natCast_self,add_zero,Nat.cast_pow,Nat.cast_pow,hb]
    simp [evalAt,gauss]
  rw [← zz] at h
  change (z == 0 || z^((p-1)/3) % p == 1 % p) = true
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  rcases h with hz|hz
  · have h' := congrArg ZMod.val hz
    rw [ZMod.val_natCast,ZMod.val_zero] at h'
    exact .inl ((Nat.mod_eq_of_lt (show z<p from Nat.mod_lt _ hp.pos)).symm.trans h')
  · rw [← Nat.cast_pow] at hz
    have h' := congrArg ZMod.val hz
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod] at h'
    exact .inr h'

lemma usedBit {f : Rule}
    (ok : valid R n x y f = true)
    (eqn : a^3 + b^5 = gauss x y ^ n)
    (hi : (i : ℤ) = b.re + R) (hj : (j : ℤ) = b.im + R)
    (il : i < width R) :
    (f.bits >>> shift R j f).testBit i = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hp,hd⟩,he⟩,coverage⟩ := ok
  let : NeZero f.p := ⟨hp.ne_zero⟩
  have lt : shift R j f < f.p := Nat.mod_lt _ hp.pos
  have bound : shift R j f + i < width R + f.p := by omega
  have h := applyEvery coverage bound
  have image : ((shift R j f + i : ℕ) : ZMod f.p) = evalAt (f.e : ZMod f.p) b := by
    have hi' := congrArg (fun z : ℤ => (z : ZMod f.p)) hi
    have hj' := congrArg (fun z : ℤ => (z : ZMod f.p)) hj
    simp only [Int.cast_natCast,Int.cast_add] at hi' hj'
    have hle : ((1+f.e)*R) % f.p ≤ f.e*j + f.p :=
      (Nat.mod_lt _ hp.pos).le.trans (Nat.le_add_left _ _)
    unfold shift evalAt
    rw [Nat.cast_add,cast_mod,Nat.cast_sub hle,cast_mod,Nat.cast_add,
      ZMod.natCast_self,add_zero,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hi',hj']
    ring
  have good := at_candidate hp hd he eqn image
  rw [Nat.testBit_shiftRight]
  simpa only [good, Bool.not_true, Bool.or_false] using h

lemma inRow {fs : List Rule}
    (ok : fs.all (valid R n x y) = true)
    (eqn : a^3 + b^5 = gauss x y ^ n)
    (hi : (i : ℤ) = b.re + R) (hj : (j : ℤ) = b.im + R)
    (il : i < width R) :
    (row R j fs).testBit i = true := by
  induction fs with
  | nil => simp [row, Nat.testBit_two_pow_sub_one, il]
  | cons f fs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [row,Nat.testBit_and, Bool.and_eq_true]
    exact ⟨usedBit ok.1 eqn hi hj il,ih ok.2⟩

theorem exclude {fs : List Rule} {cap : ℕ}
    (clear : emptyBox R n x y fs = true)
    (fits : cap < (R+1)^2)
    (hb : b.norm.natAbs ≤ cap) :
    a^3 + b^5 ≠ gauss x y ^ n := by
  intro eqn
  obtain ⟨br,bi⟩ := GBCrowdBounds.coordinates b hb fits
  let i := (b.re + R).toNat
  let j := (b.im + R).toNat
  have hi : (i : ℤ) = b.re + R := by dsimp [i]; omega
  have hj : (j : ℤ) = b.im + R := by dsimp [j]; omega
  have il : i < width R := by unfold width; omega
  have jl : j < width R := by unfold width; omega
  rw [emptyBox, Bool.and_eq_true] at clear
  have live := inRow clear.1 eqn hi hj il
  have dead : row R j fs = 0 := by simpa using applyEvery clear.2 jl
  simp only [dead, Nat.zero_testBit, Bool.false_eq_true] at live

#print axioms exclude
end GBCrowdBits
