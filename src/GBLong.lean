/-
Split verification of large rows into short independent pieces. The entire
list of rows must be covered. No interval or bitmap is trusted.
-/
import GBCycle
namespace GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

def spread (R p e bits : ℕ) : Rule :=
  ⟨p,e,bits * ((2^(((width R + 2*p - 1) / p)*p)-1)/(2^p-1))⟩

def line (R : ℕ) (d : Entry) (j : ℕ) : Bool :=
  (row R j d.rules ||| exceptions j d.holes) == exceptions j d.holes

def piece (R : ℕ) (d : Entry) (start len : ℕ) : Prop :=
  every (fun j => line R d (start+j)) len = true

instance (R : ℕ) (d : Entry) (start len : ℕ) : Decidable (piece R d start len) := by
  unfold piece
  infer_instance

theorem joinPiece {R : ℕ} {d : Entry} {l m n : ℕ}
    (a : piece R d l m) (b : piece R d (l+m) n) : piece R d l (m+n) := by
  apply everyOf
  intro k hk
  by_cases h : k < m
  · exact applyEvery (f:=fun i => line R d (l+i)) a h
  have v := applyEvery (f:=fun i => line R d (l+m+i)) b (show k-m < n by omega)
  change line R d (l+m+(k-m)) = true at v
  rwa [show l+m+(k-m) = l+k by omega] at v

def rulesOK (R : ℕ) (d : Entry) : Prop :=
  d.rules.all (shortValid R d.n d.x d.y) = true ∧ d.holes.all (dividesAt R d.x d.y) = true

instance (R : ℕ) (d : Entry) : Decidable (rulesOK R d) := by
  unfold rulesOK
  infer_instance

theorem boxOK {radius : ℕ → ℕ} {d : Entry} {R : ℕ}
    (eq : radius (norm d.x d.y) = R)
    (a : rulesOK R d) (b : piece R d 0 (width R)) :
    checked radius d = true := by
  simp only [checked,eq,Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr (fun f hf => extendPeriod (List.all_eq_true.mp a.1 f hf)),a.2⟩,?_⟩
  apply everyOf
  intro j hj
  simpa only [Nat.zero_add, line] using
    applyEvery (f:=fun i => line R d (0+i)) b hj

#print axioms joinPiece
#print axioms boxOK
end GBCrowdBits
