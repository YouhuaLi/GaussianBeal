/-
Short certificates for wide boxes. It suffices to check one period of each
mask, then a single bit-vector equality transports the result to the full row.
-/
import GBBatch
namespace GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

def shortValid (R n x y : ℕ) (f : Rule) : Bool :=
  decide f.p.Prime && decide (3 ∣ f.p-1) &&
    decide ((f.e : ZMod f.p) * f.e = -1) &&
    (((f.bits >>> f.p) &&& (2^width R-1)) == (f.bits &&& (2^width R-1))) &&
    every (fun t => f.bits.testBit t || !candidate n x y f.p f.e t) f.p

lemma periodic {w p t b : ℕ} (hp : 0 < p)
    (cycle : (b >>> p) &&& (2^w-1) = b &&& (2^w-1)) (bound : t < w + p) :
    b.testBit t = b.testBit (t%p) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases lt_or_ge t p with h|h
    · rw [Nat.mod_eq_of_lt h]
    · have ht : t-p < w := by omega
      have hit := congrArg (fun z : ℕ => z.testBit (t-p)) cycle
      simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,ht,decide_true,
        Bool.and_true,Nat.testBit_shiftRight,Nat.add_sub_of_le h] at hit
      calc
        b.testBit t = b.testBit (t-p) := hit
        _ = b.testBit ((t-p)%p) := ih _ (by omega) (by omega)
        _ = b.testBit (t%p) := by rw [Nat.mod_eq_sub_mod h]


theorem everyOf {f : ℕ → Bool} {m : ℕ}
    (h : ∀ k, k < m → f k = true) : every f m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [every, Bool.and_eq_true]
    exact ⟨h m (by omega),ih (fun k hk => h k (by omega))⟩

lemma extendPeriod {n x y R : ℕ} {f : Rule}
    (ok : shortValid R n x y f = true) : valid R n x y f = true := by
  simp only [shortValid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨h,cycle⟩,cover⟩ := ok
  have hp := h.1.1.pos
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h,everyOf ?_⟩
  intro i hi
  have k := applyEvery cover (Nat.mod_lt i hp)
  have eq : candidate n x y f.p f.e (i%f.p) = candidate n x y f.p f.e i := by
    dsimp only [candidate]
    rw [← Nat.pow_mod i 5 f.p]
  change (f.bits.testBit i || !candidate n x y f.p f.e i) = true
  rw [periodic hp cycle hi,← eq]
  exact k

def compact (radius : ℕ → ℕ) (d : Entry) : Bool :=
  let R := radius (norm d.x d.y)
  d.rules.all (shortValid R d.n d.x d.y) &&
    d.holes.all (dividesAt R d.x d.y) &&
    every (fun j => (row R j d.rules ||| exceptions j d.holes) == exceptions j d.holes)
      (width R)

lemma extendBatch {radius : ℕ → ℕ} {data : List Entry}
    (ok : data.all (compact radius) = true) : data.all (checked radius) = true := by
  apply List.all_eq_true.mpr
  intro d h
  have inv := List.all_eq_true.mp ok d h
  simp only [compact,checked,Bool.and_eq_true] at inv ⊢
  exact ⟨⟨List.all_eq_true.mpr (fun f hf => extendPeriod (List.all_eq_true.mp inv.1.1 f hf)),
    inv.1.2⟩,inv.2⟩

#print axioms extendBatch
end GBCrowdBits
