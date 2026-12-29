import IsoStep
import I27Basics

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 2400

namespace Reverse

open Twin (spanB readSpan val val_lt cast_val)
variable {D r w u : G} {p e : ℕ}

def validMap (p e : ℕ) := decide (0<p ∧ (e*e+1)%p=0)

def noFourth (D r : G) (p e : ℕ) : Bool :=
  let R := (val p e r)^2
  let T := val p e D * R
  validMap p e && spanB (fun i => decide ((i^2+R)^2%p ≠ T%p)) 0 p

def noSquare (D : G) (p e : ℕ) : Bool :=
  validMap p e && spanB (fun i => decide (i^2%p ≠ val p e D%p)) 0 p

theorem reject4 (h : (u^2+r^2)^2=D*r^2) (c : noFourth D r p e = true) : False := by
  simp only [noFourth,validMap,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨hp,he⟩,c⟩ := c
  have ck := readSpan c (Nat.zero_le _) (by simpa using val_lt hp e u)
  apply of_decide_eq_true ck
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,cast_val hp he]
  simpa only [map_pow,map_mul,map_add] using congrArg (Twin.evalHom he) h

theorem reject2 (h : u^2=D) (c : noSquare D p e = true) : False := by
  simp only [noSquare,validMap,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨hp,he⟩,c⟩ := c
  have ck := readSpan c (Nat.zero_le _) (by simpa using val_lt hp e u)
  apply of_decide_eq_true ck
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  rw [Nat.cast_pow,cast_val hp he,cast_val hp he,←map_pow,h]

inductive EndCert where
  | no (p e : ℕ)
  | yes (p e : ℕ) (z v : G)

local instance (a b : G) : Decidable (a∣b) :=
  decidable_of_iff (b%a=0) EuclideanDomain.mod_eq_zero

def lastCheck (D r : G) : EndCert → Bool
  | .no p e => noFourth D r p e
  | .yes p e z v =>
    decide (z^2=D ∧ v^2=(z-r)*r ∧ (r+v∣r-v ∨ r-v∣r+v)) && noSquare ((-z-r)*r) p e

theorem lastOk {c : EndCert} (hw : w^2=D) (hu : u^2=(w-r)*r) (chk : lastCheck D r c=true) :
    r+u∣r-u ∨ r-u∣r+u := by
  cases c with
  | no p e =>
    exfalso
    apply reject4 (u:=u) _ chk
    rw [hu,←hw]
    ring
  | yes p e z v =>
    rw [lastCheck,Bool.and_eq_true] at chk
    obtain ⟨hz,hv,hd⟩ := of_decide_eq_true chk.1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hz.symm) with h|h
    · rw [h] at hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hv.symm) with h|h
      · exact h.symm ▸ hd
      rw [h,sub_neg_eq_add,←sub_eq_add_neg]
      exact hd.symm
    rw [h] at hu
    exact (reject2 hu chk.2).elim

def checkpoint (j : Case) (q : Qx) := lastCheck (q.a^3*q.b+j.k*q.b^4) (10*j.δ*q.b^2)

variable {j : Case} {x y : K} {a b : G} {q : Qx} {c : EndCert}

theorem stop_ok (p : On (g j.k) x y) (h : q.valid x) (chk : checkpoint j q c=true)
    (t : Test j y a b) : a∣b ∨ b∣a := by
  have n := gn h.1
  have f : (y*g q.b^2)^2=g (q.a^3*q.b+j.k*q.b^4) := by
    unfold On at p
    rw [h.2,Qx.val] at p
    rw [mul_pow,p,map_add,map_mul,map_mul,map_pow,map_pow]
    field_simp
  obtain ⟨w,e⟩ := power_int (by decide : 2≠0) f
  rw [e,←map_pow] at f
  have d := inj f
  obtain ⟨v,hv,vab⟩ := t
  let r := 10*j.δ*q.b^2
  have l : (v*g r)^2=g ((w-r)*r) := by
    rw [map_mul g (w-r) r,map_sub,←e,hv]
    unfold r
    simp only [map_mul,map_pow,map_ofNat]
    ring
  obtain ⟨u,ub⟩ := power_int (by decide : 2≠0) l
  rw [ub,←map_pow] at l
  have m := inj l
  have m1 := lastOk d m chk
  have nr : r≠0 := mul_ne_zero (mul_ne_zero (by decide) j.δ_ne) (pow_ne_zero _ h.1)
  apply divisors (u:=u) nr _ m1
  apply inj
  rw [map_mul,map_mul,←ub,←vab]
  ring


theorem endProof {qs : List Qx} {cs : List EndCert}
    (lo : Covered j 900 qs) (cert : paired (checkpoint j) qs cs = true) : Final j := by
  intro x y a b p v t
  obtain ⟨q,h,f⟩ := lo p v
  obtain ⟨c,chk⟩ := paired_read cert h
  exact stop_ok p f chk t

#print axioms endProof

end Reverse
end GB355.Isogeny
