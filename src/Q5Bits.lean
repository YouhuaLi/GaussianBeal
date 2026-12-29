import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Sieve335
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
def spanB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && spanB f start n

theorem readSpan {f : Nat → Bool} {l n i : Nat}
    (h : spanB f l n = true) (hl : l ≤ i) (hu : i < l+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanB,Bool.and_eq_true] at h
    by_cases he : i = l+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem periodic {q m p i : ℕ} (hp : 0 < p) (eq : (q >>> p) % 2^m = q % 2^m)
    (hi : i < m+p) : q.testBit i = q.testBit (i%p) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hl : i < p
    · rw [Nat.mod_eq_of_lt hl]
    have h := congrArg (fun n : ℕ => n.testBit (i-p)) eq
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i-p < m),Bool.true_and,
      Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : p ≤ i)] at h
    rw [h,ih (i-p) (by omega) (by omega)]
    exact congrArg _ (Nat.mod_eq_sub_mod (by omega : p ≤ i)).symm


def zone (N period width : Nat) : Nat :=
  ((2^(N+period)-1)/(2^period-1))*(2^width-1)

def align (m N period step : Nat) : Bool :=
  let q := zone N period (period-step)
  (q % 2^period == 2^(period-step)-1) &&
  ((q >>> period) % 2^N == q % 2^N) &&
  ((m &&& q) == ((m >>> step) &&& q))

theorem jump {m N period step i : Nat} (ok : align m N period step = true)
    (hu : i<N) (hl : i%period<period-step) :
    m.testBit (step+i) = m.testBit i := by
  simp only [align,Bool.and_eq_true,beq_iff_eq] at ok
  have hp : 0<period := by omega
  let q := zone N period (period-step)
  have hq : q.testBit i = true := by
    rw [periodic hp ok.1.2 (by omega : i<N+period)]
    have v := congrArg (fun n : Nat => n.testBit (i%period)) ok.1.1
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt i hp),Bool.true_and,
      Nat.testBit_two_pow_sub_one,decide_eq_true hl] at v
    exact v
  have hv : (m &&& q).testBit i = ((m >>> step) &&& q).testBit i :=
    congrArg (fun n : Nat => n.testBit i) ok.2
  simp only [Nat.testBit_and,hq,Bool.and_true,Nat.testBit_shiftRight] at hv
  exact hv.symm

theorem roll {m N p w s : Nat} (ok : align m N (s*w) (s*p)=true)
    (hp : 0<p) {r j b : Nat} (hr : r<s) (hj : j<w) (hu : r+s*(j+w*b)<N) :
    m.testBit (r+s*(j+w*b))=m.testBit (r+s*(j%p+w*b)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j<p
    · rw [Nat.mod_eq_of_lt h]
    have e : r+s*(j+w*b)=s*p+(r+s*(j-p+w*b)) := by
      rw [show j+w*b=p+(j-p+w*b) by omega,mul_add s p];omega
    have k : r+s*(j-p)<s*w-s*p := by
      have h₁ := Nat.mul_le_mul_left s (show j+1≤w by omega)
      rw [Nat.mul_add,Nat.mul_one,show j=(j-p)+p by omega,Nat.mul_add] at h₁
      omega
    have t : (r+s*(j-p+w*b))%(s*w)<s*w-s*p := by
      rw [show r+s*(j-p+w*b)=r+s*(j-p)+s*w*b by ring,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : r+s*(j-p)<s*w)]
      exact k
    rw [e,jump ok (by omega) t,ih _ (by omega) (by omega) (by omega),
      ←Nat.mod_eq_sub_mod (show p≤j by omega)]
end Sieve335
