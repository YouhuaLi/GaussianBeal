import Q5Inspect
namespace Sieve335
open QuinticScan
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem repeat_on {m step n j i : ℕ} (h : m.testBit i=true) (hj : j<n) :
    (repeatBit m step n).testBit (i+step*j)=true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [repeatBit,Nat.testBit_or]
    cases j with
    | zero => simp [h]
    | succ j =>
      rw [Nat.testBit_shiftLeft,Nat.mul_succ]
      simp only [decide_eq_true (by omega : i+(step*j+step)≥step),Bool.true_and,
        show i+(step*j+step)-step=i+step*j by omega,ih (by omega : j<n),Bool.or_true]

theorem inside {a b c d e : Nat} (ha : a<7) (hb : b<8) (hc : c<6) (hd : d<9) (he : e<7) :
    zone5.testBit (pos a b c d e)=true := by
  have h : (2^7-1:Nat).testBit a=true := by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true ha
  rw [pos,show a+19*(b+20*(c+18*(d+21*e)))=a+19*b+380*c+6840*d+143640*e by omega]
  exact repeat_on (repeat_on (repeat_on (repeat_on h hb) hc) hd) he

theorem clear_at {z : P} {v n i : Nat}
    (hc : direct z v n=true) (hv : v.testBit i=true) : exactReject (atCell i z)=true := by
  induction n generalizing v with
  | zero =>
    rw [direct,beq_iff_eq] at hc
    rw [hc] at hv
    simp at hv
  | succ n ih =>
    have nz : v≠0 := by rintro rfl; simp at hv
    rw [direct,beq_eq_false_iff_ne.mpr nz,Bool.false_or] at hc
    have u := Bool.and_eq_true _ _ |>.mp hc
    by_cases e : top v 22=i
    · rw [←e];exact u.1
    apply ih u.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_false e,hv]
    rfl

theorem lifted {a b c d e : Nat} {x y z t u : ℤ}
    (ha : a<7) (hb : b<8) (hc : c<6) (hd : d<9) :
    atCell (pos a b c d e) (x,y,z,t,u)=(x+180*a,y+180*b,z+180*c,t+180*d,u+180*e) := by
  simp only [pos,atCell,Prod.mk.injEq]
  omega

def aligned (m p : Nat) : Prop :=
  align m 2729160 19 p=true ∧ align m 2729160 380 (19*p)=true ∧
  align m 2729160 6840 (380*p)=true ∧ align m 2729160 143640 (6840*p)=true ∧
  align m 2729160 2729160 (143640*p)=true
theorem spread {m p a b c d e : Nat} (hp : 0<p) (lp : p≤13) (ok : aligned m p)
    (ha : a<19) (hb : b<20) (hc : c<18) (hd : d<21) (he : e<19) :
    m.testBit (pos a b c d e)=m.testBit (pos (a%p) (b%p) (c%p) (d%p) (e%p)) := by
  rcases ok with ⟨a1,a2,a3,a4,a5⟩
  have ga := Nat.mod_lt a hp
  have gb := Nat.mod_lt b hp
  have gc := Nat.mod_lt c hp
  have gd := Nat.mod_lt d hp
  have ge := Nat.mod_lt e hp
  have a0 : align m 2729160 19 (1*p)=true := (congrArg (align m 2729160 19) (one_mul p)).trans a1
  unfold pos
  calc
    _ = m.testBit ((a%p)+19*(b+20*(c+18*(d+21*e)))) := by
      have eq := roll (s:=1) (w:=19) (j:=a) (r:=0) (b:=b+20*(c+18*(d+21*e)))
        a0 hp (by omega) ha (by omega)
      refine Eq.trans ?_ (eq.trans ?_) <;> apply congrArg m.testBit <;> omega
    _ = m.testBit ((a%p)+19*((b%p)+20*(c+18*(d+21*e)))) := by
      have eq := roll (s:=19) (w:=20) (j:=b) (r:=a%p) (b:=c+18*(d+21*e))
        a2 hp (by omega) hb (by omega)
      refine Eq.trans ?_ (eq.trans ?_) <;> apply congrArg m.testBit <;> omega
    _ = m.testBit ((a%p)+19*((b%p)+20*((c%p)+18*(d+21*e)))) := by
      have eq := roll (s:=380) (w:=18) (j:=c) (r:=a%p+19*(b%p)) (b:=d+21*e)
        a3 hp (by omega) hc (by omega)
      refine Eq.trans ?_ (eq.trans ?_) <;> apply congrArg m.testBit <;> omega
    _ = m.testBit ((a%p)+19*((b%p)+20*((c%p)+18*((d%p)+21*e)))) := by
      have eq := roll (s:=6840) (w:=21) (j:=d) (r:=a%p+19*(b%p+20*(c%p))) (b:=e)
        a4 hp (by omega) hd (by omega)
      refine Eq.trans ?_ (eq.trans ?_) <;> apply congrArg m.testBit <;> omega
    _ = m.testBit ((a%p)+19*((b%p)+20*((c%p)+18*((d%p)+21*(e%p))))) := by
      have eq := roll (s:=143640) (w:=19) (j:=e) (r:=a%p+19*(b%p+20*(c%p+18*(d%p)))) (b:=0)
        a5 hp (by omega) he (by omega)
      refine Eq.trans ?_ (eq.trans ?_) <;> apply congrArg m.testBit <;> omega
end Sieve335
