import Q5Bits
import QuinticScan
namespace Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000

theorem bySpan {n : Nat} {f : Nat → Bool} (h : ∀ i, i<n → f i=true) :
    spanB f 0 n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spanB,Bool.and_eq_true,Nat.zero_add]; exact ⟨h n (by omega),ih (by intros; apply h; omega)⟩

theorem mergeSpan {l a b : Nat} {f : Nat → Bool}
    (h : spanB f l a = true) (g : spanB f (l+a) b=true) :
    spanB f l (a+b)=true := by
  induction b with
  | zero => exact h
  | succ b ih =>
    rw [spanB,Bool.and_eq_true] at g
    rw [Nat.add_succ,spanB,Bool.and_eq_true,←Nat.add_assoc]
    exact ⟨g.1,ih g.2⟩

def pos (a b c d e : Nat) := a+19*(b+20*(c+18*(d+21*e)))
def diag (p a b c d e : Nat) : Bool :=
  let (_,b',_,d',e') := QuinticScan.out (a,b,c,d,e)
  decide (e'%(p:ℤ)=0 ∧ (b'+3*d')%(p:ℤ)=0)

def ray (m p a b c d e : Nat) : Bool :=
  !(diag p a b c d e) ||
  spanB (fun t => m.testBit (pos (a*t%p) (b*t%p) (c*t%p) (d*t%p) (e*t%p))) 0 p

def plane (m p c d e : Nat) :=
  spanB (fun b => spanB (fun a => ray m p a b c d e) 0 p) 0 p
def slab (m p d e : Nat) := spanB (fun c => plane m p c d e) 0 p
def edge (m p : Nat) :=
  plane m p 1 0 0 && spanB (fun a => ray m p a 1 0 0 0) 0 p &&
  ray m p 1 0 0 0 0 && m.testBit 0
def projective (m p : Nat) :=
  spanB (fun d => slab m p d 1) 0 p && slab m p 1 0 && edge m p
end Sieve335
