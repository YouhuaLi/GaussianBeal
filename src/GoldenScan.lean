import Std.Data.HashSet.Basic

/- Integer-only sieve over the two projections of a Gaussian pair.
   In each component the fourth coordinate is the imaginary part of s. -/
namespace GoldenScan
set_option autoImplicit false
set_option maxRecDepth 18000
abbrev Pair := Int × Int
abbrev Row := Int × Int × Int × Int

def P (r s : Int) :=
  r^5+10*r^3*s^2+10*r^2*s^3+10*r*s^4+3*s^5
def Q (r s : Int) :=
  5*s*(r^4+2*r^3*s+4*r^2*s^2+3*r*s^3+s^4)
def H (r s : Int) := 4*Q r s-7*P r s

def gate5 (x : Pair) : Bool :=
  let u := H x.1 x.2 % 25
  decide (u=1 ∨ u=24)
def gate (p : Nat) (x : Pair) : Bool :=
  let a := P x.1 x.2 % (p:Int)
  let b := H x.1 x.2 % (p:Int)
  (List.range p).any (fun w => decide (b=(w:Int)^10 % (p:Int))) &&
  (List.range p).any (fun y => decide (a=(-3*(y:Int)^2) % (p:Int)))

def grid (p : Nat) : List Pair :=
  (List.range p).flatMap fun (x : Nat) => (List.range p).map fun (y : Nat) => ((x:Int),(y:Int))
def use5 := (grid 5).filter gate5
def use61 := (grid 61).filter (gate 61)

def pre (p : Nat) : Array Bool :=
  Array.ofFn fun i : Fin (p*p) => gate p (↑(i.val / p),↑(i.val % p))

@[inline] def image (p : Nat) (i a b c d : Int) : Pair :=
  ((a+i*b)%(p:Int),(c+i*d)%(p:Int))
@[inline] def get (p : Nat) (arr : Array Bool) (x : Pair) : Bool :=
  (arr[x.1.toNat*p+x.2.toNat]?).getD false
@[inline] def pass (p : Nat) (arr : Array Bool) (i a b c d : Int) : Bool :=
  get p arr (image p i a b c d) && get p arr (image p (-i) a b c d)

def reject (s t u : Array Bool) (a b c d : Int) : Bool :=
  (decide (a=0 ∧ b=0)) || !pass 241 s 64 a b c d ||
  !pass 181 t 19 a b c d || !pass 281 u 53 a b c d

def combine (x y : Int) := 61*x-60*y
def realPart (a b c d : Int) := combine (3*(a+b)) (31*(c+d))
def imagPart (a b c d : Int) := combine (b-a) (25*(c-d))

def visit (step lim : Int) (f : Int → Bool) : Nat → Int → Bool
  | 0, _ => true
  | n+1, x => decide (lim<x) || (f x && visit step lim f n (x+step))

@[inline] def realVisits (k : Int) (f : Int → Bool) :=
  visit 915 790 f 2 ((306*k+790)%915-790)
@[inline] def sideVisits (k : Int) (f : Int → Bool) :=
  visit 305 644 f 5 ((k+644)%305-644)

def block (s t u : Array Bool) (a b c d : Pair) : Bool :=
  realVisits (realPart a.1 b.1 c.1 d.1) fun x =>
  realVisits (imagPart a.1 b.1 c.1 d.1) fun y =>
  sideVisits (realPart a.2 b.2 c.2 d.2) fun z =>
  sideVisits (imagPart a.2 b.2 c.2 d.2) (reject s t u x y z)

def clear : Bool :=
  let s := pre 241
  let t := pre 181
  let u := pre 281
  use5.all fun a => use5.all fun b =>
    use61.all fun c => use61.all (block s t u a b c)

end GoldenScan
