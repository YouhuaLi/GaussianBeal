import G5Mul
namespace Grid335
open Sieve335
set_option maxRecDepth 60000
set_option maxHeartbeats 25000000
structure Field where
  p : Nat
  sq : Nat
  ten : Nat
  samples : Nat

def proj5 (r s : Nat) :=
  r^5+10*r^3*s^2+10*r^2*s^3+10*r*s^4+3*s^5
def side5 (r s : Nat) :=
  5*s*(r^4+2*r^3*s+4*r^2*s^2+3*r*s^3+s^4)
def tenth (p r s : Nat) := 4*side5 r s+(p-7)*proj5 r s
def row (g : Field) (r : Nat) :=
  (g.samples >>> (r*g.p)) % 2^g.p
def powers (g : Field) :=
  spanB (fun u => g.sq.testBit (((g.p-3)*u^2)%g.p) && g.ten.testBit (u^10%g.p)) 0 g.p
def rowOk (g : Field) (r : Nat) :=
  spanB (fun k =>
    !(g.sq.testBit (proj5 r (5*k)%g.p) && g.ten.testBit (tenth g.p r (5*k)%g.p)) ||
    (row g r).testBit k) 0 g.p
def audited (g : Field) := powers g=true ∧ spanB (rowOk g) 0 g.p=true

structure Table where
  g : Field
  e : Nat
  h : Nat
  k : Nat
  m : Nat

def ready (c : Table) : Prop :=
  7≤c.g.p ∧ c.g.p≤281 ∧ c.e<c.g.p ∧ 818≤c.g.p*c.k ∧
  (c.e*c.e+1)%c.g.p=0 ∧ (c.h*5)%c.g.p=1 ∧
  audited c.g ∧ valid c.g.p c.e c.k c.m=true

def shift (c : Table) (x y : Nat) :=
  (c.h*(x+c.e*y)+(c.g.p-129%c.g.p)*(1+c.e))%c.g.p

def stripe (c : Table) (a b : Nat) :=
  c.m * row c.g ((3*a+c.e*(3*b))%c.g.p)

def clip (c : Table) (a b x y : Nat) := stripe c a b >>> (280+shift c x y)



end Grid335
