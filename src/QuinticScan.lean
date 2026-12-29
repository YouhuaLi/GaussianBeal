import Std.Data.HashSet.Basic

/- Exact signed arithmetic for the unit-twisted quintic over the five-dimensional
   coordinate lattice. The sieve uses periods 4, 9, 5 and 7, then a lookup at 11. -/
namespace QuinticScan
set_option autoImplicit false
set_option maxRecDepth 18000
abbrev P := Int × Int × Int × Int × Int

def fromBasis : P → P
  | (a,b,c,d,e) => (-a+b+2*c+2*d-3*e,a+b+c-2*d+2*e,a-d+3*e,2*d-e,d-e)

def times : P → P → P
  | (a,b,c,d,e),(s,t,u,v,w) =>
    let z8 := e*w
    let z7 := d*w+e*v
    let z6 := c*w+d*v+e*u+5*z8
    let z5 := b*w+c*v+d*u+e*t+5*z7
    (a*s+4*z5,
     a*t+b*s+4*z6-5*z5,
     a*u+b*t+c*s+4*z7-5*z6,
     a*v+b*u+c*t+d*s+4*z8-5*z7+5*z5,
     a*w+b*v+c*u+d*t+e*s-5*z8+5*z6)

def out (x : P) : P :=
  let a := fromBasis x
  let b := times a a
  times (25,-41,12,32,-15) (times a (times b b))

def gate (p : Int) (x : P) : Bool :=
  let (a,b,c,d,e) := out x
  let k := if p=5 then 25 else p
  decide (e%k=0 ∧ (b+3*d)%k=0 ∧
    (p=4 → (c+d)%2≠0) ∧
    (p=9 → (a-d)%3=0 ∧ (c+2*d)%3≠0) ∧
    (p=5 → d%5≠0 ∧ (a+6*c+14*d)%25=0))

def exactReject (x : P) : Bool :=
  let (_,b,_,d,e) := out x
  decide (e≠0 ∨ b+3*d≠0)

def grid (p : Nat) : List P :=
  let l := (List.range p).map Int.ofNat
  l.flatMap fun a => l.flatMap fun b => l.flatMap fun c =>
    l.flatMap fun d => l.map fun e => (a,b,c,d,e)
def legal (p : Nat) : List P := (grid p).filter (gate p)

def combine (x y z : Int) := 45*x+100*y+36*z
def start : P → P → P → P
  | (a,b,c,d,e),(f,g,h,i,j),(k,l,m,n,o) =>
    (combine a f k,combine b g l,combine c h m,combine d i n,combine e j o)


end QuinticScan
