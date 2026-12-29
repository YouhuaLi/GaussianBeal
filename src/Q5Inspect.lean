import Q5Set
import Q5Pad7
import Q5Pad11
import Q5Pad13
namespace Sieve335
open QuinticScan
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
def repeatBit (m step : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => m ||| (repeatBit m step n <<< step)
def zone5 : Nat := repeatBit (repeatBit (repeatBit (repeatBit (2^7-1) 19 8) 380 6) 6840 9) 143640 7
def origin : P → P
  | (a,b,c,d,e) => ((a+562)%180-562,(b+683)%180-683,(c+475)%180-475,(d+763)%180-763,(e+589)%180-589)
def moveN (p q : Int) (x : Int) := (q*x%p).toNat
def offset (p q : Int) : P → Nat
  | (a,b,c,d,e) => pos (moveN p q a) (moveN p q b) (moveN p q c) (moveN p q d) (moveN p q e)
def test5 (z : P) : Nat :=
  (pad7 >>> offset 7 3 z) &&& zone5 &&& (pad11 >>> offset 11 3 z) &&& (pad13 >>> offset 13 6 z)
def atCell (i : Nat) : P → P
  | (a,b,c,d,e) => (a+180*(i%19:Nat),b+180*(i/19%20:Nat),c+180*(i/380%18:Nat),
    d+180*(i/6840%21:Nat),e+180*(i/143640:Nat))
def top (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := 2^n
    let s := k >>> j
    if s == 0 then top k n else j + top s n
def direct (z : P) (v : Nat) : Nat → Bool
  | 0 => v == 0
  | n+1 => (v == 0) ||
    (let i := top v 22
     exactReject (atCell i z) && direct z (v ^^^ (1 <<< i)) n)
def visit (x y z : P) : Bool :=
  let a := origin (start x y z)
  direct a (test5 a) 8
def finish (x y : P) := more5.all (visit x y)
end Sieve335
