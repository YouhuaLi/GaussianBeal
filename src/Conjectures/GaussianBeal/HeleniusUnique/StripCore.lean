namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Test where
  p : Nat
  e : Nat
  bits : Nat

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Miss where
  i : Nat
  j : Nat
  re : Int
  im : Int

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Box where
  x : Nat
  y : Nat
  R : Nat
  tests : List Test
  skip : List Miss

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def width (R : Nat) : Nat := 2 * R + 1

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def test (R p e seed : Nat) : Test :=
  ⟨p,e,seed * ((2^(((width R + 2*p - 1) / p)*p)-1)/(2^p-1))⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def base (R : Nat) (d : Test) : Nat := d.p - ((1+d.e)*R) % d.p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def applyTest (R j : Nat) (d : Test) (v : Nat) : Nat :=
  if Nat.beq v 0 then 0 else
    Nat.land (Nat.shiftRight d.bits (Nat.mod (Nat.add (Nat.mul d.e j) (base R d)) d.p)) v

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def strip (R j : Nat) : List Test → Nat
  | [] => 2^width R-1
  | d::ds => applyTest R j d (strip R j ds)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def marked (j : Nat) : List Miss → Nat
  | [] => 0
  | d::ds => (if d.j = j then 2^d.i else 0) ||| marked j ds

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def clear (b : Box) (j : Nat) : Bool :=
  let v := strip b.R j b.tests
  if Nat.beq v 0 then true else
    let u := marked j b.skip
    (v ||| u) == u

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def check (b : Box) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => clear b (start+n) && check b start n

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem extract {b : Box} {start n : Nat} (yes : check b start n = true)
    (k : Nat) (lt : k < n) : clear b (start+k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at yes
    by_cases hk : k = n
    · rw [hk]
      exact yes.1
    · exact ih yes.2 (by omega)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem form {b : Box} {start n : Nat}
    (yes : ∀ k, k < n → clear b (start+k) = true) : check b start n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [check,Bool.and_eq_true]
    exact ⟨yes n (by omega),ih (fun k h => yes k (by omega))⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem join {b : Box} {l m n : Nat}
    (a : check b l m = true) (z : check b (l+m) n = true) : check b l (m+n) = true := by
  apply form
  intro k hk
  by_cases h : k < m
  · exact extract a k h
  have v := extract z (k-m) (by omega)
  rwa [show l+m+(k-m) = l+k by omega] at v

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def covered (b : Box) : Bool := check b 0 (width b.R)

end GBStrip
