import Q5Bits
namespace Grid335
open Sieve335
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def sparse (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (1 <<< u i) + sparse u i
def spaced (u : Nat → Nat) (p n : Nat) : Bool :=
  spanB (fun i => decide (u i+p≤u (i+1))) 0 n

theorem noCarry {u : Nat → Nat} {p n b : Nat}
    (g : spaced u p n=true) (lb : b<2^p) :
    sparse u n*b < 2^(u n) ∧
    ∀ i j, i<n → b.testBit j=true → (sparse u n*b).testBit (u i+j)=true := by
  induction n with
  | zero =>
    refine ⟨by rw [sparse,zero_mul]; exact Nat.two_pow_pos _,?_⟩
    intros;omega
  | succ n ih =>
    rw [spaced,spanB,Bool.and_eq_true,Nat.zero_add,decide_eq_true_eq] at g
    obtain ⟨lo,hi⟩ := ih g.2
    rw [sparse,Nat.shiftLeft_eq,one_mul,add_mul]
    constructor
    · have t := Nat.mul_le_mul_left (2^(u n)) lb
      rw [Nat.mul_succ,←Nat.pow_add] at t
      exact lt_of_lt_of_le (by omega : 2^(u n)*b+sparse u n*b<2^(u n+p))
        (Nat.pow_le_pow_right (by decide) g.1)
    intro i j hn hj
    rw [Nat.two_pow_add_eq_or_of_lt lo,Nat.testBit_or]
    by_cases e : i=n
    · rw [e,Nat.testBit_two_pow_mul,decide_eq_true (by omega : u n+j≥u n),
          Nat.add_sub_cancel_left,hj];rfl
    rw [hi i j (by omega) hj,Bool.or_true]

def landing (p e y : Nat) := (280+(p-e)*y)%p
def site (p e k i : Nat) := 1205*(i/k)+landing p e (i/k) + p*(i%k)
def valid (p e k m : Nat) : Bool :=
  spaced (site p e k) p (258*k) && (sparse (site p e k) (258*k) == m)

theorem typed {p e k m : ℕ} (ok : valid p e k m=true) (hp : 0<p) (lp : p≤281)
    (hk : 818≤p*k) {row : Nat} (r : row<2^p)
    {x y t : Nat} (hx : x<258) (hy : y<258) (ht : t<p)
    (on : row.testBit ((280+x+t-landing p e y)%p)=true) :
    ((m*row) >>> (280+t)).testBit (x+1205*y)=true := by
  rw [valid,Bool.and_eq_true,beq_iff_eq] at ok
  have j : 0<k := Nat.pos_of_mul_pos_left (by omega : 0<p*k)
  let z := 280+x+t-landing p e y
  have lo : landing p e y<p := Nat.mod_lt _ hp
  have h : z/p<k := (Nat.div_lt_iff_lt_mul hp).mpr (by unfold z;rw [Nat.mul_comm];omega)
  have a : k*y+z/p<258*k := by
    have b := Nat.mul_le_mul_left k hy
    rw [Nat.mul_succ,Nat.mul_comm k 258] at b;omega
  have b := (noCarry ok.1 r).2 _ (z%p) a on
  have ix : site p e k (k*y+z/p)+z%p=280+t+(x+1205*y) := by
    rw [site,Nat.mul_add_div j,Nat.div_eq_of_lt h,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
    have u := Nat.mod_add_div z p
    unfold z at *
    omega
  rw [ix,ok.2] at b
  rw [Nat.testBit_shiftRight]
  exact b
end Grid335
