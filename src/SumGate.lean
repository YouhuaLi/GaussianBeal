import SumFactor

namespace QuartSum
open GaussianBealOdd QuartDiff Twin
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {a b x y : G} {p k i j : ℕ}

structure Row where
  pat : ℕ
  block : ℕ

structure Mask where
  q : ℕ
  e : ℕ
  sq : ℕ
  isq : ℕ
  times : ℕ
  rows : List Row

def width (k : ℕ) := 2*k+1

def pt (k i j : ℕ) : G := ⟨(i:ℤ)-k,(j:ℤ)-k⟩

def get (g : Mask) (u : ℕ) := g.rows.getD u ⟨0,0⟩

def tag (g : Mask) (x : G) := val g.q g.e x

def atPow (g : Mask) (p u : ℕ) := u^p % g.q

def allow (p : ℕ) (g : Mask) (u v : ℕ) : Bool :=
  let r := atPow g p u
  let s := atPow g p v
  (!(r==0) || !(s==0)) && g.sq.testBit ((r+s)%g.q) && g.isq.testBit ((r+(g.q-s))%g.q)

def squareOK (g : Mask) : Bool :=
  spanB (fun i => g.sq.testBit ((2*i^2)%g.q) &&
    g.isq.testBit ((2*g.e*i^2)%g.q)) 0 g.q

def offset (k : ℕ) (g : Mask) (j : ℕ) :=
  (g.e*j + (g.q - ((1+g.e)*k)%g.q)) % g.q

def expanded (g : Mask) (u : ℕ) := (get g u).block * g.times

def rowOK (k p : ℕ) (g : Mask) (u : ℕ) : Bool :=
  let r := (get g u).pat
  let w := width k
  (r >>> g.q) % 2^w == r % 2^w &&
  spanB (fun v => !(allow p g u v) || r.testBit v) 0 g.q &&
  spanB (fun j => (expanded g u >>> (w*j)) % 2^w ==
    (r >>> offset k g j) % 2^w) 0 w

def valid (k p : ℕ) (g : Mask) : Bool :=
  decide (1 < g.q) && (g.e*g.e+1)%g.q == 0 && squareOK g &&
  spanB (rowOK k p g) 0 g.q

variable {g : Mask}

theorem allowed (hq : 1 < g.q) (he : (g.e*g.e+1)%g.q=0)
    (hs : squareOK g = true) (r : Roots a b x y p) :
    allow p g (tag g x) (tag g y) = true := by
  let : Fact (1 < g.q) := ⟨hq⟩
  have h0 : 0 < g.q := by omega
  have hv (z : G) : (tag g z : ZMod g.q) = evalHom he z := cast_val h0 he _
  have hw (z : G) : (atPow g p (tag g z) : ZMod g.q) = evalHom he (z^p) := by
    rw [atPow,ZMod.natCast_mod,Nat.cast_pow,hv,map_pow]
  have nz : (!(atPow g p (tag g x)==0) || !(atPow g p (tag g y)==0)) = true := by
    by_contra hc
    by_cases h1 : atPow g p (tag g x)=0
    case neg => exact hc (by simp [h1])
    by_cases h2 : atPow g p (tag g y)=0
    case neg => exact hc (by simp [h2])
    have hh := And.intro h1 h2
    have zx := hw x
    have zy := hw y
    rw [hh.1,Nat.cast_zero] at zx
    rw [hh.2,Nat.cast_zero] at zy
    obtain ⟨u,v,h⟩ := r.cp
    have ht := congrArg (evalHom he) h
    rw [map_add,map_mul,map_mul,←zx,←zy,mul_zero,mul_zero,add_zero,map_one] at ht
    exact zero_ne_one ht
  have ij : evalHom he J = (g.e : ZMod g.q) := by
    rw [←cast_val h0 he, val_eq h0]
    simp [J]
  have lim (z : G) : tag g z < 0+g.q := by rw [zero_add];exact val_lt h0 _ _
  have ha := readSpan hs (Nat.zero_le _) (lim a)
  have hb := readSpan hs (Nat.zero_le _) (lim b)
  rw [Bool.and_eq_true] at ha hb
  have h1 : (atPow g p (tag g x)+atPow g p (tag g y))%g.q = (2*(tag g a)^2)%g.q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ g.q).mp
    rw [Nat.cast_add,hw,hw,←map_add,r.plus,map_mul,map_ofNat,map_pow,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,hv]
  have h2 : (atPow g p (tag g x)+(g.q-atPow g p (tag g y)))%g.q =
      (2*g.e*(tag g b)^2)%g.q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ g.q).mp
    have hy : atPow g p (tag g y) ≤ g.q := (Nat.mod_lt _ h0).le
    rw [Nat.cast_add,Nat.cast_sub hy,ZMod.natCast_self,zero_sub,←sub_eq_add_neg,hw,hw,
        ←map_sub,r.minus,map_mul,map_mul,map_ofNat,ij,map_pow,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_pow,hv]
  simp only [allow,nz,h1,h2,ha.1,hb.2,Bool.and_self]

theorem readMask (ok : valid k p g = true) (r : Roots a b x y p)
    (hi : i < width k) (hj : j < width k) (hy : y=pt k i j) :
    (expanded g (tag g x)).testBit (width k*j+i) = true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hq,he⟩,hs⟩,h⟩ := ok
  have h0 : 0 < g.q := by omega
  have lim (z : G) : tag g z < 0+g.q := by rw [zero_add];exact val_lt h0 _ _
  have ht := readSpan h (Nat.zero_le _) (lim x)
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨hr,hv⟩,hj'⟩ := ht
  have hit := readSpan hv (Nat.zero_le _) (lim y)
  simp only [allowed hq he hs r,Bool.not_true,Bool.false_or] at hit
  have line := readSpan (i:=j) hj' (Nat.zero_le _) (by omega)
  rw [beq_iff_eq] at line
  have t := congrArg (fun n : ℕ => n.testBit i) line
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight] at t
  have bound : offset k g j < g.q := Nat.mod_lt _ h0
  have eq : (offset k g j + i) % g.q = tag g y := by
    rw [hy,tag,val_shift_by (k:=k) h0 (by simp [pt]) (by simp [pt])]
    have hi : ((pt k i j).re + (k:ℤ)).toNat = i := by simp [pt]
    have hj : ((pt k i j).im + (k:ℤ)).toNat = j := by simp [pt]
    rw [hi,hj,offset,Nat.mod_add_mod]
    congr 1;ring
  rwa [t,periodic h0 hr (by omega : offset k g j+i<width k+g.q),eq]

#print axioms readMask
end QuartSum
