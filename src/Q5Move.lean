import Q5Gather
import Q5Roll
import Q5Clear
noncomputable section
namespace GB33.Quintic
open Sieve335 QuinticScan
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
variable {w : Coef} {m p : ℕ} [Fact p.Prime]

theorem move_cast (q x : ℤ) :
    moveN p q x=((q:ZMod p)*(x:ZMod p)).val := by
  rw [←Int.cast_mul,moveN,←Int.ofNat_inj,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)),ZMod.val_intCast]

theorem hit_shadow {q : ℤ} (p5 : p≠5) (lp : p≤13) (hq : (q:ZMod p)*180=1)
    (ok : projective m p=true) (al : aligned m p)
    (h : Necessary (output w)) {a b c d e : ℕ} {x y z t u : ℤ}
    (ha : a<7) (hb : b<8) (hc : c<6) (hd : d<9) (he : e<7)
    (hw : pack w=(x+180*a,y+180*b,z+180*c,t+180*d,u+180*e)) :
    (m >>> offset p q (x,y,z,t,u)).testBit (pos a b c d e)=true := by
  have hp := (Fact.out : Nat.Prime p).pos
  have less (k : ℤ) : moveN p q k<p := by rw [move_cast];exact ZMod.val_lt _
  have hx := less x
  have hy := less y
  have hz := less z
  have ht := less t
  have hu := less u
  have step (i : Fin 5) (k : ℤ) (n : ℕ) (g : w i=k+180*n) :
      (moveN p q k+n)%p=((q:ZMod p)*(w i:ZMod p)).val := by
    rw [g,move_cast]
    push_cast
    rw [mul_add,←mul_assoc,hq,one_mul,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
  simp only [pack,Prod.mk.injEq] at hw
  obtain ⟨ha',hb',hc',hd',he'⟩ := hw
  rw [Nat.testBit_shiftRight]
  have s : offset p q (x,y,z,t,u)+pos a b c d e =
      pos (moveN p q x+a) (moveN p q y+b) (moveN p q z+c) (moveN p q t+d) (moveN p q u+e) := by
    simp only [offset,pos]
    omega
  rw [s,spread hp lp al (by omega) (by omega) (by omega) (by omega) (by omega),
    step 0 x a ha',step 1 y b hb',step 2 z c hc',step 3 t d hd',step 4 u e he']
  exact located p5 ok h (q:ZMod p)

def bot (z b : ℤ) := (combine (z%4) (z%9) (z%5)+b)%180-b
def lev (z b : ℤ) := ((z+b)/180).toNat

theorem decomposition {z b : ℤ} (h : |z|≤b) : z=bot z b+180*(lev z b:ℤ) := by
  have e : combine (z%4) (z%9) (z%5)+b=z+b+180*(z-z/4-5*(z/9)-z/5) := by
    unfold combine
    rw [Int.emod_def,Int.emod_def,Int.emod_def]
    ring
  rw [abs_le] at h
  unfold bot lev
  rw [e,Int.add_mul_emod_self_left]
  omega

theorem find_cell (b : InBox w) :
    ∃ a b c d e : ℕ, a<7 ∧ b<8 ∧ c<6 ∧ d<9 ∧ e<7 ∧
      ∃ x y z t u : ℤ, origin (start (pack (residues w 4)) (pack (residues w 9)) (pack (residues w 5)))=(x,y,z,t,u) ∧
        pack w=(x+180*a,y+180*b,z+180*c,t+180*d,u+180*e) := by
  have b0 : |w 0|≤562 := b 0
  have b1 : |w 1|≤683 := b 1
  have b2 : |w 2|≤475 := b 2
  have b3 : |w 3|≤763 := b 3
  have b4 : |w 4|≤589 := b 4
  refine ⟨lev (w 0) 562,lev (w 1) 683,lev (w 2) 475,lev (w 3) 763,lev (w 4) 589,
    ?_,?_,?_,?_,?_,bot (w 0) 562,bot (w 1) 683,bot (w 2) 475,bot (w 3) 763,bot (w 4) 589,rfl,?_⟩
  all_goals rw [abs_le] at b0 b1 b2 b3 b4
  all_goals try (unfold lev;omega)
  simp only [pack, Prod.mk.injEq]
  exact ⟨decomposition (abs_le.mpr b0),decomposition (abs_le.mpr b1),decomposition (abs_le.mpr b2),decomposition (abs_le.mpr b3),decomposition (abs_le.mpr b4)⟩

end GB33.Quintic
