import G5Fifth
import G5Base
noncomputable section
namespace GB33.Golden
open Grid335 Sieve335
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
variable {r s : G}

theorem slot_ok {g : Grid335.Field} [NeZero g.p] (hp : 7≤g.p) (ok : audited g)
    (h : Targets r s) (f : G →+* ZMod g.p) {a k : Nat}
    (ha : a<g.p) (hk : k<g.p) (fa : (a:ZMod g.p)=f r) (fk : 5*(k:ZMod g.p)=f s) :
    (row g a).testBit k=true := by
  obtain ⟨y,hy⟩ := h.first
  obtain ⟨w,hw,_⟩ := h.second
  have u (z : ZMod g.p) := readSpan ok.1 (Nat.zero_le z.val) (by simpa using ZMod.val_lt z)
  have pr : (proj5 a (5*k) : ZMod g.p)=P (f r) (f s) := by
    rw [←fa,←fk,proj5,P];push_cast;rfl
  have sd : (side5 a (5*k) : ZMod g.p)=Q (f r) (f s) := by
    rw [←fa,←fk,side5,Q,R4];push_cast;rfl
  have pa : proj5 a (5*k)%g.p=((g.p-3)*(f y).val^2)%g.p := by
    rw [←ZMod.val_natCast,←ZMod.val_natCast]
    have e : f (P r s)=P (f r) (f s) := by simp [P,map_ofNat]
    rw [pr,←e,hy,map_mul,map_neg,map_ofNat,map_pow,Nat.cast_mul,
      Nat.cast_sub (by omega : 3≤g.p),ZMod.natCast_self]
    simp
  have pb : tenth g.p a (5*k)%g.p=(f w).val^10%g.p := by
    rw [←ZMod.val_natCast,←ZMod.val_natCast,tenth,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hp,ZMod.natCast_self,pr,sd,Nat.cast_ofNat,Nat.cast_ofNat]
    simp only [zero_sub,neg_mul,←sub_eq_add_neg,Nat.cast_pow,ZMod.natCast_zmod_val]
    change (H (f r) (f s)).val=(f w^10).val
    rw [←H_mod,hw,map_pow]
  have sq := (Bool.and_eq_true _ _ |>.mp (u (f y))).1
  have tn := (Bool.and_eq_true _ _ |>.mp (u (f w))).2
  have t := readSpan ok.2 (Nat.zero_le a) (by simpa using ha)
  have b := readSpan t (Nat.zero_le k) (by simpa using hk)
  simpa only [pa,pb,sq,tn,Bool.true_and,Bool.not_true,Bool.false_or] using b

theorem project (c : Table) (readyC : ready c) (h : Targets r s)
    {a b x y u v : ℕ} (hx : x<258) (hy : y<258)
    (ra : r.re=3*a) (rb : r.im=3*b) (su : s.re=5*x+u-645) (sv : s.im=5*y+v-645) :
    (clip c a b u v).testBit (x+1205*y)=true := by
  obtain ⟨hp,lp,ep,hk,he,hh,hg,ok⟩ := readyC
  have pn : 0<c.g.p := by omega
  letI : NeZero c.g.p := ⟨by omega⟩
  have hh' : (c.h:ZMod c.g.p)*5=1 := by
    have q := congrArg (fun n : Nat => (n:ZMod c.g.p)) hh
    simpa [ZMod.natCast_mod] using q
  have he' : ((c.e:ℤ):ZMod c.g.p)*((c.e:ℤ):ZMod c.g.p)= -1 := by
    have q := congrArg (fun n : Nat => (n:ZMod c.g.p)) he
    push_cast
    apply eq_neg_of_add_eq_zero_left
    simpa [ZMod.natCast_mod] using q
  let f := split c.g.p c.e he'
  have valf (z : G) : f z = (z.re:ZMod c.g.p)+c.e*z.im := by
    simp [f,split,Zsqrtd.lift_apply_apply,mul_comm]
  have st : shift c u v<c.g.p := Nat.mod_lt _ pn
  apply typed (row:=row c.g ((3*a+c.e*(3*b))%c.g.p)) ok pn lp hk (Nat.mod_lt _ (Nat.two_pow_pos _)) hx hy st
  apply slot_ok hp hg h f (Nat.mod_lt _ pn) (Nat.mod_lt _ pn)
  · rw [ZMod.natCast_mod,valf,ra,rb];push_cast;rfl
  have ht : landing c.g.p c.e y<c.g.p := Nat.mod_lt _ pn
  rw [valf,su,sv,ZMod.natCast_mod,Nat.cast_sub (by omega)]
  rw [landing,shift]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,
    Nat.cast_sub (Nat.mod_lt 129 pn).le,Nat.cast_sub ep.le,ZMod.natCast_self]
  push_cast
  linear_combination ((u:ZMod c.g.p)+c.e*v)*hh'
end GB33.Golden
