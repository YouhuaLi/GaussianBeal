import I27Basics

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2400

namespace SmallBox
open Twin (Gate spanB readSpan val val_lt val_shift_by periodic cast_val)
variable {a b v : G} {j : Case} {r m i l t : ℕ} {f : Gate}

def w (r : ℕ) := 2*r+1
def point (r i l : ℕ) : G := ⟨(i:ℤ)-r,(l:ℤ)-r⟩
def shift (r : ℕ) (f : Gate) (l : ℕ) :=
  (f.e*l+(f.p - ((1+f.e)*r)%f.p))%f.p

def ok (r : ℕ) (c : G) (f : Gate) : Bool :=
  decide (0<f.p) && (f.e*f.e+1)%f.p == 0 &&
  spanB (fun t => f.source.testBit (t^2%f.p)) 0 f.p &&
  spanB (fun u => !(f.source.testBit ((u^3 + val f.p f.e c)%f.p)) || f.bits.testBit u) 0 f.p &&
  ((f.bits >>> f.p) % 2^(w r) == f.bits % 2^(w r))

theorem allowed {c : G} (p : v^2=a^3+c) (hi : i<w r) (ha : a=point r i l)
    (h : ok r c f = true) : (f.bits >>> shift r f l).testBit i = true := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,he⟩,hs⟩,hv⟩,hr⟩ := h
  have e : (val f.p f.e v)^2%f.p=((val f.p f.e a)^3 + val f.p f.e c)%f.p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ f.p).mp
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_pow,cast_val hp he,cast_val hp he,cast_val hp he,
      ←map_pow,p,map_add,map_pow]
  have u := readSpan hs (Nat.zero_le _) (by simpa using val_lt hp f.e v)
  have z := readSpan hv (Nat.zero_le _) (by simpa using val_lt hp f.e a)
  rw [e] at u
  simp only [u,Bool.not_true,Bool.false_or] at z
  have sh : shift r f l < f.p := Nat.mod_lt _ hp
  have eq : (shift r f l+i)%f.p=val f.p f.e a := by
    rw [ha,val_shift_by (k:=r) hp (by simp [point]) (by simp [point])]
    simp only [point,sub_add_cancel,Int.toNat_natCast,shift,Nat.mod_add_mod]
    rw [Nat.add_comm _ i,Nat.add_assoc]
  rwa [Nat.testBit_shiftRight,periodic hp hr (by omega : shift r f l+i<w r+f.p),eq]

def found (j : Case) (a b : G) : Bool :=
  decide (2^j.last<N a) || (start j).any fun q => decide (q.b≠0 ∧ a*q.b=q.a*b^2)

def scan (j : Case) (b : G) (r l acc : ℕ) : List Gate → Bool
  | [] => spanB (fun i => !(acc.testBit i) || found j (point r i l) b) 0 (w r)
  | f::fs => let n := acc &&& (f.bits >>> shift r f l)
             n == 0 || scan j b r l n fs

theorem readScan {fs : List Gate} (p : v^2=a^3+j.k*b^6) (hi : i<w r) (ha : a=point r i l)
    (hit : m.testBit i = true) (valid : fs.all (ok r (j.k*b^6)) = true)
    (h : scan j b r l m fs = true) : found j a b = true := by
  induction fs generalizing m with
  | nil =>
    rw [scan] at h
    have u := readSpan h (i:=i) (by omega) (by omega)
    simpa only [hit,Bool.not_true,Bool.false_or,←ha] using u
  | cons f fs ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    have z : (m &&& (f.bits >>> shift r f l)).testBit i = true := by
      rw [Nat.testBit_and,hit,allowed p hi ha valid.1];rfl
    simp only [scan,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · simp [h] at z
    exact ih z valid.2 h

abbrev Data := G × List Gate
def verify (j : Case) (r : ℕ) (d : Data) :=
  d.2.all (ok r (j.k*d.1^6)) &&
    spanB (fun l => scan j d.1 r l (2^w r-1) d.2) 0 (w r)

def contains (j : Case) (ds : List Data) (x y : ℕ) :=
  let b : G := ⟨x,y⟩
  decide (b=0 ∨ 2^j.last < j.c*N b^2) || ds.any (fun d => decide (d.1=b))

def covers (j : Case) (ds : List Data) (s : ℕ) :=
  spanB (fun x => spanB (contains j ds x) 0 (s+1)) 0 (s+1)

theorem coord_sq (a : G) {r : ℕ} (n : N a < (r+1)^2) :
    -(r:ℤ) ≤ a.re ∧ a.re≤r ∧ -(r:ℤ) ≤ a.im ∧ a.im≤r := by
  have en : a.re^2+a.im^2<((r:ℤ)+1)^2 := by rw [←N_cast];exact_mod_cast n
  have h (x : ℤ) (k : x^2<((r:ℤ)+1)^2) : -(r:ℤ)≤x ∧ x≤r := by
    constructor
    · by_contra! t
      have m : (r:ℤ)+1≤ -x := by omega
      nlinarith
    by_contra! t
    have m : (r:ℤ)+1≤x := by omega
    nlinarith
  exact ⟨(h a.re (by nlinarith [sq_nonneg a.im])).1,(h a.re (by nlinarith [sq_nonneg a.im])).2,
    h a.im (by nlinarith [sq_nonneg a.re])⟩

theorem readAll {ds : List Data} {s : ℕ} (hs : 2^j.last<j.c*((s+1)^2)^2)
    (hr : 2^j.last<(r+1)^2) (cv : covers j ds s = true) (cert : ds.all (verify j r) = true)
    (nb : b≠0) (p : v^2=a^3+j.k*b^6) (h : ht j.c a (b^2)≤2^j.last)
    (br : 0≤b.re) (bi : 0≤b.im) : listed (start j) (g a/g b^2) := by
  have ⟨ha,hb⟩ := max_le_iff.mp h
  rw [N_pow] at hb
  have hnb : N b < (s+1)^2 := by
    by_contra! hn
    exact hs.not_ge ((Nat.mul_le_mul_left j.c (Nat.pow_le_pow_left hn 2)).trans hb)
  obtain ⟨_,hx,_,hy⟩ := coord_sq b hnb
  have it := readSpan (i:=b.re.toNat) cv (by omega) (by omega)
  have jt := readSpan (i:=b.im.toNat) it (by omega) (by omega)
  have bp : (⟨b.re.toNat,b.im.toNat⟩:G)=b := by ext <;> simp <;>omega
  simp only [contains,bp,nb,false_or,decide_eq_false (not_lt.mpr hb),Bool.false_or,
    List.any_eq_true,decide_eq_true_eq] at jt
  obtain ⟨d,hd,eq⟩ := jt
  have q := List.all_eq_true.mp cert d hd
  simp only [verify,eq,Bool.and_eq_true] at q
  obtain ⟨a1,a2,a3,a4⟩ := coord_sq a (ha.trans_lt hr)
  let i := (a.re+r).toNat
  let l := (a.im+r).toNat
  have hi : i<w r := by unfold i w;omega
  have hl : l<w r := by unfold l w;omega
  have ap : a = point r i l := by apply Zsqrtd.ext <;> simp only [point,i,l] <;> omega
  have z := readScan p hi ap (m:=2^w r-1)
    (by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true hi)
    q.1 (readSpan q.2 (by omega) (by omega))
  simp only [found,decide_eq_false (not_lt.mpr ha),Bool.false_or,
    List.any_eq_true,decide_eq_true_eq] at z
  obtain ⟨q,hq,nq,eq⟩ := z
  refine ⟨q,hq,nq,?_⟩
  change g a/g b^2=g q.a/g q.b
  apply (div_eq_div_iff (pow_ne_zero _ (gn nb)) (gn nq)).mpr
  rw [←map_pow,←map_mul,←map_mul,eq]

theorem final_box {ds : List Data} {s : ℕ} (hs : 2^j.last<j.c*((s+1)^2)^2)
    (hr : 2^j.last<(r+1)^2) (cv : covers j ds s = true) (cert : ds.all (verify j r) = true) :
    Covered j j.last (start j) := by
  intro x y p bound
  obtain ⟨a,b,e,q,h,_⟩ := normalize_point p (first_ne p)
  have z := bound.raw q h
  obtain ⟨u,hu,ur,ui⟩ := Twin.rotate b q.nb
  have nu : N u=1 := (Twin.rotation_four u hu).2
  have nz : u≠0 := fun hz => by rw [hz] at nu;exact (by decide : N 0 ≠ 1) nu
  have n : u*b≠0 := mul_ne_zero nz q.nb
  have eq : (u^3*e)^2=(u^2*a)^3+j.k*(u*b)^6 := by rw [mul_pow,q.eq];ring
  have l : ht j.c (u^2*a) ((u*b)^2)≤2^j.last := by
    rw [mul_pow u,ht_mul,N_pow,nu,one_pow,one_mul];exact z
  have hv : x=g (u^2*a)/g (u*b)^2 := by
    rw [h,map_mul,map_mul,map_pow,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 (gn nz))]
  rw [hv]
  exact readAll hs hr cv cert n eq l ur.le ui

#print axioms final_box
end SmallBox
end GB355.Isogeny
