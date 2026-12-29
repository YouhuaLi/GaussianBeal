import GemTable
namespace Gem
open GaussianBealOdd
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
variable {a b c t : G} {k : ℕ}

theorem passed (s : Solution a b c 3 7 7) (r : Row) (dr : c-b=delta r)
    (hr : -106 ≤ b.re) (hi : -106 ≤ b.im) :
    Pass r (b.re+106).toNat (b.im+106).toNat := by
  intro g hp he
  have pos : 0 < g.p := by omega
  letI : NeZero g.p := ⟨by omega⟩
  have ub : uVal g (b.re+106).toNat (b.im+106).toNat = val g.p g.e b :=
    (val_shift_by (e:=g.e) (k:=106) pos hr hi).symm
  have vc : vVal g (val g.p g.e b) r = val g.p g.e c := by
    have hh : ((val g.p g.e b + val g.p g.e (delta r) : ℕ) : ZMod g.p) = (val g.p g.e c : ZMod g.p) := by
      rw [Nat.cast_add,cast_val pos he,cast_val pos he,cast_val pos he,← map_add,← dr,add_sub_cancel]
    have e := (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp hh
    rwa [Nat.mod_eq_of_lt (val_lt pos g.e c)] at e
  dsimp only
  rw [ub,vc]
  constructor
  · by_contra! h
    obtain ⟨u,v,eq⟩ := s.bc.map (evalHom he)
    rw [← cast_val pos he,← cast_val pos he,h.1,h.2,Nat.cast_zero,mul_zero,mul_zero,zero_add] at eq
    have h1 := (ZMod.natCast_eq_zero_iff 1 g.p).mp (by simpa using eq.symm)
    exact (by omega : g.p ≠ 1) (Nat.eq_one_of_dvd_one h1)
  · refine ⟨val g.p g.e a,val_lt pos _ _,?_⟩
    unfold score
    apply (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp
    rw [Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ pos).le,ZMod.natCast_self,
      ZMod.natCast_mod,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
      cast_val pos he,cast_val pos he,cast_val pos he]
    have eq := congrArg (evalHom he) s.eqn
    simp only [map_add,map_pow] at eq
    linear_combination -eq

theorem pick (s : Solution a b c 3 7 7)
    (hb : N b ^ 7 < 2^94) (hc : N c ^ 7 < 2^135)
    (hk : k=1 ∨ k=49) (hd : c-b=(k:G)*t^3) (ht : 0 ≤ t.im ∧ t.im ≤ t.re) :
    ∃ r ∈ rows, r.i < 60 ∧ c-b=delta r := by
  have h := size s hb hc
  have kn : N (k:G)=k^2 := by rcases hk with rfl|rfl <;> decide
  rw [hd,N_mul,N_pow,kn] at h
  have sm : N t ≤ 116 := by
    by_contra! bad
    have z := Nat.pow_le_pow_left bad 3
    rcases hk with rfl|rfl <;> norm_num at h z <;> omega
  have ⟨⟨_,xr⟩,_⟩ := coord_bound t 11 (by norm_num;omega) (by decide)
  have xr' : (t.re.toNat:ℤ) = t.re := Int.toNat_of_nonneg (ht.1.trans ht.2)
  have yi' : (t.im.toNat:ℤ) = t.im := Int.toNat_of_nonneg ht.1
  have nt : N t = t.re.toNat^2+t.im.toNat^2 := by
    apply Int.ofNat_inj.mp
    rw [N_cast,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,xr',yi']
  rw [nt] at h
  have cov : coverK k = true := by rcases hk with rfl|rfl; exact covered.1; exact covered.2
  unfold coverK at cov
  have line := readSpan cov (Nat.zero_le t.re.toNat) (by omega)
  have hit := readSpan line (Nat.zero_le t.im.toNat) (by omega)
  simp only [checkRow,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true,Bool.and_eq_true] at hit
  rcases hit with (e|e)|⟨r,hr,⟨⟨hx,hy⟩,he⟩,hi⟩
  · omega
  · omega
  · refine ⟨r,hr,hi,?_⟩
    have tr : (⟨(r.x:ℤ),(r.y:ℤ)⟩:G) = t := by rw [hx,hy,xr',yi']
    rw [delta,tr,he,hd]

theorem finite {gs : List Gate} (vg : gs.all valid = true)
    (all : spanB (fun x => spanB (examine gs x) 0 213) 0 213 = true)
    (s : Solution a b c 3 7 7) (hb : N b ^ 7 < 2^94) (hc : N c ^ 7 < 2^135)
    (hk : k=1 ∨ k=49) (hd : c-b=(k:G)*t^3) (ht : 0 ≤ t.im ∧ t.im ≤ t.re) : False := by
  obtain ⟨r,hr,idx,dr⟩ := pick s hb hc hk hd ht
  have nb : N b < 11236 := by
    by_contra! h
    exact (Nat.not_le_of_lt hb) ((by decide : 2^94 ≤ (11236:Nat)^7).trans (Nat.pow_le_pow_left h 7))
  obtain ⟨⟨xr,xu⟩,⟨yr,yu⟩⟩ := coord_bound b 106 (by norm_num;omega) (by decide)
  have row := readSpan all (Nat.zero_le (b.re+106).toNat) (by omega)
  have p := readSpan row (Nat.zero_le (b.im+106).toNat) (by omega)
  have dx : dist (b.re+106).toNat = b.re.natAbs := by unfold dist;omega
  have dy : dist (b.im+106).toNat = b.im.natAbs := by unfold dist;omega
  have lo := s.hb
  unfold N at hb lo
  rw [GaussianInt.natAbs_norm_eq] at hb lo
  simp only [examine,dx,dy,sq,decide_eq_false (Nat.not_lt.mpr lo),
    decide_eq_false (Nat.not_le.mpr hb),Bool.false_or] at p
  have hit : Nat.testBit (2^60-1) r.i = true := by rw [Nat.testBit_two_pow_sub_one];simp [idx]
  have h := readScan hr (passed s r dr xr yr) hit vg p
  have ee : reprB (b.re+106).toNat (b.im+106).toNat = b := by
    ext <;> simp only [reprB] <;> omega
  rw [ee,← dr,add_sub_cancel] at h
  exact ((nontrivial_iff c).mp s.hc).1 h
#print axioms finite
end Gem
