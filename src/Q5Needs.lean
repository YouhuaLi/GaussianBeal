import Q5Box

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic NumberField
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {m j : ℕ} {v z : R}
variable {K : Type} [Field K] [NumberField K]

theorem three_length (h : Diagonal v) : ¬(3:ℤ)∣lengthQ v := by
  intro a
  have e : (N (zed v):ℤ)=4*lengthQ v-3*lengthB v := by
    rw [N_cast]
    simp [zed,lengthQ,lengthB,dot,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  have d : (3:ℤ)∣(N (zed v):ℤ) := by omega
  exact zed_three h.1.toGood (dvd_three_norm (by exact_mod_cast d))

theorem five_add (h : Diagonal v) :
    (5:G)∣zed v+kay v ∧ ¬(5:ℤ)∣lengthB v := by
  have s (b : Bool) : view b (zed v+kay v)=0 := by rw [map_add,(binary_five h).1 b]
  have a := s true
  have b := s false
  rw [vplus] at a
  rw [vminus] at b
  have k := (by decide +kernel : ∀ u w : F, u+2*w=0 → u-2*w=0 → u=0 ∧ w=0) _ _ a b
  have l : (N (kay v):ℤ)=lengthB v := by
    rw [kay,N_mul,show N gi=1 by decide,one_mul,N_cast]
    simp [lengthB,dot,sq]
  have t (b : Bool) : view b (kay v)≠0 := by
    intro e
    have m := (binary_five h).1 b
    rw [e,add_zero] at m
    exact viewed h.2.1 b ⟨m,e⟩
  refine ⟨?_,?_⟩
  · rw [←show ((5:ℤ):G)=5 by norm_num,Zsqrtd.intCast_dvd]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp k.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp k.2⟩
  rw [←l]
  exact_mod_cast regular t

theorem area_conditions (h : Diagonal v) :
    ¬(5:ℤ)∣area v ∧ 25∣(2*lengthQ v-lengthB v+2*area v) := by
  obtain ⟨⟨x,hx⟩,a⟩ := five_add h
  have d : (N (zed v+kay v):ℤ)=4*lengthQ v-2*lengthB v+4*area v := by
    rw [N_cast]
    simp [zed,kay,gi,Spectral.ii,lengthQ,lengthB,area,dot,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  have r : dot (zed v+kay v) (kay v)=2*area v+lengthB v := by
    simp [zed,kay,gi,Spectral.ii,lengthB,area,dot,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  rw [hx,N_mul,show N 5=25 by decide,Nat.cast_mul,Nat.cast_ofNat] at d
  have g : 5*dot x (kay v)=2*area v+lengthB v := by
    rw [←r,hx]
    simp [dot,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  constructor <;> omega

def Necessary (s : Coef) :=
  s 4=0 ∧ s 1+3*s 3=0 ∧ ¬2∣s 2+s 3 ∧ 3∣s 0-s 3 ∧ ¬3∣s 2+2*s 3 ∧
  ¬5∣s 3 ∧ 25∣s 0+6*s 2+14*s 3

theorem needs (h : Diagonal v) : ∃ w, InBox w ∧ Necessary (output w) := by
  obtain ⟨w,g,e⟩ := in_box h
  obtain ⟨k,hk⟩ := parity h.1.toGood
  have t := three_length h
  have a := area_conditions h
  refine ⟨w,g,?_⟩
  rw [e]
  simp [Necessary,param]
  omega

end GB33.Quintic
