import IsoField
import I27Height

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

def ht (c : ℕ) (a b : G) := max (N a) (c*N b)
def Bound (c : ℕ) (x : K) (H : ℕ) : Prop :=
  ∃ a b : G, b≠0 ∧ x=g a/g b ∧ ht c a b≤H

def Case.c : Case → ℕ
  | .plain => 160
  | .both => 20
  | .split => 55

variable {a b u v k m : G} {c d H T : ℕ} {x : K}

theorem posN (n : a≠0) : 0<N a := Nat.pos_of_ne_zero (by simpa [N,GaussianInt.norm_eq_zero] using n)

theorem leN (n : b≠0) (p : a∣b) : N a≤N b := by
  obtain ⟨w,rfl⟩ := p
  rw [N_mul]
  exact Nat.le_mul_of_pos_right _ (posN (mul_ne_zero_iff.mp n).2)

theorem ht_mul (c : ℕ) (s a b : G) : ht c (s*a) (s*b)=N s*ht c a b := by
  rw [ht,ht,N_mul,N_mul,mul_left_comm c]
  rcases le_total (N a) (c*N b) with h|h
  · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left _ h)]
  rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left _ h)]

theorem Bound.mono (h : Bound c x H) (p : H≤T) : Bound c x T := by
  obtain ⟨a,b,n,f,l⟩ := h
  exact ⟨a,b,n,f,l.trans p⟩

theorem Bound.min (h : Bound c x H) (n : b≠0) (p : IsCoprime a b) (e : x=g a/g b) :
    ht c a b≤H := by
  obtain ⟨u,v,nv,f,l⟩ := h
  have q := (div_eq_div_iff (gn n) (gn nv)).mp (e.symm.trans f)
  rw [←map_mul,←map_mul] at q
  have y := inj q
  obtain ⟨s,hs⟩ := p.symm.dvd_of_dvd_mul_left
    (show b∣a*v by rw [y];exact dvd_mul_left ..)
  have z : u=s*a := mul_right_cancel₀ n (by rw [←y,hs];ring)
  subst u
  rw [mul_comm] at hs
  rw [hs,ht_mul] at l
  have ns : s≠0 := fun t => nv (by rw [hs,t,zero_mul])
  exact (Nat.le_mul_of_pos_left _ (posN ns)).trans l

theorem Bound.raw (h : Bound c x H) {e : G} (r : Raw k a b e) (q : x=g a/g b^2) :
    ht c a (b^2)≤H := h.min (pow_ne_zero _ r.nb) r.cp.pow_right (by rw [q,map_pow])

theorem sharp_sum (a b : G) : 2*N (a+b)≤3*N a+6*N b := by
  have h : 2*(N (a+b):ℤ)+N (a-2*b)=3*N a+6*N b := by
    simp [N_cast,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  omega

theorem ht_map (a b : G) (ck : c^3 ≤ 2*N k) (kc : N k≤c^3)
    (dm : d*N m=9*c) :
    ht c a b ^ 3 ≤ 2*ht d (a^3+4*k*b^3) (m*a^2*b) := by
  let z := a^3+4*k*b^3
  have hv : d*N (m*a^2*b)=9*c*N a^2*N b := by
    rw [N_mul,N_mul,N_pow,←mul_assoc,←mul_assoc,dm]
  rw [ht,ht,hv]
  change (max (N a) (c*N b)) ^ 3 ≤ 2*max (N z) (9*c*N a^2*N b)
  rcases le_total (N a) (c*N b) with h|h
  · rw [max_eq_right h]
    have l := estimate_sum z (-(a^3))
    rw [show z+ -(a^3)=4*k*b^3 by unfold z;ring,N_neg,N_pow,N_mul,N_mul,N_pow,
      show N 4=16 by decide] at l
    have f := Nat.pow_le_pow_left h 3
    have v := Nat.mul_le_mul_right (N b^3) ck
    rw [mul_pow] at f ⊢
    exact le_trans (by nlinarith only [l,f,v] : c^3*N b^3≤2*N z)
      (Nat.mul_le_mul_left _ (le_max_left ..))
  rw [max_eq_left h]
  rcases le_total (N a) (18*(c*N b)) with l|l
  · apply le_trans _ (Nat.mul_le_mul_left 2 (le_max_right ..))
    calc
      _ = N a*N a^2 := by ring
      _ ≤ 18*(c*N b)*N a^2 := Nat.mul_le_mul_right _ l
      _ = _ := by ring
  have s := sharp_sum z (-(4*k*b^3))
  rw [show z+ -(4*k*b^3)=a^3 by unfold z;ring,N_pow,N_neg,N_mul,N_mul,N_pow,
    show N 4=16 by decide] at s
  have f := Nat.pow_le_pow_left l 3
  rw [mul_pow,mul_pow] at f
  have v := Nat.mul_le_mul_right (N b^3) kc
  exact le_trans (by nlinarith only [s,f,v,Nat.zero_le (c^3*N b^3)] : N a^3≤2*N z)
    (Nat.mul_le_mul_left _ (le_max_left ..))

end GB355.Isogeny
