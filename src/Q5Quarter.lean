import Q5Second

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

def area (v : R) := v.re.im*v.im.re-v.re.re*v.im.im
def lengthQ (v : R) := dot v.re v.re-dot v.re v.im+dot v.im v.im
def lengthB (v : R) := dot v.im v.im
def param (e d l : ℤ) : Coef := ![4*d-3*l,-3*d,e-2*d,d,0]
def quarter (m : Model K) (v : R) :=
  value m.t (param (lengthQ v) (area v) (lengthB v))

theorem quarter_eq (m : Model K) (v : R) :
    m.yval (zed v) (kay v)=4*quarter m v := by
  rw [m.yval_eq,show kay v=(⟨0,1⟩:G)*v.im by rfl]
  simp [zed,quarter,value,gramCoeff,param,area,lengthQ,lengthB,dot,
    Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
  ring

theorem zed_three (h : Good j (twist j v)) : ¬(3:G)∣zed v := by
  rintro ⟨r,g⟩
  have a : v.im=2*v.re-3*r := by rw [←g,zed];ring
  let y : R := ⟨-v.re^2+4*v.re*r-3*r^2,r*v.im⟩
  have b : v^2=ι 3*y := by
    ext1 <;> simp [sq,y,ι,a] <;> ring
  let d := rho^j*eta*y*v^3
  have e : twist j v=ι 3*d := by
    rw [twist,show v^5=v^2*v^3 by ring,b]
    unfold d
    ring
  have c := h.cp
  rw [e] at c
  apply prime3.not_isUnit
  exact c.isUnit_of_dvd' (show (3:G)∣lhs (ι 3*d) from
    ⟨lhs d,by simp [lhs,ι];ring⟩) (show (3:G)∣rhs (ι 3*d) from ⟨rhs d,by simp [rhs,ι]⟩)

theorem dvd_three_norm {x : G} (d : 3 ∣ N x) : (3:G)∣x := by
  have e : (N x:G)=x*star x := by
    rw [←Zsqrtd.norm_eq_mul_conj]
    unfold N
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (GaussianInt.norm_nonneg _)]
  obtain ⟨a,ha⟩ := d
  rw [ha,Nat.cast_mul,Nat.cast_ofNat] at e
  rcases prime3.dvd_or_dvd (show (3:G)∣x*star x from ⟨a,e.symm⟩) with h|h
  · exact h
  simpa [map_ofNat,starRingEnd_apply] using map_dvd (starRingEnd G) h

theorem binary_three (h : Good j (twist j v)) : ¬3∣N (binary (zed v) (kay v)) := by
  intro h3
  apply zed_three h
  apply prime3.dvd_of_dvd_pow (n:=5)
  have t (x y : G) : (3:G)∣binary x y-x^5 :=
    ⟨x^5-10*x^4*y+40*x^3*y^2-60*x^2*y^3+60*x*y^4-18*y^5,by unfold binary;ring⟩
  simpa using dvd_sub (dvd_three_norm h3) (t (zed v) (kay v))

theorem binary_five (h : Diagonal v) :
    (∀ b, view b (zed v)+view b (kay v)=0) ∧ ¬5∣N (binary (zed v) (kay v)) := by
  obtain ⟨_,cp,u,hu⟩ := h
  have z (b : Bool) : view b (zed v)+view b (kay v)=0 ∧
      view b (binary (zed v) (kay v))≠0 := by
    have e : hit (binary (proj b (zed v)) (proj b (kay v))) := by
      rw [←map_binary,hu,map_pow];exact hits _
    have k := diagonal _ _ e (viewed cp b)
    rw [←map_binary] at k
    exact k
  exact ⟨fun b => (z b).1,regular fun b => (z b).2⟩

theorem quarter_support (m : Model K) (h : Diagonal v) :
    Away 30 (quarter m v) ∧ ¬3∣mag (quarter m v) ∧ ¬5∣mag (quarter m v) ∧
    ∃ d : ℕ, mag (quarter m v)=d^5 := by
  have three := binary_three h.1.toGood
  have five := (binary_five h).2
  obtain ⟨_,cp,u,hu⟩ := h
  have f : N (binary (zed v) (kay v))=4^5*mag (quarter m v) := by
    have four : mag (4:𝓞 K)=4^5 := by
      rw [mag]
      have a : Algebra.norm ℤ (4:𝓞 K)=(4:ℤ)^5 := by
        simpa only [RingOfIntegers.rank,m.dim,Nat.cast_ofNat] using
          (Algebra.norm_natCast (R:=ℤ) (S:=𝓞 K) 4)
      rw [a];decide
    rw [←m.yval_mag,quarter_eq,mag_mul,four]
  rw [f] at three five
  refine ⟨?_,fun e => three (dvd_mul_of_dvd_right e _),fun e => five (dvd_mul_of_dvd_right e _),?_⟩
  · have a := m.yval_away (c:=1) (u:=u) cp (one_dvd _) (by rw [one_mul,hu])
    rw [quarter_eq] at a
    obtain ⟨d,n,l,r⟩ := a
    refine ⟨d,n+2,?_,?_⟩
    · rw [pow_add,mul_comm ((30:𝓞 K)^n),mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left ..) l) _
    rw [pow_add,mul_assoc]
    exact r.trans ⟨225,by ring⟩
  rw [hu,N_pow] at f
  have d : 4∣N u := (Nat.pow_dvd_pow_iff (by decide : 5≠0)).mp ⟨_,f⟩
  obtain ⟨e,r⟩ := d
  rw [r,mul_pow] at f
  exact ⟨e,(Nat.mul_left_cancel (by decide : 0<4^5) f).symm⟩

end GB33.Quintic
