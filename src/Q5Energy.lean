import Q5Quarter

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000
variable {j m : ℕ} {u : G} {v z : R}

theorem emul (x y : R) : energy (x*y)=energy x*energy y+3*det x*det y := by
  simp [energy,form,det]
  ring

theorem dmul (x y : R) : det (x*y)=det x*energy y+energy x*det y := by
  simp [energy,form,det]
  ring

theorem height_key (z : R) :
    (2*energy z-(N (z.im-2*z.re):ℤ))^2 ≤ 4*(size z:ℤ) := by
  let r := (z.im.re-2*z.re.re)*z.im.re+(z.im.im-2*z.re.im)*z.im.im
  rw [←pell,N_cast]
  have e : 4*(energy z^2-3*det z^2)-
      (2*energy z-((z.im-2*z.re).re^2+(z.im-2*z.re).im^2))^2=3*r^2 := by
    simp [energy,form,det,r]
    ring
  linarith only [e,sq_nonneg r]

theorem ebound (x y : R) : energy (x*y) ≤ 2*energy x*energy y := by
  rw [emul]
  have dx : 3*det x^2≤energy x^2 := by linarith only [pell x, Int.natCast_nonneg (size x)]
  have dy : 3*det y^2≤energy y^2 := by linarith only [pell y, Int.natCast_nonneg (size y)]
  have a := mul_le_mul dx dy (by positivity) (sq_nonneg _)
  have b : (3*det x*det y)^2≤(energy x*energy y)^2 := by
    convert a using 1 <;> ring
  have h := mul_nonneg (energy_nonneg x) (energy_nonneg y)
  nlinarith


theorem energy5 (v : R) :
    energy (v^5)=energy v^5+30*energy v^3*(det v^2)+45*energy v*(det v^2)^2 := by
  rw [show v^5=v*(v*v)*(v*v) by ring]
  simp only [emul,dmul]
  ring

theorem normed (hj : j≤1) (h : Narrow j (rho^j*z)) : energy z ≤ 3*2^216 := by
  have v := height_key (rho^j*z)
  have g : (size (rho^j*z):ℤ)<9^j*2^433 := by exact_mod_cast h.first
  have t := h.second
  rw [coord_sum,size,QuadraticAlgebra.norm_algebraMap,N_pow,
    show 2*(rho^j*z).re-(rho^j*z).im= -((rho^j*z).im-2*(rho^j*z).re) by ring,N_neg] at t
  have l : (N ((rho^j*z).im-2*(rho^j*z).re):ℤ)<3^j*2^217 := by
    have a := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
      (t.trans_le (by interval_cases j <;> decide : 9^j*2^433 ≤ (3^j*2^217)^2))
    exact_mod_cast a
  have er : energy (rho^j*z)=3^j*energy z := by
    rw [emul,show energy (rho^j)=3^j by interval_cases j <;> decide,
      show det (rho^j)=0 by interval_cases j <;> decide]
    ring
  rw [er] at v
  by_contra! big
  have a : (3:ℤ)^j * 2^218 ≤ 2*(3^j*energy z)-N ((rho^j*z).im-2*(rho^j*z).re) := by
    interval_cases j <;> norm_num at * <;> omega
  have b := pow_le_pow_left₀ (by positivity) a 2
  have w := b.trans v
  interval_cases j <;> norm_num at w g <;> omega

def revEta : R := 2-ι gi*rho

theorem energy_cap (h : Diagonal v) : energy v≤17000000000000 := by
  have t := h.1.first
  rw [twist,pow_zero,one_mul,size_mul,show size eta=1 by decide,one_mul,size_pow,
    pow_zero,one_mul] at t
  have su : (size v:ℤ) ≤ 118000000000000000000000000 := by
    exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
      (t.le.trans (by decide : 2^433≤118000000000000000000000000^5))
  have co : Narrow 0 (rho^0*(eta*v^5)) := by simpa only [twist,mul_assoc] using h.1
  have ex := normed (by decide) co
  have ub := ebound revEta (eta*v^5)
  rw [←mul_assoc,show revEta*eta=1 by decide,one_mul,show energy revEta=7 by decide] at ub
  by_contra! high
  have ll : (17000000000000:ℤ)≤energy v := high.le
  have dd : (57000000000000000000000000:ℤ)≤det v^2 := by
    have f := pow_le_pow_left₀ (by norm_num) ll 2
    linarith only [f,pell v,su]
  rw [energy5] at ub
  have low : (17000000000000:ℤ)^5+30*17000000000000^3*57000000000000000000000000+
      45*17000000000000*57000000000000000000000000^2 ≤
      energy v^5+30*energy v^3*(det v^2)+45*energy v*(det v^2)^2 := by gcongr
  linarith only [low,ub,ex]

theorem area_bound (h : Diagonal v) :
    (zed v).re^2+(zed v).im^2+3*((kay v).re^2+(kay v).im^2)≤68000000000000 := by
  have e : (zed v).re^2+(zed v).im^2+3*((kay v).re^2+(kay v).im^2)=4*energy v := by
    simp [zed,kay,gi,Spectral.ii,energy,form,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  rw [e]
  linarith [energy_cap h]
#print axioms area_bound
end GB33.Quintic
