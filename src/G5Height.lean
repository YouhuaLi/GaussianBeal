import Q5Energy
import G5Deep
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

theorem energy_cap (g : j≤1) (h : Quintic.Narrow j (rho^j*v^5)) :
    Cubic.energy v≤13200000000000 := by
  have a := Quintic.normed g h
  rw [Quintic.energy5] at a
  have e := Cubic.energy_nonneg v
  have le : Cubic.energy v ^ 5 ≤ 3*2^216 := by
    exact le_trans (le_add_of_nonneg_right (by positivity) |>.trans
      (le_add_of_nonneg_right (by positivity))) a
  by_contra! big
  have k := pow_le_pow_left₀ (by norm_num) big.le 5
  linarith only [k,le]

theorem size_input (g : j≤1) (h : Quintic.Narrow j (rho^j*v^5)) :
    (N (Quintic.zed v):ℤ)+3*N v.im≤52800000000000 := by
  have e : (N (Quintic.zed v):ℤ)+3*N v.im=4*Cubic.energy v := by
    rw [N_cast,N_cast]
    simp [Quintic.zed,Cubic.energy,Cubic.form,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
    ring
  linarith [energy_cap g h]

theorem relative_bound (d : S) :
    4*energy d ≤ (N (proj d):ℤ)+35*N d.im := by
  rw [energy,form,form,N_cast,N_cast]
  simp [proj,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
  nlinarith only [sq_nonneg (2*d.re.re-4*d.im.re),sq_nonneg (2*d.re.im-4*d.im.im)]

theorem d_bound (g : j≤1) (h : Quintic.Narrow j (rho^j*v^5)) :
    4*energy (D j v) ≤ 35*52800000000000^2 := by
  apply (relative_bound _).trans
  have a := pow_le_pow_left₀ (by positivity) (size_input g h) 2
  rw [first_coeff,other_coeff,N_mul,N_mul,N_pow,N_pow]
  have b := mul_nonneg (Int.natCast_nonneg (N v.im)) (Int.natCast_nonneg (N (Quintic.zed v)))
  interval_cases j <;>
    simp [X,Y,coef,side,show N 3=9 by decide,show N 1=1 by decide] <;>
    nlinarith only [a,b,sq_nonneg (N v.im:ℤ),sq_nonneg (N (Quintic.zed v):ℤ)]

end GB33.Golden
