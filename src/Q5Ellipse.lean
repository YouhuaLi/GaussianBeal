import Q5Energy
import Mathlib.Analysis.InnerProductSpace.Basic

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

lemma pair_ceil {z w : ℂ} (p : z*w=1) (s : z^5+w^5=4) : ‖z‖^2≤2 := by
  have nep : ‖z‖*‖w‖=1 := by rw [←norm_mul,p,norm_one]
  by_contra! h
  have nz := norm_nonneg z
  have nw := norm_nonneg w
  have gz : 1≤‖z‖ := by nlinarith
  have lw : ‖w‖≤1 := by nlinarith [mul_le_mul_of_nonneg_right gz nw]
  have hw := pow_le_pow_left₀ nw lw 5
  have f : ‖z‖^5 ≤ 5 := by
    calc
      _ = ‖(4:ℂ)-w^5‖ := by rw [←norm_pow,←s,add_sub_cancel_right]
      _ ≤ ‖(4:ℂ)‖+‖w^5‖ := norm_sub_le _ _
      _ ≤ 5 := by rw [norm_pow];norm_num at hw ⊢;linarith
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h.le 5
  have b := pow_le_pow_left₀ (by positivity : 0≤‖z‖^5) f 2
  linarith only [a,b]

theorem ellipse (t : ℂ) (ht : t^5-5*t^3+5*t-4=0) :
    3*‖t‖^2+‖bet t‖^2 ≤ 15 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0<2)
  let z := (t+r)/2
  let w := (t-r)/2
  have p : z*w=1 := by unfold z w;linear_combination -hr/4
  have a : z+w=t := by unfold z w;ring
  have b : z-w=r := by unfold z w;ring
  have s : z^5+w^5=4 := by
    calc
      _ = (z+w)^5-5*(z*w)*(z+w)^3+5*(z*w)^2*(z+w) := by ring
      _ = 4 := by rw [p,a];linear_combination ht
  have i := pair_ceil p s
  have k := pair_ceil ((mul_comm ..).trans p) ((add_comm ..).trans s)
  have m : ‖z‖^2*‖w‖^2=1 := by rw [←mul_pow,←norm_mul,p,norm_one,one_pow]
  have l := parallelogram_law_with_norm ℂ z w
  rw [a,b] at l
  have v : ‖bet t‖^2=3*‖r‖^2 := by
    have f : bet t^2=3*r^2 := by rw [bet_sq ht,hr];ring
    rw [←norm_pow,f,norm_mul,norm_pow]
    norm_num
  nlinarith only [l,v,m,mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr k)]

lemma linear_bound (a b : ℂ) (x y : ℤ) (h : 3*‖a‖^2+‖b‖^2≤15) :
    ‖a*x+b*y‖^2≤5*((x:ℝ)^2+3*(y:ℝ)^2) := by
  have d := norm_add_le (a*x) (b*y)
  rw [norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_intCast] at d
  apply (pow_le_pow_left₀ (norm_nonneg _) d 2).trans
  have r := mul_le_mul_of_nonneg_right h
    (show (0:ℝ)≤ |(x:ℝ)|^2+3* |(y:ℝ)|^2 by positivity)
  have e := sq_nonneg (3*‖a‖* |(y:ℝ)| - ‖b‖* |(x:ℝ)|)
  rw [←sq_abs (x:ℝ),←sq_abs (y:ℝ)]
  nlinarith only [r,e]

theorem quarter_bound (m : Model K) (f : (𝓞 K) →+* ℂ) (h : Diagonal v) :
    ‖f (quarter m v)‖≤90000000000000 := by
  have g : 3*‖f m.t‖^2+‖f (bet m.t)‖^2≤15 := by
    have t := congrArg f m.equation
    rw [show f (bet m.t)=bet (f m.t) by simp [bet,map_ofNat]]
    apply ellipse
    simpa [map_ofNat] using t
  let x := zed v
  let y := kay v
  have d : (x.re:ℝ)^2+(x.im:ℝ)^2+3*((y.re:ℝ)^2+(y.im:ℝ)^2)≤68000000000000 := by
    exact_mod_cast area_bound h
  have q := congrArg f (quarter_eq m v)
  simp only [Model.yval,map_add,map_mul,map_pow,map_intCast,map_ofNat] at q
  have e := norm_add_le ((f m.t*(x.re:ℂ)+f (bet m.t)*(y.re:ℂ))^2)
    ((f m.t*(x.im:ℂ)+f (bet m.t)*(y.im:ℂ))^2)
  dsimp only [x,y] at e
  rw [q,norm_mul,norm_pow,norm_pow] at e
  norm_num only [Complex.norm_ofNat] at e
  linarith only [e,linear_bound _ _ x.re y.re g,linear_bound _ _ x.im y.im g,d]

end GB33.Quintic
