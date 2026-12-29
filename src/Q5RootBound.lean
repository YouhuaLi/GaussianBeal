import Q5Dual
import Q5Ellipse

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

lemma root_cap {z : ℂ} {h : Coef} {r : ℤ} (e : z^5+value z h=0)
    (pr : 0<r) (g : envelope h r < r^5) : ‖z‖≤r := by
  by_contra! bad
  let k := ‖z‖/r
  have rp : (0:ℝ)<r := by exact_mod_cast pr
  have kl : 1≤k := (one_le_div rp).mpr bad.le
  have kp : 0<k := by linarith
  have eq : ‖z‖=(r:ℝ)*k := (mul_div_cancel₀ _ rp.ne').symm
  have u (a : ℤ) (n : ℕ) (hn : n≤5) :
      ‖(a:ℂ)*z^n‖≤ (|(a:ℝ)| * r^n)*k^5 := by
    rw [norm_mul,norm_pow,Complex.norm_intCast,eq,mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ kl hn) (by positivity)
  have a0 := u (h 0) 0 (by decide)
  have a1 := u (h 1) 1 (by decide)
  simp only [pow_zero,pow_one,mul_one] at a0 a1
  have t : ‖value z h‖≤(envelope h r:ℝ)*k^5 := by
    unfold value envelope
    push_cast
    simp only [add_mul]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add a0 a1))
        (u _ _ (by decide)))) (u _ _ (by decide)))) (u _ _ (by decide)))
  rw [show value z h= -(z^5) by linear_combination e,norm_neg,norm_pow,eq,mul_pow] at t
  exact (not_lt.mpr t) (mul_lt_mul_of_pos_right (by exact_mod_cast g) (by positivity))

namespace Model
variable (m : Model K)

theorem weight_bound (f : (𝓞 K) →+* ℂ) (i : Fin 5) :
    ‖f (value m.t (weight i))‖≤radius i := by
  obtain ⟨_,h,u,v,_⟩ := certificate i
  have e := congrArg f (m.equation_eq h)
  rw [map_add,map_pow,value_map f (value m.t (weight i)),map_zero] at e
  exact root_cap e u v

theorem dual_bound (f : (𝓞 K) →+* ℂ) (i : Fin 5) {v : Cyclo.R} {ξ : 𝓞 K}
    (h : Diagonal v) (e : quarter m v=value m.t phase*ξ^5) :
    ‖f (value m.t (dual i)*ξ)‖ ≤ 6*(limit i:ℝ) := by
  have b : (value m.t (dual i)*ξ)^5=value m.t (weight i)*quarter m v := by
    rw [mul_pow,m.dual_weight,e];ring
  obtain ⟨_,_,_,_,u,w⟩ := certificate i
  have r : 0≤(radius i:ℝ) := (norm_nonneg _).trans (m.weight_bound f i)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (5:ℕ)≠0)).mp
  rw [←norm_pow,←map_pow,b,map_mul,norm_mul]
  exact (mul_le_mul (m.weight_bound f i) (quarter_bound m f h) (by positivity) r).trans
    (by exact_mod_cast w)

end Model
end GB33.Quintic
