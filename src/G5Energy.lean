import G5Units

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
theorem energy_mul (a b : S) :
    energy (a*b)+energy (star a*b)=energy a*energy b := by
  simp [energy,form]
  ring

theorem submul (a b : S) : energy (a*b)≤energy a*energy b := by
  rw [←energy_mul];exact le_add_of_nonneg_right (energy_nonneg _)

theorem scale (a : G) (b : S) : energy (inc a*b)=N a*energy b := by
  rw [N_cast]
  simp [energy,form,inc]
  ring

theorem rec_energy (a b : S) :
    energy (a*(a*b))=energy a*energy (a*b)-(size a:ℤ)*energy b := by
  have h := energy_mul a (a*b)
  rw [←mul_assoc (star a),mul_comm (star a),←QuadraticAlgebra.algebraMap_norm_eq_mul_star,scale] at h
  unfold size
  linarith only [h]

theorem five_energy (a : S) :
    energy (a^5)=energy a^5-5*size a*energy a^3+5*(size a:ℤ)^2*energy a := by
  rw [pow_succ' a 4,pow_succ' a 3,rec_energy,pow_succ' a 2,rec_energy,
    pow_succ' a 1,rec_energy,pow_one]
  have e := rec_energy a 1
  rw [mul_one,show energy 1=2 by decide] at e
  rw [e]
  ring

theorem energy_root (a : S) : energy a^5 ≤ 16*energy (a^5) := by
  have h : 0≤energy a^2-4*(size a:ℤ) := by linarith [pell a,sq_nonneg (cross a)]
  have g : 0≤3*energy a^2-4*(size a:ℤ) := by linarith [sq_nonneg (energy a)]
  rw [five_energy]
  nlinarith only [mul_nonneg (energy_nonneg a) (mul_nonneg h g)]

theorem length (z : S) : 5*(N z.re:ℤ)≤3*energy z := by
  rw [N_cast]
  unfold energy form
  nlinarith only [sq_nonneg (z.re.re+3*z.im.re),sq_nonneg (z.re.im+3*z.im.im)]

end GB33.Golden
