import Q5Needs

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def period (p : ℤ) : ℤ := if p=5 then 25 else p

theorem lift_fifth {A : Type} [CommRing A] (a b : A) (p : ℤ) :
    (period p:A)∣(a+p*b)^5-a^5 := by
  by_cases h : p=5
  · subst p
    refine ⟨a^4*b+10*a^3*b^2+50*a^2*b^3+125*a*b^4+125*b^5,?_⟩
    norm_num [period]
    ring
  rw [period,ite_eq_right h]
  exact ⟨5*a^4*b+10*p*a^3*b^2+10*(p:A)^2*a^2*b^3+5*(p:A)^3*a*b^4+(p:A)^4*b^5,by ring⟩

theorem rebuild_add (x y : Coef) (p : ℤ) :
    rebuild (x+p • y)=rebuild x+p • rebuild y := by
  funext i
  simp [rebuild]
  ring

theorem output_mod (p : ℤ) {x y : Coef} (h : ∀ i,p∣x i-y i) :
    ∀ i,period p∣output x i-output y i := by
  choose z hz using h
  have e : x=y+p • z := by
    funext i
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←hz];ring
  apply realize
  intro K _ _ m
  have d : (period p:𝓞 K)∣value m.t (output x)-value m.t (output y) := by
    rw [output,output,m.times_eq,m.times_eq,m.fifth_eq,m.fifth_eq,
      e,rebuild_add,value_add,value_smul,←mul_sub]
    exact dvd_mul_of_dvd_right (lift_fifth _ _ _) _
  obtain ⟨a,ha⟩ := d
  obtain ⟨b,rfl⟩ := m.integral a
  have q : output x=output y+period p • b := by
    apply m.coeff_inj
    rw [value_add,value_smul];linear_combination ha
  intro i
  rw [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]
  exact dvd_mul_right ..

end GB33.Quintic
