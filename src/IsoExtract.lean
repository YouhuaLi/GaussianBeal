import IsoFactors

namespace GB355.Isogeny
open Ideal
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

variable {R : Type*} [CommRing R] [IsDomain R] {x y t : R}

omit [IsDomain R] in
theorem line_mul (x y : R) : line x * line y = line (x*y) := Ideal.span_singleton_mul_span_singleton ..
omit [IsDomain R] in
theorem line_pow (x : R) (n : ℕ) : line x ^ n=line (x^n) := Ideal.span_singleton_pow ..

omit [IsDomain R] in
lemma line_dvd {x y : R} (h : line x≤line y) : y∣x :=
  Ideal.mem_span_singleton.mp (h (Ideal.mem_span_singleton_self _))

omit [IsDomain R] in
lemma pair_ne {x : R} (nx : x≠0) (J : Ideal R) : line x + J ≠ ⊥ := by
  intro h
  apply nx
  have l : line x ≤ ⊥ := (le_sup_left : line x≤line x⊔J).trans_eq h
  exact Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp l)

theorem ClassTwo.cube_dvd (c : ClassTwo R) (n : x≠0) (h : x^3∣y^3) : x∣y := by
  let I := line x+line y
  obtain ⟨z,nz,hz⟩ := c I (pair_ne n _)
  have le : line y * I^2 ≤ line x * I^2 := by
    have a : line x*(line y*I)≤line x*I^2 := by
      rw [sq]
      have r : line y≤I := le_sup_right
      gcongr
    have r : line x≤I := le_sup_left
    have u : line y≤I := le_sup_right
    rw [show line y*I^2=line x*(line y*I)+line x*(line y*line y)+line y^3 by unfold I;ring]
    refine sup_le (sup_le a ?_) ?_
    · rw [sq];gcongr
    rw [line_pow]
    exact (line_le h).trans (by rw [←line_pow,pow_succ'];gcongr)
  rw [hz,mul_comm (line y) (line z),mul_comm (line x) (line z)] at le
  exact line_dvd ((Ideal.span_singleton_mul_right_mono nz).mp le)

def CubeUp (x : R) := ∃ a : R, ∃ e : R, IsUnit e ∧ x=e*a^3

theorem ClassTwo.square_cube (c : ClassTwo R) (n : x≠0) (h : CubeUp (x^2)) : CubeUp x := by
  obtain ⟨a,e,u,f⟩ := h
  have d : x^3∣(a^2)^3 := by
    rw [show (a^2)^3=(a^3)^2 by ring]
    apply (u.pow 2).dvd_mul_left.mp
    rw [←mul_pow,←f]
    rw [←pow_mul]
    exact pow_dvd_pow x (by decide : 3≤2*2)
  obtain ⟨b,q⟩ := c.cube_dvd n d
  refine ⟨b,e^2,u.pow 2,mul_left_cancel₀ (pow_ne_zero 3 n) ?_⟩
  calc
    x^3*x = (x^2)^2 := by ring
    _ = e^2*(a^2)^3 := by rw [f];ring
    _ = _ := by rw [q];ring

theorem ClassTwo.extract (c : ClassTwo R) (n : x≠0) (cp : IsCoprime x y)
    (h : x*y=t^3) : CubeUp x := by
  let I := line x+line t
  have hx : x∈I := (le_sup_left : line x≤line x⊔line t) (Ideal.mem_span_singleton_self _)
  have ht : t∈I := (le_sup_right : line t≤line x⊔line t) (Ideal.mem_span_singleton_self _)
  have c3 : I^3=line x := by
    apply le_antisymm
    · rw [show I^3=line x*(I^2+line t*I+line t^2)+line t^3 by unfold I;ring]
      refine sup_le Ideal.mul_le_left ?_
      rw [line_pow,←h]
      exact line_le (dvd_mul_right ..)
    apply (I^3).span_singleton_le_iff_mem.mpr
    obtain ⟨a,b,e⟩ := cp.pow_left (m:=2)
    have p : x^3∈I^3 := Ideal.pow_mem_pow hx _
    have q : t^3∈I^3 := Ideal.pow_mem_pow ht _
    rw [←h] at q
    simpa only [show a*x^3+b*(x*y)=x by linear_combination x*e] using
      (I^3).add_mem ((I^3).mul_mem_left a p) ((I^3).mul_mem_left b q)
  obtain ⟨z,nz,hz⟩ := c I (pair_ne n _)
  have rel : line z * I=line x := by rw [←hz,←pow_succ,c3]
  have d := line_dvd (show line x≤line z by rw [←rel];exact Ideal.mul_le_left)
  obtain ⟨b,eb⟩ := d
  have e : I=line b :=
    (Ideal.span_singleton_mul_right_inj nz).mp (rel.trans (by rw [eb,line_mul]))
  have v : line (b^3)=line x := by rw [←line_pow,←e,c3]
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp v
  exact ⟨b,u,u.isUnit,(mul_comm _ _ |>.trans hu).symm⟩

end GB355.Isogeny
