import IsoField

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

variable {a b t u v c r d w k : G}

theorem square_dvd (n : d≠0) (h : d^2∣a^2) : d∣a := by
  obtain ⟨z,hz⟩ := h
  have q : (g a/g d)^2=g z := by
    rw [div_pow,←map_pow,hz,map_mul,map_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ (gn n))]
  obtain ⟨y,hy⟩ := power_int (by decide : 2≠0) q
  exact ⟨y,inj (by rw [map_mul,mul_comm];exact (div_eq_iff (gn n)).mp hy)⟩

/-- Joint cancellation in the two degree-three maps. -/
theorem cross_dvd (n : d≠0) (p : d∣t*u^2) (q : d∣t*c*(u-c)^2) : d∣t*c^3 := by
  have l : d∣t*c^4 := by
    rw [show t*c^4=t*c*(u-c)^2*(c+2*u)+t*u^2*(3*c^2-2*u*c) by ring]
    exact dvd_add (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_left p _)
  have r : d∣t*u*c^2 := by
    apply square_dvd n
    rw [show (t*u*c^2)^2=t*u^2*(t*c^4) by ring,sq d]
    exact mul_dvd_mul p l
  rw [show t*c^3=t*c*(u-c)^2+2*(t*u*c^2)-t*u^2*c by ring]
  exact dvd_sub (dvd_add q (dvd_mul_of_dvd_right r _)) (dvd_mul_of_dvd_left p _)

theorem image_cp (p : IsCoprime a b) (k : G) : IsCoprime (a^3+k*b^3) b := by
  rw [show k*b^3=k*b^2*b by ring]
  exact p.pow_left.add_mul_right_left _

theorem joint_dvd (p : IsCoprime a b) (nr : r≠0) (nd : d≠0)
    (eu : a^3+4*k*b^3=r*u) (ev : a^2*b=r*v) (cp : IsCoprime u v)
    (a1 : d∣u^3+(-27*(4*k))*v^3) (a2 : d∣9*u^2*v) :
    r^3*d ∣ 243*(4*k)^3 := by
  have rb := (image_cp p (4*k)).of_isCoprime_of_dvd_left (show r∣_ from ⟨_,eu⟩)
  have dv := (image_cp cp (-27*(4*k))).of_isCoprime_of_dvd_left a1
  have du : d∣9*u^2 := dv.dvd_of_dvd_mul_right a2
  have dk : d∣243*(4*k) := by
    apply dv.pow_right.dvd_of_dvd_mul_right (z:=v^3)
    rw [show 243*(4*k)*v^3=9*u^2*u-9*(u^3+(-27*(4*k))*v^3) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_right a1 _)
  obtain ⟨s,hs⟩ := rb.dvd_of_dvd_mul_right (show r∣a^2*b from ⟨v,ev⟩)
  have hv : v=s*b := mul_left_cancel₀ nr (by rw [←ev,hs,mul_assoc])
  have db : IsCoprime d b := dv.of_isCoprime_of_dvd_right (by rw [hv];exact dvd_mul_left ..)
  let c := u-a*s
  have eq : r*c=4*k*b^3 := by
    unfold c
    linear_combination a*hs-eu
  have q : d∣243*c*(u-c)^2 := by
    rw [show u-c=a*s by unfold c;ring,mul_pow,hs,
      show 243*c*(r*s*s^2)=243*(r*c)*s^3 by ring,eq]
    rw [show 243*(4*k*b^3)*s^3=243*(4*k)*(b^3*s^3) by ring]
    exact dvd_mul_of_dvd_left dk _
  have t := cross_dvd nd (t:=243) (u:=u) (by
    rw [show 243*u^2=27*(9*u^2) by ring];exact dvd_mul_of_dvd_right du _) q
  apply (rb.pow_left.mul_left db).pow_right.dvd_of_dvd_mul_right (z:=b^9)
  rw [show 243*(4*k)^3*b^9=243*(4*k*b^3)^3 by ring,←eq,
    show 243*(r*c)^3=r^3*(243*c^3) by ring]
  exact mul_dvd_mul dvd_rfl t

end GB355.Isogeny
