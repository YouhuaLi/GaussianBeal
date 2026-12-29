import IsoField

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

variable {k a b e : G} {x y : K}

theorem normalize_point (h : On (g k) x y) (nx : x≠0) :
    ∃ a b e : G, Raw k a b e ∧ x=g a/(g b)^2 ∧ y=g e/(g b)^3 := by
  obtain ⟨u,v,nv,cp,rfl⟩ := ratio y
  have ne := gn nv
  unfold On at h
  have he : (g u)^2=(x^3+g k)*(g v)^2 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ ne)] at h
    exact h
  have f : (x*g v)^3=g (v*(u^2-k*v^2)) := by
    simp only [map_mul,map_sub,map_pow]
    rw [he]
    ring
  obtain ⟨w,hw⟩ := power_int (by decide : 3≠0) f
  rw [hw,←map_pow] at f
  have cv : IsCoprime v (u^2-k*v^2) := by
    rw [show u^2-k*v^2=u^2+(-k*v)*v by ring]
    exact (cp.pow_left.add_mul_right_left _).symm
  obtain ⟨b,rfl⟩ := Cubic.gauss_factor cv (inj f.symm)
  have nb : b≠0 := fun t => nv (by rw [t];decide)
  have fp : (x*g b^2)^3=g (u^2-k*b^6) := by
    rw [map_pow] at he
    rw [map_sub,map_mul,map_pow,map_pow,he]
    ring
  obtain ⟨a,ha⟩ := power_int (by decide : 3≠0) fp
  rw [ha,←map_pow] at fp
  have e : u^2=a^3+k*b^6 := by rw [inj fp];ring
  have na : a≠0 := by
    apply mt (gz (a:=a)).mpr
    rw [←ha]
    exact mul_ne_zero nx (pow_ne_zero _ (gn nb))
  have c : IsCoprime (a^3) b := by
    rw [inj fp,show u^2-k*b^6=u^2+(-k*b^5)*b by ring]
    exact (cp.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide))).pow_left.add_mul_right_left _
  exact ⟨a,b,u,⟨na,nb,c.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide)),e⟩,
    (eq_div_iff (pow_ne_zero _ (gn nb))).mpr ha,by rw [map_pow]⟩

theorem Raw.on_curve (r : Raw k a b e) :
    On (g k) (g a/g b^2) (g e/g b^3) := by
  unfold On
  have f := congrArg g r.eq
  simp only [map_pow,map_add,map_mul] at f
  rw [div_pow,f]
  field_simp [gn r.nb]

end GB355.Isogeny
