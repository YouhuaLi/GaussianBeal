import IsoBeta

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

def phi (k x : K) := (x^3+4*k)/x^2
def psi (k x : K) := phi (-27*k) x/9
def trip (k x : K) := psi k (phi k x)
variable {k d A x y : K}

theorem phi_curve (h : On k x y) (n : x≠0) :
    On (-27*k) (phi k x) (y*(x^3-8*k)/x^3) := by
  unfold On at *
  unfold phi
  rw [div_pow,mul_pow,h]
  field_simp
  ring

theorem scale_curve (h : On (-27*(-27*k)) x y) :
    On k (x/9) (y/27) := by
  unfold On at *
  rw [div_pow,h]
  ring

theorem psi_curve (h : On (-27*k) x y) (n : x≠0) :
    ∃ v, On k (psi k x) v := ⟨_,scale_curve (phi_curve h n)⟩

theorem cube_formula (e : On (A^2*d) x y) (h : IsCube (beta d A y)) :
    ∃ u v : K, x=u^2-d*v^2 ∧ A=v*(3*u^2+d*v^2) := by
  obtain ⟨⟨u,v⟩,h⟩ := h
  refine ⟨u,v,cube_injective ?_,?_⟩
  · have m := congrArg (fun z : L d => z.norm) h
    rw [pow_succ,sq] at m
    simp [beta,QuadraticAlgebra.norm_def] at m
    unfold On at e
    linear_combination m-e
  have m := congrArg (fun z : L d => z.im) h
  rw [pow_succ,sq] at m
  simp [beta] at m
  linear_combination m

theorem cube_left (e : On k x y) (h : IsCube (beta d A y)) (a : k=A^2*d)
    (n : A≠0) : ∃ t s, On (-27*k) t s ∧ x=psi k t := by
  subst k
  obtain ⟨u,v,rfl,rfl⟩ := cube_formula e h
  have nz := (mul_ne_zero_iff.mp n).2
  let t := 3*(3*u^2+d*v^2)
  have nt : t≠0 := mul_ne_zero (by norm_num) nz
  refine ⟨t,3*t*u,?_,?_⟩
  · unfold On t;ring
  unfold psi phi
  field_simp [nt]
  unfold t
  ring

theorem cube_right (e : On (-27*k) x y) (h : IsCube (beta d A y)) (a : -27*k=A^2*d)
    (n : A≠0) : ∃ t s, On k t s ∧ x=phi k t := by
  rw [a] at e
  obtain ⟨u,v,rfl,rfl⟩ := cube_formula e h
  have nz := (mul_ne_zero_iff.mp n).2
  let t := (3*u^2+d*v^2)/3
  have nt : t≠0 := div_ne_zero nz (by norm_num)
  refine ⟨t,t*u,?_,?_⟩
  · unfold On t
    linear_combination a/27
  unfold phi
  rw [eq_div_iff (pow_ne_zero _ nt)]
  unfold t
  linear_combination 4*a/27

end GB355.Isogeny
