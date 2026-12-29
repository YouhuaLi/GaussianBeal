import B33CubicForms


namespace GB33.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {a b c : G} {δ : R} {n : ℕ}

/-- The twelve minimal units have a Gaussian cube. -/
theorem minimal_cube (h : energy δ=1) : ∃ d : G, N d=1 ∧ δ^3=ι d := by
  have t := rep_finite h
  have z : δ.re=0 ∨ δ.im=0 ∨ δ.re-δ.im=0 := by
    by_contra! bad
    have pos (x : G) (ne : x ≠ 0) : N x ≠ 0 := by
      simpa [N,GaussianInt.norm_eq_zero] using ne
    have h1 := pos _ bad.1
    have h2 := pos _ bad.2.1
    have h3 := pos _ bad.2.2
    omega
  have hw : w^3=1 := by linear_combination (w-1)*w_rel
  rcases z with r|i|s
  · have d : δ=ι δ.im*w := by ext1 <;> simp [r,ι,w]
    rw [r,zero_sub,N_neg,show N 0=0 by decide] at t
    exact ⟨δ.im^3,by rw [N_pow,show N δ.im=1 by omega];decide,
      by exact (congrArg (fun t : R => t^3) d).trans (by rw [mul_pow,hw,mul_one,map_pow])⟩
  · have d : δ=ι δ.re := QuadraticAlgebra.ext rfl i
    rw [i,sub_zero,show N 0=0 by decide] at t
    refine ⟨δ.re^3,by rw [N_pow,show N δ.re=1 by omega];decide,?_⟩
    exact (congrArg (fun t : R => t^3) d).trans (map_pow ι δ.re 3).symm
  have same := sub_eq_zero.mp s
  have d : δ=ι (-δ.re)*w^2 := by
    rw [show w^2=(⟨-1,-1⟩:R) by decide]
    ext1 <;> simp [ι,same]
  rw [s,same,show N 0=0 by decide] at t
  refine ⟨(-δ.re)^3,by rw [N_pow,N_neg,same,show N δ.im=1 by omega];decide,?_⟩
  calc
    _ = (ι (-δ.re)*w^2)^3 := congrArg (fun x : R => x^3) d
    _ = _ := by rw [mul_pow,show (w^2)^3=(w^3)^2 by ring,hw,one_pow,mul_one,map_pow]

theorem absorb (h : energy δ=1) (s : size δ=1)
    (rn : n=4 ∨ (n.Prime ∧ 5≤n)) :
    ∃ (g : G) (r : R), N g=1 ∧ (5≤n → g=1) ∧ size r=1 ∧ δ=ι g*r^n := by
  obtain ⟨d,hd,ed⟩ := minimal_cube h
  have order : δ^12=1 := by
    rw [show δ^12=(δ^3)^4 by ring,ed,←map_pow,gauss_unit _ hd,map_one]
  rcases rn with rfl|⟨p,lo⟩
  · refine ⟨d^3,δ,by rw [N_pow,hd];decide,by omega,s,?_⟩
    rw [map_pow,←ed,show (δ^3)^3*δ^4=δ^12*δ by ring,order,one_mul]
  have two : ¬2 ∣ n := fun h => by
    rcases p.eq_one_or_self_of_dvd _ h with e|e <;> omega
  have three : ¬3 ∣ n := fun h => by
    rcases p.eq_one_or_self_of_dvd _ h with e|e <;> omega
  have eq : n*n%12=1 := by
    rw [Nat.mul_mod]
    rcases (show n%12=1 ∨ n%12=5 ∨ n%12=7 ∨ n%12=11 by omega) with e|e|e|e <;> rw [e]
  refine ⟨1,δ^n,by decide,fun _ => rfl,?_,?_⟩
  · unfold size at *
    rw [map_pow,N_pow,s,one_pow]
  rw [map_one,one_mul,←pow_mul,←Nat.mod_add_div (n*n) 12,eq,pow_add,pow_one,pow_mul,order,one_pow,mul_one]


/-- For primes at least five the residual Gaussian unit is 1. For the
fourth power the four Gaussian units are retained. -/
def NormalForms (a b c : G) (n : ℕ) : Prop :=
  ∃ (j m : ℕ) (g : G) (v : R) (u : G),
    j ≤ 1 ∧ (j=1 ↔ (3:G) ∣ c) ∧ m<n ∧ N g=1 ∧ (5≤n → g=1) ∧
    IsCoprime (3:G) v.norm ∧
    let E := ι g*eps^m
    let L := rho^j*(E*v^n)
    a=L.im-L.re ∧ b= -L.re ∧ c=3^j*(v.norm*u) ∧
    E.norm*(L.im-2*L.re) = 3^((n-1)*j)*u^n

theorem normalize (h : Forms a b c n) (rn : n=4 ∨ (n.Prime ∧ 5≤n)) :
    NormalForms a b c n := by
  obtain ⟨j,m,δ,v,u,hj,dc,hm,he,hs,cp,h⟩ := h
  obtain ⟨g,r,hg,g1,sr,eq⟩ := absorb he hs rn
  let E := ι g*eps^m
  let L := rho^j*(E*(r*v)^n)
  have f : δ*eps^m=E*r^n := by unfold E;rw [eq];ring
  have e : rho^j*(δ*eps^m*v^n)=L := by unfold L;rw [f,mul_pow r v,mul_assoc E]
  let i := r.norm^3
  have one : r.norm*i=1 := by unfold i;rw [←pow_succ',gauss_unit r.norm sr]
  have cr : IsCoprime (3:G) r.norm := ⟨0,i,by rw [zero_mul,zero_add,mul_comm,one]⟩
  refine ⟨j,m,g,r*v,i*u,hj,dc,hm,hg,g1,by rw [map_mul];exact cr.mul_right cp,?_⟩
  change a=(rho^j*(δ*eps^m*v^n)).im-(rho^j*(δ*eps^m*v^n)).re ∧
    b= -(rho^j*(δ*eps^m*v^n)).re ∧ c=3^j*(v.norm*u) ∧
    (δ*eps^m).norm*((rho^j*(δ*eps^m*v^n)).im-2*(rho^j*(δ*eps^m*v^n)).re)=3^((n-1)*j)*u^n at h
  rw [e,f,map_mul,map_pow] at h
  obtain ⟨ha,hb,hc,hq⟩ := h
  refine ⟨ha,hb,?_,?_⟩
  · rw [hc,map_mul,show r.norm*v.norm*(i*u)=(r.norm*i)*(v.norm*u) by ring,one,one_mul]
  change E.norm*(L.im-2*L.re)=3^((n-1)*j)*(i*u)^n
  calc
    _ = (r.norm*i)^n*(E.norm*(L.im-2*L.re)) := by rw [one,one_pow,one_mul]
    _ = _ := by rw [mul_pow,mul_pow];linear_combination i^n*hq

theorem NormalForms.forms (h : NormalForms a b c n) : Forms a b c n := by
  obtain ⟨j,m,g,v,u,hj,dc,hm,hg,_,cp,h⟩ := h
  have eg : energy (ι g)=1 := by
    have t := N_cast g
    rw [hg,Nat.cast_one] at t
    simp [energy,form,ι]
    linarith
  exact ⟨j,m,ι g,v,u,hj,dc,hm,eg,by
    unfold size ι
    rw [QuadraticAlgebra.norm_algebraMap,N_pow,hg,one_pow],cp,h⟩

theorem normal_iff (rn : n=4 ∨ (n.Prime ∧ 5≤n)) :
    Solution a b c 3 3 n ↔ 2 ≤ N a ∧ 2 ≤ N b ∧ 2 ≤ N c ∧
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c ∧ NormalForms a b c n := by
  constructor
  · intro sol
    exact ⟨sol.ha,sol.hb,sol.hc,sol.ab,sol.ac,sol.bc,normalize (to_forms sol) rn⟩
  rintro ⟨ha,hb,hc,ab,ac,bc,F⟩
  exact solution_iff_forms.mpr ⟨by rcases rn with rfl|h <;> omega,ha,hb,hc,ab,ac,bc,F.forms⟩

#print axioms normal_iff
end GB33.Cubic
