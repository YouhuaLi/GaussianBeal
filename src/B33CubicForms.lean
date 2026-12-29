import B33CubicSeparate

namespace GB33.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {a b c : G} {n : ℕ}

/-- Trace equation in one Gaussian variable u and one extension variable v.
The left side uses L.im - 2 L.re = a + b, where L = -b + (a-b)ω. -/
def Forms (a b c : G) (n : ℕ) : Prop :=
  ∃ (j m : ℕ) (δ v : R) (u : G),
    j ≤ 1 ∧ (j=1 ↔ (3:G) ∣ c) ∧ m<n ∧ energy δ=1 ∧ size δ=1 ∧
    IsCoprime (3:G) v.norm ∧
    let E := δ*eps^m
    let L := rho^j*(E*v^n)
    a=L.im-L.re ∧ b= -L.re ∧ c=3^j*(v.norm*u) ∧
    E.norm*(L.im-2*L.re) = 3^((n-1)*j)*u^n

theorem to_forms (h : Solution a b c 3 3 n) : Forms a b c n := by
  have hn : 0<n := by have := h.hz;omega
  obtain ⟨j,s,d,z,hj,jc,ec,es,el,c3,co,cz,eq⟩ := separate h
  have dv : z ∣ ι z.norm := ⟨star z,QuadraticAlgebra.algebraMap_norm_eq_mul_star _⟩
  have cp := cz.mul_right ((co.symm.map ι).of_isCoprime_of_dvd_left dv)
  obtain ⟨δ,m,v,he,hs,hm,ev⟩ := bounded_factor (c:=ι d) hn cp (by
    rw [←mul_assoc,←QuadraticAlgebra.algebraMap_norm_eq_mul_star,←map_mul,
      mul_comm _ s,←map_pow,eq])
  let E := δ*eps^m
  have en : z.norm=E.norm*v.norm^n := by rw [ev,map_mul,map_pow]
  have cn : IsCoprime (3:G) v.norm := c3.of_isCoprime_of_dvd_right
    (by rw [en];exact dvd_mul_of_dvd_right (dvd_pow_self _ hn.ne') _)
  have base : v.norm ∣ d := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn.ne').mp
    rw [←eq,en]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨u,eu⟩ := base
  have nz : v.norm ≠ 0 := by
    intro e
    have ne := ((nontrivial_iff _).mp h.hc).1
    exact ne (by rw [ec,eu,e];ring)
  have id : E.norm*s=u^n := by
    rw [en,eu,mul_pow] at eq
    apply mul_left_cancel₀ (pow_ne_zero n nz)
    linear_combination eq
  refine ⟨j,m,δ,v,u,hj,jc,hm,he,hs,cn,?_⟩
  change a=(rho^j*(E*v^n)).im-(rho^j*(E*v^n)).re ∧
    b= -(rho^j*(E*v^n)).re ∧ c=3^j*(v.norm*u) ∧
    E.norm*((rho^j*(E*v^n)).im-2*(rho^j*(E*v^n)).re)=3^((n-1)*j)*u^n
  have ll : rho^j*(E*v^n) = line a b := by rw [el,ev]
  rw [ll]
  refine ⟨by simp [line],by simp [line],by rw [ec,eu],?_⟩
  rw [show (line a b).im-2*(line a b).re=a+b by unfold line;ring,es,←id]
  ring

theorem Forms.equation (h : Forms a b c n) (hn : 0<n) :
    a^3+b^3=c^n := by
  obtain ⟨j,m,δ,v,u,_,_,_,_,_,_,h⟩ := h
  let E := δ*eps^m
  let L := rho^j*(E*v^n)
  change a=L.im-L.re ∧ b= -L.re ∧ c=3^j*(v.norm*u) ∧
    E.norm*(L.im-2*L.re)=3^((n-1)*j)*u^n at h
  obtain ⟨ha,hb,hc,eq⟩ := h
  have ll : line a b=L := by
    rw [ha,hb]
    ext1 <;> simp [line]
  have sum : a+b=L.im-2*L.re := by rw [ha,hb];ring
  have num : (line a b).norm=3^j*(E.norm*v.norm^n) := by
    rw [ll]
    unfold L
    rw [map_mul,map_mul,map_pow,map_pow,show rho.norm=(3:G) by decide]
  calc
    a^3+b^3 = (a+b)*(line a b).norm := by rw [line_norm];ring
    _ = (3:G)^j*(E.norm*(L.im-2*L.re))*v.norm^n := by rw [sum,num];ring
    _ = 3^j*(3^((n-1)*j)*u^n)*v.norm^n := by rw [eq]
    _ = (3:G)^(j+(n-1)*j)*(v.norm*u)^n := by rw [pow_add,mul_pow];ring
    _ = c^n := by
      have e : j+(n-1)*j=j*n := by
        calc
          _ = (n-1+1)*j := by ring
          _ = _ := by rw [Nat.sub_add_cancel hn,mul_comm]
      rw [e,pow_mul,←mul_pow,←hc]

theorem solution_iff_forms :
    Solution a b c 3 3 n ↔ 3 ≤ n ∧ 2 ≤ N a ∧ 2 ≤ N b ∧ 2 ≤ N c ∧
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c ∧ Forms a b c n := by
  constructor
  · intro h
    exact ⟨h.hz,h.ha,h.hb,h.hc,h.ab,h.ac,h.bc,to_forms h⟩
  rintro ⟨hn,ha,hb,hc,ab,ac,bc,forms⟩
  exact ⟨ha,hb,hc,le_rfl,le_rfl,hn,ab,ac,bc,forms.equation (by omega)⟩

#print axioms solution_iff_forms
end GB33.Cubic
