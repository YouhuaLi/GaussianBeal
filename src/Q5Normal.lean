import Q5Axial
import B33CubicCanonical

namespace GB33
namespace Spectral
def ii : G := ⟨0,1⟩
theorem ram_prime : Prime ram := by
  apply Irreducible.prime
  refine ⟨((nontrivial_iff _).mp (by decide : 2 ≤ N ram)).2, ?_⟩
  intro a b h
  have h2 : N a * N b = 2 := by rw [← N_mul,← h]; decide
  have hd : N a ∣ 2 := ⟨N b,h2.symm⟩
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with ht|ht
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ht)
  · rw [ht] at h2
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (show N b = 1 by omega))


end Spectral
namespace Quintic
open Cyclo Cubic
theorem sz_star (z : R) : size (star z)=size z := by
  have f : (star z).norm=z.norm := by simp [QuadraticAlgebra.norm_def];ring
  rw [size,f,size]
def Cap (a b c : G) := ∀ j : ℕ, j≤1 → (j=1 ↔ (3:G) ∣ c) →
  N (a^2-a*b+b^2)<9^j*2^433 ∧ N (a+b)^2<9^j*2^433
end Quintic
end GB33

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {m j : ℕ} {v z : R}

def inverseE : R := ⟨⟨1,1⟩,1⟩
theorem inverseE_ok : eps*inverseE=1 := by decide

theorem size_pow (x : R) (n : ℕ) : size (x^n)=size x^n := by
  rw [size,map_pow,N_pow];rfl

theorem coord_sum (v : R) : v+star v=ι (2*v.re-v.im) := by
  ext1 <;> simp [ι]
  ring

def coeff (j m : ℕ) := rho^j*eps^m
def lin (j m : ℕ) (v : R) := coeff j m*v^5
def lhs (z : R) := z.im-z.re
def rhs (z : R) := -z.re
def tr (j : ℕ) (z : R) : G := 3^j*(z.im-2*z.re)

structure Good (j : ℕ) (z : R) : Prop where
  pow : ∃ u : G, tr j z=u^5
  nz : tr j z ≠ 0
  left : 2 ≤ N (lhs z)
  right : 2 ≤ N (rhs z)
  cp : IsCoprime (lhs z) (rhs z)

theorem unit_five (hu : N u=1) : u^5=u := by
  rw [pow_succ,gauss_unit u hu,one_mul]

theorem tr_mul (j : ℕ) (u : G) (z : R) : tr j (ι u*z)=u*tr j z := by
  simp [tr,ι];ring

theorem Good.scale (h : Good j z) (hu : N u=1) : Good j (ι u*z) := by
  have l : lhs (ι u*z)=u*lhs z := by simp [lhs,ι];ring
  have r : rhs (ι u*z)=u*rhs z := by simp [rhs,ι]
  have un := Zsqrtd.norm_eq_one_iff.mp hu
  refine ⟨?_,by rw [tr_mul];exact mul_ne_zero un.ne_zero h.nz,
    by rw [l,N_mul,hu,one_mul];exact h.left,by rw [r,N_mul,hu,one_mul];exact h.right,?_⟩
  · obtain ⟨v,k⟩ := h.pow
    exact ⟨u*v,by rw [tr_mul,k,mul_pow,unit_five hu]⟩
  rw [l,r]
  exact (isCoprime_mul_units_left un un _ _).mpr h.cp

theorem Good.conj (h : Good j z) : Good j (star z) := by
  have l : lhs (star z)=rhs z := by simp [lhs,rhs]
  have r : rhs (star z)=lhs z := by simp [lhs,rhs];ring
  have k : tr j (star z)=tr j z := by simp [tr];ring
  exact ⟨k.symm ▸ h.pow,by rw [k];exact h.nz,by rw [l];exact h.right,
    by rw [r];exact h.left,by rw [l,r];exact h.cp.symm⟩

structure Narrow (j : ℕ) (z : R) : Prop extends Good j z where
  first : size z<9^j*2^433
  second : size (z+star z)<9^j*2^433

theorem Narrow.conj (h : Narrow j z) : Narrow j (star z) := by
  exact ⟨h.toGood.conj, by rw [sz_star];exact h.first,
    by rw [star_star,add_comm];exact h.second⟩

theorem Narrow.scale (h : Narrow j z) (hu : N u=1) : Narrow j (ι u*z) := by
  have su : size (ι u)=1 := by rw [size,QuadraticAlgebra.norm_algebraMap,N_pow,hu,one_pow]
  have st : star (ι u)=ι u := by ext1 <;> simp [ι]
  refine ⟨h.toGood.scale hu,by rw [size_mul,su,one_mul];exact h.first,?_⟩
  rw [star_mul,st,mul_comm (star z),←mul_add,size_mul,su,one_mul]
  exact h.second

theorem mirror (h : Narrow j (lin j m v)) (hm : m≤5) :
    Narrow j (lin j (5-m) (inverseE*star v)) := by
  let d := (-1:G)^j*(-Spectral.ii)^m
  have nd : N d=1 := by
    simp only [d,N_mul,N_pow,N_neg,show N 1=1 by decide,show N Spectral.ii=1 by decide,one_pow,one_mul]
  have r : eps^(5-m)*inverseE^5=inverseE^m := by
    rw [show inverseE^5=inverseE^(5-m)*inverseE^m by rw [←pow_add,Nat.sub_add_cancel hm],
        ←mul_assoc,←mul_pow,inverseE_ok,one_pow,one_mul]
  have t : star (lin j m v)=ι d * lin j (5-m) (inverseE*star v) := by
    simp only [d,lin,coeff,star_mul,star_pow,show star rho= -rho by decide,
      show star eps=ι (-Spectral.ii)*inverseE by decide,neg_pow rho j,mul_pow,map_mul,map_pow,map_neg,map_one]
    linear_combination -((-1:R)^j*(-ι Spectral.ii)^m*rho^j*star v^5)*r
  have w := h.conj.scale (u:=d^3) (by rw [N_pow,nd,one_pow])
  rw [t,←mul_assoc,←map_mul,←pow_succ,gauss_unit _ nd,map_one,one_mul] at w
  exact w

theorem trace_pow (e : (eps^m).norm*(z.im-2*z.re)=3^((5-1)*j)*u^5) :
    ∃ w : G, tr j z=w^5 := by
  let d := (eps^m).norm
  have nd : N d=1 := by unfold d;rw [map_pow,N_pow,show N eps.norm=1 by decide,one_pow]
  have f : d*tr j z=(3^j*u)^5 := by
    rw [tr,←mul_assoc,mul_comm d,mul_assoc,show d=(eps^m).norm from rfl,e,mul_pow,
      ←mul_assoc,←pow_add,←pow_mul,show j+(5-1)*j=j*5 by omega]
  refine ⟨d^3*(3^j*u),?_⟩
  rw [mul_pow,unit_five (show N (d^3)=1 by rw [N_pow,nd,one_pow]),←f,
    ←mul_assoc,←pow_succ,gauss_unit _ nd,one_mul]

theorem narrowed (h : Solution a b c 3 3 5) (hcap : Cap a b c) :
    ∃ j m v, j≤1 ∧ m<5 ∧ Narrow j (lin j m v) := by
  obtain ⟨j,m,g,v,u,hj,jc,hm,_,g1,cp,forms⟩ :=
    normalize (to_forms h) (.inr ⟨by decide,by decide⟩)
  rw [g1 (by decide),map_one,one_mul] at forms
  dsimp only at forms
  rw [←mul_assoc (rho^j)] at forms
  change a=lhs (lin j m v) ∧ b=rhs (lin j m v) ∧ c=3^j*(v.norm*u) ∧
    (eps^m).norm*((lin j m v).im-2*(lin j m v).re)=3^((5-1)*j)*u^5 at forms
  obtain ⟨ha,hb,_,t⟩ := forms
  have line_eq : line a b=lin j m v := by
    rw [ha,hb]
    ext1 <;> simp [line,lhs,rhs]
  have ne : a+b ≠ 0 := by
    have e : (a+b)*(line a b).norm=c^5 := by rw [line_norm];linear_combination h.eqn
    exact left_ne_zero_of_mul (e ▸ pow_ne_zero 5 ((nontrivial_iff _).mp h.hc).1)
  have tg : Good j (lin j m v) := by
    refine ⟨trace_pow t,?_,ha ▸ h.ha,hb ▸ h.hb,by rw [←ha,←hb];exact h.ab⟩
    rw [←line_eq,tr]
    apply mul_ne_zero (pow_ne_zero _ (by decide))
    convert ne using 2
    simp [line]
    ring
  obtain ⟨l,r⟩ := hcap j hj jc
  refine ⟨j,m,v,hj,hm,tg,?_,?_⟩
  · rw [←line_eq,size,line_norm,show (a+b)^2-3*a*b=a^2-a*b+b^2 by ring]
    exact l
  have sum : line a b+star (line a b)=ι (-(a+b)) := by
    rw [coord_sum]
    congr 1
    simp [line];ring
  rw [←line_eq,sum,size,QuadraticAlgebra.norm_algebraMap,N_pow,N_neg]
  exact r

theorem normal (h : Solution a b c 3 3 5) (hcap : Cap a b c) :
    ∃ j m v, j≤1 ∧ m≤2 ∧ Narrow j (lin j m v) := by
  obtain ⟨j,m,v,hj,hm,hv⟩ := narrowed h hcap
  by_cases sm : m≤2
  · exact ⟨j,m,v,hj,sm,hv⟩
  exact ⟨j,5-m,_,hj,by omega,mirror hv hm.le⟩
#print axioms normal
end GB33.Quintic
