import Q5First

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {m j : ℕ} {v z : R}

def eta : R := 2+ι gi*rho
def twist (j : ℕ) (v : R) := (rho^j*eta)*v^5

def zed (v : R) := 2*v.re-v.im
def kay (v : R) := gi*v.im

theorem eta_eq : eta=⟨2+gi,2*gi⟩ := by decide
theorem gi_sq : gi^2+1=0 := by decide

theorem twist_eq (j : ℕ) (v : R) :
    lin j 2 v=twist j ((ι gi*w)^5*v) := by
  have h : eps^2=(ι gi*w)*eta := by decide
  have a : ((ι gi*w)^5)^5=ι gi*w := by decide +kernel
  rw [lin,coeff,twist,h,mul_pow ((ι gi*w)^5),a]
  ring

theorem twist0 (v : R) : binary (zed v) (kay v)= -32*tr 0 (twist 0 v) := by
  have b : tr 0 (twist 0 v)= -4*fp v.re v.im+(2+3*gi)*fq v.re v.im := by
    rw [twist,pow_zero,one_mul,fifth_coords,eta_eq]
    simp [tr]
    ring
  rw [b,zed,kay,binary,fp,fq]
  generalize v.re=a;generalize v.im=b
  linear_combination (960*a^3*b^2 - 1440*a^2*b^3 + 360*a*b^4 - 54*b^5*gi^3 + 60*b^5
    + gi^2*(360*a*b^4 - 180*b^5) + gi*(-720*a^2*b^3 + 720*a*b^4 - 126*b^5))*gi_sq

theorem twist1 (v : R) : binary (3*kay v) (zed v)=96*gi*tr 1 (twist 1 v) := by
  have b : tr 1 (twist 1 v)=9*(2*gi*fp v.re v.im+(2-gi)*fq v.re v.im) := by
    rw [twist,pow_one,fifth_coords,eta_eq,show rho=⟨1,2⟩ by decide]
    simp [tr]
    ring
  rw [b,zed,kay,binary,fp,fq]
  generalize v.re=a;generalize v.im=b
  linear_combination (-1728*a^5 + 4320*a^4*b - 4320*a^3*b^2 + 2160*a^2*b^3 - 540*a*b^4
    + 972*b^5*gi^3 + 54*b^5 + gi^2*(-4860*a*b^4 + 2430*b^5)
    + gi*(12960*a^2*b^3 - 12960*a*b^4 + 2268*b^5))*gi_sq

theorem twist_cp (h : Good j (twist j v)) :
    ∃ r s : G, r*zed v+s*kay v=2 := by
  obtain ⟨r,s,he⟩ := coords h
  refine ⟨r,-gi*(r+2*s),?_⟩
  rw [zed,kay]
  linear_combination 2*he - (r+2*s)*v.im*gi_sq

theorem no_second_ramified (h : Good 1 (twist 1 v)) : False := by
  obtain ⟨r,s,t⟩ := twist_cp h
  obtain ⟨u,hu⟩ := h.pow
  apply no_axial (x:=3*kay v) (y:=zed v) (u:=2*gi*u)
  · refine ⟨s,3*r,?_⟩
    linear_combination 3*t
  rw [twist1,hu,mul_pow,mul_pow,show gi^5=gi by decide]
  ring

def Diagonal (v : R) : Prop :=
  Narrow 0 (twist 0 v) ∧ primitive (zed v) (kay v) ∧ ∃ u : G, binary (zed v) (kay v)=u^5

theorem cases_five (h : Solution a b c 3 3 5) (hcap : Cap a b c) :
    (∃ j v, j≤1 ∧ Narrow j (lin j 0 v)) ∨ ∃ v, Diagonal v := by
  obtain ⟨j,m,v,hj,hm,en⟩ := normal h hcap
  interval_cases m
  · exact .inl ⟨j,v,hj,en⟩
  · exact (no_first hj en.toGood).elim
  rw [twist_eq] at en
  generalize (ι gi*w)^5*v=d at en
  interval_cases j
  · obtain ⟨r,s,t⟩ := twist_cp en.toGood
    obtain ⟨u,hu⟩ := en.pow
    refine .inr ⟨d,en,⟨3*r,3*s,?_⟩,-2*u,?_⟩
    · linear_combination 3*t
    rw [twist0,hu,mul_pow]
    ring
  exact (no_second_ramified en.toGood).elim

#print axioms cases_five
end GB33.Quintic
