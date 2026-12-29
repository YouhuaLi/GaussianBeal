import Q5Normal

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {m j : ℕ} {v z : R}

abbrev gi : G := Spectral.ii

theorem coords {d : R} (h : Good j (d*v^5)) : IsCoprime v.re v.im := by
  have e : d*v^5=d*v^4*v := by rw [pow_succ,mul_assoc]
  rw [e] at h
  obtain ⟨r,s,g⟩ := h.cp
  generalize d*v^4=D at g
  refine ⟨r*(D.im-D.re)-s*D.re,r*D.re+s*D.im,?_⟩
  simp [lhs,rhs] at g
  linear_combination g

def fp {A : Type} [CommRing A] (x y : A) := x^5-10*x^3*y^2+10*x^2*y^3-y^5
def fq {A : Type} [CommRing A] (x y : A) := 5*x^4*y-10*x^3*y^2+5*x*y^4-y^5
theorem fifth_coords (v : R) : v^5=⟨fp v.re v.im,fq v.re v.im⟩ := by
  ext1 <;> simp [pow_succ,fp,fq] <;> ring
def first0 {A : Type} [CommRing A] (i x y : A) :=
  (i-2)*fp x y+(1+i)*fq x y
def first1 {A : Type} [CommRing A] (i x y : A) :=
  9*(i*fp x y+(1-i)*fq x y)

theorem eps0 (v : R) : tr 0 (lin 0 1 v)=first0 gi v.re v.im := by
  rw [lin,fifth_coords,coeff,pow_zero,pow_one,one_mul,show eps=⟨1,gi⟩ by decide]
  simp [tr,first0]
  ring
theorem eps1 (v : R) : tr 1 (lin 1 1 v)=first1 gi v.re v.im := by
  rw [lin,fifth_coords,coeff,pow_one,pow_one,show eps=⟨1,gi⟩ by decide,
    show rho=⟨1,2⟩ by decide]
  simp [tr,first1]
  ring

set_option maxHeartbeats 12000000 in
theorem miss : ∀ x y : L, (hit (first0 7 x y) ∨ hit (first1 7 x y)) →
    red x=0 ∧ red y=0 := by decide +kernel

theorem no_first (hj : j≤1) (h : Good j (lin j 1 v)) : False := by
  obtain ⟨u,hu⟩ := h.pow
  have g : hit (proj true (tr j (lin j 1 v))) := by rw [hu,map_pow];exact hits _
  have ig : proj true gi=7 := by decide +kernel
  have t : red (proj true v.re)=0 ∧ red (proj true v.im)=0 := by
    apply miss
    interval_cases j
    · left
      rw [eps0] at g
      simpa only [first0,fp,fq,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat,ig] using g
    right
    rw [eps1] at g
    simpa only [first1,fp,fq,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat,ig] using g
  obtain ⟨r,s,e⟩ := coords h
  refine viewed (x:=v.re) (y:=v.im) ⟨6*r,6*s,?_⟩ true t
  linear_combination 6*e

end GB33.Quintic
