import G5Units
import Q5Rigid

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

def coef (j : ℕ) : G := if j=0 then 1 else -3
def side (j : ℕ) : G := if j=0 then -3 else 1
def fac (j : ℕ) : G := if j=0 then 1 else 9

def X (j : ℕ) (v : R) := if j=0 then Quintic.zed v else v.im
def Y (j : ℕ) (v : R) := if j=0 then v.im else Quintic.zed v
def D (j : ℕ) (v : R) : S :=
  if j=0 then ⟨v.re^2-v.re*v.im-2*v.im^2,-3*v.im^2⟩
  else ⟨3*v.re^2-3*v.re*v.im,(Quintic.zed v)^2⟩

def proj (d : S) := 4*d.re-3*d.im
def f : S := 3+4*φ

theorem phi_relation : φ^2=φ+1 := by decide
theorem f_val : f=⟨3,4⟩ := by decide
theorem first_coeff (j : ℕ) (v : R) : proj (D j v)=coef j*(X j v)^2 := by
  by_cases h : j=0 <;> simp [proj,D,coef,X,Quintic.zed,h] <;> ring
theorem other_coeff (j : ℕ) (v : R) : (D j v).im=side j*(Y j v)^2 := by
  by_cases h : j=0 <;> simp [D,side,Y,h]

theorem tr0 (v : R) : Quintic.tr 0 (rho^0*v^5)= -(X 0 v*(D 0 v).norm) := by
  rw [Quintic.fifth_coords,pow_zero,one_mul]
  simp [Quintic.tr,Quintic.fp,Quintic.fq,X,D,Quintic.zed,QuadraticAlgebra.norm_def]
  ring

theorem tr1 (v : R) : Quintic.tr 1 (rho^1*v^5)= 9*X 1 v*(D 1 v).norm := by
  rw [Quintic.fifth_coords,pow_one,show rho=⟨1,2⟩ by decide]
  simp [Quintic.tr,Quintic.fp,Quintic.fq,X,D,Quintic.zed,QuadraticAlgebra.norm_def]
  ring

theorem cp_two (h : Quintic.Good j (rho^j*v^5)) : IsCoprime (D j v).norm (2:G) := by
  have nz : ¬(Quintic.aboveTwo v.re=0 ∧ Quintic.aboveTwo v.im=0) := by
    obtain ⟨a,b,e⟩ := Quintic.coords h
    rintro ⟨f,g⟩
    have w := congrArg Quintic.aboveTwo e
    rw [map_add,map_mul,map_mul,f,g,mul_zero,mul_zero,add_zero,map_one] at w
    exact zero_ne_one w
  have t : ∀ a b : ZMod 2, ¬(a=0 ∧ b=0) →
    (a^2-a*b-2*b^2)^2+(a^2-a*b-2*b^2)*(-3*b^2)-(-3*b^2)^2≠0 ∧
    (3*a^2-3*a*b)^2+(3*a^2-3*a*b)*(2*a-b)^2-((2*a-b)^2)^2≠0 := by decide +kernel
  have ne : Quintic.aboveTwo (D j v).norm≠0 := by
    rw [QuadraticAlgebra.norm_def]
    by_cases k : j=0
    · simpa only [D,ite_eq_left k,map_add,map_mul,map_sub,map_ofNat,map_pow,map_neg,one_mul,sq]
        using (t _ _ nz).1
    simpa only [D,ite_eq_right k,Quintic.zed,map_add,map_mul,map_sub,map_ofNat,map_pow,one_mul,sq]
      using (t _ _ nz).2
  have ramN : ¬ram∣(D j v).norm := by
    rintro ⟨z,e⟩
    apply ne
    rw [e,map_mul,show Quintic.aboveTwo ram=0 by decide,zero_mul]
  have cp := (Spectral.ram_prime.coprime_iff_not_dvd.mpr ramN).symm
  exact (cp.pow_right (n:=2)).of_isCoprime_of_dvd_right ⟨⟨0,1⟩,by decide⟩

theorem zed_three (h : Quintic.Good j (rho^j*v^5)) : ¬(3:G)∣Quintic.zed v := by
  rintro ⟨r,g⟩
  have a : v.im=2*v.re-3*r := by rw [←g,Quintic.zed];ring
  let y : R := ⟨-v.re^2+4*v.re*r-3*r^2,r*v.im⟩
  have b : v^2=ι 3*y := by
    ext1 <;> simp [sq,y,ι,a] <;> ring
  let d := rho^j*y*v^3
  have e : rho^j*v^5=ι 3*d := by
    rw [show v^5=v^2*v^3 by ring,b]
    unfold d
    ring
  have c := h.cp
  rw [e] at c
  apply Cubic.prime3.not_isUnit
  exact c.isUnit_of_dvd' (show (3:G)∣Quintic.lhs (ι 3*d) from
    ⟨Quintic.lhs d,by simp [Quintic.lhs,ι];ring⟩)
    (show (3:G)∣Quintic.rhs (ι 3*d) from ⟨Quintic.rhs d,by simp [Quintic.rhs,ι]⟩)

theorem nontriv (h : Quintic.Good 0 (rho^0*v^5)) : (X 0 v)^2≠(Y 0 v)^2 := by
  intro e
  simp [X,Y,Quintic.zed] at e
  have a := h.left
  have b := h.right
  rw [pow_zero,one_mul,Quintic.fifth_coords] at a b
  simp only [Quintic.lhs,Quintic.rhs,Quintic.fp,Quintic.fq] at a b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with g|g
  · have k : v.re=v.im := by
      apply mul_left_cancel₀ (show (2:G)≠0 by decide)
      linear_combination g
    rw [k] at b
    ring_nf at b
    exact (by decide : ¬2≤N 0) b
  have k : v.re=0 := by
    apply mul_left_cancel₀ (show (2:G)≠0 by decide)
    linear_combination g
  rw [k] at a
  ring_nf at a
  exact (by decide : ¬2≤N 0) a
end GB33.Golden
