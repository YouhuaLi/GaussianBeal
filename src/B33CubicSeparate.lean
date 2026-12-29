import B33CubicUnits

namespace GB33.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {a b c t : G} {n : ℕ} {z : R}

def line (a b : G) : R := ⟨-b,a-b⟩

theorem line_norm (a b : G) : (line a b).norm = (a+b)^2-3*a*b := by
  rw [QuadraticAlgebra.norm_def]
  unfold line
  ring

/-- Remove the ramified prime simultaneously from all three factors. -/
theorem separate (h : Solution a b c 3 3 n) :
    ∃ (j : ℕ) (s d : G) (z : R),
      j ≤ 1 ∧ (j=1 ↔ (3:G) ∣ c) ∧ c=3^j*d ∧ a+b=3^((n-1)*j)*s ∧
      line a b=rho^j*z ∧ IsCoprime (3:G) z.norm ∧
      IsCoprime s z.norm ∧ IsCoprime z (star z) ∧ s*z.norm=d^n := by
  let _ : IsDomain R := domain
  let _ : IsPrincipalIdealRing R := principal
  have hn := h.hz
  have cab : IsCoprime (a+b) b := by simpa using h.ab.add_mul_left_left 1
  have ca : IsCoprime (a+b) a := by simpa [add_comm] using h.ab.symm.add_mul_left_left 1
  have eq : (a+b)*(line a b).norm=c^n := by rw [line_norm];linear_combination h.eqn
  by_cases dc : (3:G) ∣ c
  · obtain ⟨d,hd⟩ := dc
    have ds : (3:G) ∣ (a+b)^3 := by
      rw [show (a+b)^3=c^n+3*(a*b*(a+b)) by linear_combination h.eqn]
      exact dvd_add (dvd_pow (show (3:G) ∣ c from ⟨d,hd⟩) (by omega)) (dvd_mul_right _ _)
    obtain ⟨t,ht⟩ := prime3.dvd_of_dvd_pow ds
    have b3 : IsCoprime (3:G) b := cab.of_isCoprime_of_dvd_left ⟨t,ht⟩
    have bt : IsCoprime t b := cab.of_isCoprime_of_dvd_left ⟨3,by rw [ht,mul_comm]⟩
    let H := (factor t b).norm
    have c3 : IsCoprime (3:G) H := by
      rw [show H=b^2+3*(t^2-t*b) by unfold H;rw [factor_norm];ring]
      exact b3.pow_right.add_mul_left_right _
    have ct : IsCoprime t H := by
      rw [show H=b^2+t*(3*t-3*b) by unfold H;rw [factor_norm];ring]
      exact bt.pow_right.add_mul_left_right _
    have L : line a b=rho*factor t b := by
      rw [show rho=(⟨1,2⟩:R) by decide]
      ext1 <;> simp [line,factor] <;> first | ring1 | linear_combination ht
    have rel : t*H=3^(n-2)*d^n := by
      rw [ht,L,map_mul,show rho.norm=(3:G) by decide,hd,mul_pow,
        show (3:G)^n=3^2*3^(n-2) by rw [←pow_add,show 2+(n-2)=n by omega]] at eq
      apply mul_left_cancel₀ (pow_ne_zero 2 prime3.ne_zero)
      unfold H
      linear_combination eq
    obtain ⟨s,es⟩ := (c3.pow_left (m:=n-2)).dvd_of_dvd_mul_right
      (show (3:G)^(n-2) ∣ t*H from ⟨_,rel⟩)
    refine ⟨1,s,d,factor t b,by decide,iff_of_true rfl ⟨d,hd⟩,by simpa using hd,
      ?_,by rwa [pow_one],c3,ct.of_isCoprime_of_dvd_left ⟨_,es.trans (mul_comm ..)⟩,
      (factor_pair ct c3).1,?_⟩
    · rw [ht,es,mul_one,←mul_assoc,←pow_succ',show n-2+1=n-1 by omega]
    apply mul_left_cancel₀ (pow_ne_zero (n-2) prime3.ne_zero)
    rw [←mul_assoc,←es]
    exact rel
  have nc : ¬(3:G) ∣ (a+b)*(line a b).norm := by
    rw [eq]
    exact fun d => dc (prime3.dvd_of_dvd_pow d)
  have c3 : IsCoprime (3:G) (line a b).norm :=
    prime3.coprime_iff_not_dvd.mpr (fun d => nc (dvd_mul_of_dvd_right d _))
  have s3 : IsCoprime (a+b) (3:G) :=
    (prime3.coprime_iff_not_dvd.mpr (fun d => nc (dvd_mul_of_dvd_left d _))).symm
  have co : IsCoprime (a+b) (line a b).norm := by
    rw [line_norm,sub_eq_add_neg,add_comm ((a+b)^2),sq]
    exact ((s3.mul_right ca).mul_right cab).neg_right.add_mul_left_right _
  have cl : IsCoprime (line a b) (star (line a b)) := by
    have dvd : line a b ∣ ι (line a b).norm :=
      ⟨star (line a b),QuadraticAlgebra.algebraMap_norm_eq_mul_star _⟩
    have p := (co.symm.map ι).of_isCoprime_of_dvd_left dvd
    have e : ι (a+b)= -(line a b + star (line a b)) := by
      ext1 <;> simp [line,ι]
    apply isRelPrime_iff_isCoprime.mp
    intro d dz ds
    exact p.isUnit_of_dvd' dz (by rw [e];exact dvd_neg.mpr (dvd_add dz ds))
  exact ⟨0,a+b,c,line a b,by decide,iff_of_false (by decide) dc,by simp,by simp,
    by simp,c3,co,cl,eq⟩

#print axioms separate
end GB33.Cubic
