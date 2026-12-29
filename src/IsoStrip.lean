import IsoExtract
import IsoUnits
import Mathlib.Algebra.Squarefree.Basic

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

abbrev J (m : G) := QuadraticAlgebra G m 1
abbrev put (m : G) : G →+* J m := algebraMap G (J m)
def disc (m : G) := 1+4*m
variable {m : G} {x w : J m} {s t r a : G}
def tr (x : J m) : G := 2*x.re+x.im
theorem trace_formula (x : J m) : tr x^2 - 4*x.norm=disc m * x.im^2 := by
  rw [tr,disc,QuadraticAlgebra.norm_def]
  ring

theorem sq_formula (x : J m) : x^2=put m (tr x)*x-put m x.norm := by
  rw [sq]
  ext1 <;> simp [put,tr,QuadraticAlgebra.norm_def] <;> ring

theorem primitive_norm (p : IsCoprime x.re x.im) : IsCoprime x.norm x.im := by
  rw [show x.norm=x.re^2+(x.re-m*x.im)*x.im by rw [QuadraticAlgebra.norm_def];ring]
  exact p.pow_left.add_mul_right_left _

/-- Remove the ramified part of a primitive norm. -/
theorem strip (sf : Squarefree (disc m)) (p : IsCoprime x.re x.im) :
    ∃ t r : G, t∣disc m ∧ x.norm=t*r ∧ IsCoprime r (disc m) ∧ put m t∣x^2 := by
  let t := EuclideanDomain.gcd x.norm (disc m)
  have tn : t∣x.norm := EuclideanDomain.gcd_dvd_left _ _
  have td : t∣disc m := EuclideanDomain.gcd_dvd_right _ _
  have tt : t∣tr x := by
    apply ((sf.squarefree_of_dvd td).dvd_pow_iff_dvd (by decide : 2≠0)).mp
    exact (dvd_sub_left (dvd_mul_of_dvd_right tn 4)).mp
      ((trace_formula x).symm ▸ dvd_mul_of_dvd_left td _)
  obtain ⟨r,h⟩ := tn
  refine ⟨t,r,td,h,?_,?_⟩
  · apply isRelPrime_iff_isCoprime.mp
    intro e er ed
    have en : e∣x.norm := by rw [h]; exact dvd_mul_of_dvd_right er _
    have et : e∣t := EuclideanDomain.dvd_gcd en ed
    have en2 : e^2∣x.norm := by rw [h,sq];exact mul_dvd_mul et er
    have l := dvd_sub (pow_dvd_pow_of_dvd (et.trans tt) 2) (dvd_mul_of_dvd_right en2 4)
    rw [trace_formula] at l
    apply sf e
    rw [←sq]
    exact ((primitive_norm p).of_isCoprime_of_dvd_left en).pow.dvd_of_dvd_mul_right l
  rw [sq_formula]
  exact dvd_sub (dvd_mul_of_dvd_left (map_dvd (put m) tt) _) (map_dvd (put m) ⟨_,h⟩)

theorem norm_stripped (ht : t≠0) (h : x.norm=t*r)
    (e : x^2=put m t*w) : w.norm=r^2 := by
  have a := congrArg QuadraticAlgebra.norm e
  rw [map_pow,map_mul,h,mul_pow,put,QuadraticAlgebra.norm_algebraMap] at a
  exact mul_left_cancel₀ (pow_ne_zero 2 ht) a.symm

theorem cp_stripped (p : IsCoprime x.re x.im) (h : IsCoprime r (disc m))
    (e : x^2=put m t*w) (v : w.norm=r^2) : IsCoprime w (star w) := by
  by_contra bad
  let I := Ideal.span ({w,star w} : Set (J m))
  have l : I≠⊤ := fun g => bad (Ideal.mem_span_pair.mp (I.eq_top_iff_one.mp g))
  obtain ⟨M,hm,le⟩ := I.exists_le_maximal l
  have mw : w∈M := le (Ideal.subset_span (by simp))
  have ms : star w∈M := le (Ideal.subset_span (by simp))
  have a : x∈M := hm.isPrime.mem_of_pow_mem 2 (by rw [e];exact M.mul_mem_left _ mw)
  have b : star x∈M := hm.isPrime.mem_of_pow_mem 2 (by
    rw [←star_pow,e,star_mul]; exact M.mul_mem_right _ ms)
  have k : put m (disc m)∈M := by
    obtain ⟨u,v,l⟩ := p
    let f : J m := ⟨-1,2⟩
    have q : put m x.im*f∈M := by
      rw [show put m x.im*f=x-star x by ext1 <;> simp [f,put]; ring]
      exact M.sub_mem a b
    have s : put m x.re*f∈M := by
      rw [show put m x.re*f=f*x-(QuadraticAlgebra.omega:J m)*(put m x.im*f) by
        ext1 <;> simp [put,f] <;> ring]
      exact M.sub_mem (M.mul_mem_left _ a) (M.mul_mem_left _ q)
    have g := M.add_mem (M.mul_mem_left (put m u) s) (M.mul_mem_left (put m v) q)
    rw [←mul_assoc,←mul_assoc,←add_mul,←map_mul,←map_mul,←map_add,l,map_one,one_mul] at g
    rw [show put m (disc m)=f*f by ext1 <;> simp [f,disc,put,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring]
    exact M.mul_mem_left _ g
  have u : put m r∈M := hm.isPrime.mem_of_pow_mem 2 (by
    rw [←map_pow,←v,put,QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact M.mul_mem_right _ mw)
  obtain ⟨j,l,g⟩ := h
  have z := M.add_mem (M.mul_mem_left (put m j) u) (M.mul_mem_left (put m l) k)
  rw [←map_mul,←map_mul,←map_add,g,map_one] at z
  exact hm.ne_top (M.eq_top_iff_one.mpr z)

end GB355.Isogeny
