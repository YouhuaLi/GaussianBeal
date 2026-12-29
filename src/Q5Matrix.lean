import Q5Field

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

abbrev Coef := Fin 5 → ℤ
def value {A : Type} [CommRing A] (t : A) (v : Coef) : A :=
  v 0 + (v 1:A)*t + (v 2:A)*t^2 + (v 3:A)*t^3 + (v 4:A)*t^4
def shiftT (v : Coef) : Coef :=
  ![4*v 4, v 0-5*v 4,v 1,v 2+5*v 4,v 3]
def matrix (v : Coef) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => (shiftT^[j.val]) v i

theorem value_map {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : A) (v : Coef) :
    g (value x v)=value (g x) v := by simp [value]

namespace Model
variable (m : Model K)
include m in
theorem dim : finrank ℚ K=5 := by
  simpa using finrank_eq_card_basis m.basis

theorem shift_eq (v : Coef) : value m.t (shiftT v)=value m.t v*m.t := by
  simp [value,shiftT]
  linear_combination -(v 4 : 𝓞 K)*m.equation

theorem shift_pow (v : Coef) (n : ℕ) : value m.t ((shiftT^[n]) v)=value m.t v*m.t^n := by
  induction n with
  | zero => simp
  | succ n h => rw [Function.iterate_succ_apply',m.shift_eq,h,pow_succ,mul_assoc]

theorem repr_eq (v : Coef) (i : Fin 5) : m.basis.repr (value (m.t:K) v) i=(v i:ℚ) := by
  have val : value (m.t:K) v = ∑ j : Fin 5, (v j:ℚ) • m.basis j := by
    simp [m.entries,Algebra.smul_def,value,Fin.sum_univ_succ]
    ring
  rw [val]
  simp [map_sum,Basis.repr_self,Finsupp.single_apply]

theorem mat_eq (v : Coef) :
    Algebra.leftMulMatrix m.basis ((value m.t v : 𝓞 K) : K)=(matrix v).map (Int.castRingHom ℚ) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,m.entries]
  have h : ((value m.t v : 𝓞 K):K)*(m.t:K)^j.val=value (m.t:K) ((shiftT^[j.val]) v) := by
    rw [←value_map (algebraMap (𝓞 K) K) m.t ((shiftT^[j.val]) v),m.shift_pow,map_mul,map_pow]
  rw [h,m.repr_eq];rfl

theorem norm_eq (v : Coef) :
    Algebra.norm ℤ (value m.t v)=(matrix v).det := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,Algebra.norm_eq_matrix_det m.basis,m.mat_eq]
  exact (RingHom.map_det (Int.castRingHom ℚ) (matrix v)).symm

theorem trace_eq (v : Coef) :
    Algebra.trace ℤ (𝓞 K) (value m.t v)=(matrix v).trace := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_trace_int,Algebra.trace_eq_matrix_trace m.basis,m.mat_eq,←AddMonoidHom.map_trace]
  rfl

end Model

end GB33.Quintic
