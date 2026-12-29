import Q5Discriminant

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def scaledVal {A : Type} [CommRing A] (t x : A) (k : ℤ) :=
  ∃ v : Coef, value t v=k*x

theorem value_sum {A : Type} [CommRing A] (t : A) (v : Coef) :
    value t v=∑ i : Fin 5, v i • t^i.val := by
  simp [Fin.sum_univ_succ,value,zsmul_eq_mul]
  ring

theorem value_smul {A : Type} [CommRing A] (t : A) (v : Coef) (k : ℤ) :
    value t (k • v)=k*value t v := by
  simp [value]
  ring

namespace Model
variable (m : Model K)
theorem denominator (x : 𝓞 K) : scaledVal m.t x 450000 := by
  let a := RingOfIntegers.basis K
  have h : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K))=5 := by
    rw [←finrank_eq_card_basis a,RingOfIntegers.rank,m.dim]
  let b := a.reindex (Fintype.equivFinOfCardEq h)
  let v : Fin 5 → 𝓞 K := fun i => m.t^i.val
  let P : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => b.repr (v j) i
  have eq : Matrix.vecMul b (P.map (algebraMap ℤ (𝓞 K)))=v := by
    funext j
    simpa [Matrix.vecMul,dotProduct,P,Algebra.smul_def,mul_comm] using b.sum_repr (v j)
  have e := Algebra.discr_of_matrix_vecMul b P
  rw [eq,NumberField.discr_eq_discr K b,show Algebra.discr ℤ v=450000 from m.discr_power] at e
  let w : Coef := b.repr x
  let c : Coef := P.adjugate.mulVec w
  have f : P.mulVec c=P.det • w := by
    rw [show c=P.adjugate.mulVec w from rfl,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  have z : value m.t c=(P.det:ℤ) • x := by
    rw [value_sum]
    apply b.repr.injective
    simp only [map_sum,map_smul]
    ext i
    have u := congrFun f i
    simpa [map_sum,map_smul,Matrix.mulVec,dotProduct,P,w,v,mul_comm,
      Finsupp.sum_apply] using u
  refine ⟨(P.det*NumberField.discr K) • c,?_⟩
  rw [value_smul,z,zsmul_eq_mul,e,Int.cast_mul,Int.cast_mul,Int.cast_pow]
  ring

end Model
end GB33.Quintic
