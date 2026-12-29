import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import B33Core
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

noncomputable section
namespace GB33.Quintic
open Polynomial NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
/-- The real subfield generator is u+1/u, where u^5=2+√3. -/
def poly : ℤ[X] := X^5-5*X^3+5*X-4
def shift : ℤ[X] := X^5-5*X^4+5*X^3+5*X^2-5*X-5

theorem shift_deg : shift.natDegree=5 := by unfold shift;compute_degree!
theorem shift_monic : shift.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 5 shift_deg.le
  unfold shift;compute_degree!
theorem poly_deg : poly.natDegree=5 := by unfold poly;compute_degree!
theorem poly_monic : poly.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 5 poly_deg.le
  unfold poly;compute_degree!

theorem shift_irred : Irreducible shift := by
  have h : Prime (5:ℤ) := by norm_num;decide
  have hz : shift.degree=5 := by
    rw [degree_eq_natDegree shift_monic.ne_zero,shift_deg];rfl
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime h.ne_zero).mpr h) _ _ _ _ shift_monic.isPrimitive
  · rw [shift_monic,Ideal.mem_span_singleton];decide
  · intro n hn
    rw [hz] at hn
    have b : n<5 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shift,coeff_add,coeff_sub,coeff_X_pow,coeff_X]
  · rw [hz];decide
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  norm_num [shift]

theorem poly_irred : Irreducible poly := by
  apply (MulEquiv.irreducible_iff (algEquivAevalXAddC (-1:ℤ))).mp
  rw [show algEquivAevalXAddC (-1:ℤ) poly=shift by
    simp [poly,shift,algEquivAevalXAddC_apply,map_ofNat];ring]
  exact shift_irred

structure Model (K : Type) [Field K] [NumberField K] where
  t : 𝓞 K
  equation : t^5-5*t^3+5*t-4=0
  basis : Basis (Fin 5) ℚ K
  entries : ∀ i : Fin 5, basis i=(t : K)^i.val

theorem realize {P : Prop} (h : ∀ (K : Type) [Field K] [NumberField K], Model K → P) : P := by
  let f := poly.map (algebraMap ℤ ℚ)
  have irr : Irreducible f :=
    (poly_monic.irreducible_iff_irreducible_map_fraction_map).mp poly_irred
  let _ : Fact (Irreducible f) := ⟨irr⟩
  let K := AdjoinRoot f
  let B := AdjoinRoot.powerBasis irr.ne_zero
  let _ : NumberField K := by
    let _ : FiniteDimensional ℚ K := Module.Finite.of_basis B.basis
    exact NumberField.mk
  let x : K := AdjoinRoot.root f
  have fx : aeval x f=0 := by
    exact (AdjoinRoot.aeval_eq (f:=f) f).trans AdjoinRoot.mk_self
  have ex : x^5-5*x^3+5*x-4=0 := by simpa [f,poly,map_ofNat] using fx
  have ix : IsIntegral ℤ x := ⟨poly,poly_monic,by simpa [poly,map_ofNat] using ex⟩
  let t : 𝓞 K := ⟨x,ix⟩
  have he : B.dim=5 :=
    (AdjoinRoot.powerBasis_dim irr.ne_zero).trans
      ((natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) poly).trans poly_deg)
  refine h K ⟨t,?_,B.basis.reindex (finCongr he),?_⟩
  · apply Subtype.ext
    change ((t^5-5*t^3+5*t-4 : 𝓞 K) : K)=(↑(0 : 𝓞 K):K)
    push_cast
    exact ex
  intro i
  rw [Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

end GB33.Quintic
