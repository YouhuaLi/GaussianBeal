import Q5RootBound

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic NumberField
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {v z : R}
variable {K : Type} [Field K] [NumberField K]

def InBox (w : Coef) : Prop := ∀ i, |w i|≤limit i

namespace Model
variable (m : Model K)

include m in
theorem trace_cap (x : 𝓞 K) (d : ℤ)
    (h : ∀ f : (𝓞 K) →+* ℂ, ‖f x‖ ≤ 6*(d:ℝ)) :
    |Algebra.trace ℤ (𝓞 K) x|≤30*d := by
  classical
  have z : ((Algebra.trace ℤ (𝓞 K) x:ℤ):ℂ)=∑ f : K →ₐ[ℚ] ℂ, f (x:K) := by
    rw [←trace_eq_sum_embeddings,←Algebra.coe_trace_int,map_intCast]
  have v : ‖((Algebra.trace ℤ (𝓞 K) x:ℤ):ℂ)‖≤30*(d:ℝ) := by
    rw [z]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : K →ₐ[ℚ] ℂ, 6*(d:ℝ) :=
        Finset.sum_le_sum (fun f _ => h (f.toRingHom.comp (algebraMap (𝓞 K) K)))
      _ = 30*(d:ℝ) := by
        rw [Finset.sum_const,Finset.card_univ,AlgHom.card,m.dim,nsmul_eq_mul]
        norm_num
        ring
  rw [Complex.norm_intCast] at v
  exact_mod_cast v

theorem boxed {w : Coef} (h : Diagonal v)
    (e : quarter m v=value m.t phase*value m.t (rebuild w)^5) : InBox w := by
  intro i
  have a := m.trace_cap _ _ (fun f => m.dual_bound f i h e)
  rw [m.dual_trace,abs_mul,show |(30:ℤ)|=30 by decide] at a
  linarith

end Model
def output (w : Coef) := times phase (fifth (rebuild w))
theorem in_box (h : Diagonal v) :
    ∃ w, InBox w ∧ output w=param (lengthQ v) (area v) (lengthB v) := by
  apply realize
  intro K _ _ m
  obtain ⟨x,hx⟩ := m.rigid h
  obtain ⟨w,rfl⟩ := m.reduced_coords x
  refine ⟨w,m.boxed h hx,m.coeff_inj ?_⟩
  rw [output,m.times_eq,m.fifth_eq,←hx];rfl
end GB33.Quintic
