import G5Table

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

open scoped Quintic
open Quintic (L F red view)
namespace Point
variable (h : Point j x y d)
include h

theorem local_form (b : Bool) :
    ∃ r, allowed b d r ∧ (r=false → j=0 ∧ view b x≠0) ∧ (r=true → view b x=0) := by
  by_cases n : view b x=0
  · refine ⟨true,?_,by simp,fun _ => n⟩
    change Quintic.proj b (proj d)=0 ∧ view b d.im≠0
    constructor
    · rw [h.H,map_mul,map_pow]
      have e := (by decide +kernel : ∀ a : L, red a=0 → a^2=0) (Quintic.proj b x) n
      rw [e,mul_zero]
    rw [h.B,map_mul,map_pow]
    apply mul_ne_zero _ (pow_ne_zero _ (h.nonzero b))
    by_cases e : j=0 <;> simp [side,e,map_ofNat]
    decide
  obtain ⟨a,e⟩ := (h.projected b).resolve_left n
  refine ⟨false,?_,fun _ => ⟨a,n⟩,by simp⟩
  change view b (proj d)≠0 ∧ view b d.im= -3*view b (proj d)
  rw [h.H,h.B,show coef j=1 by rw [a];rfl,show side j= -3 by rw [a];rfl,
    map_mul,map_mul,map_pow,map_pow,map_one,map_neg,map_ofNat,one_mul,←e]
  exact ⟨pow_ne_zero _ n,rfl⟩

theorem classify :
    (j=0 ∧ (∀ b, view b x≠0) ∧ ∃ γ : S, d=ψ*γ^5) ∨
    ((∀ b, view b x=0) ∧ ∃ γ : S, d=f*γ^5) := by
  obtain ⟨a,b,k,z,g,w⟩ := h.extract
  obtain ⟨r,ar,u,t⟩ := h.local_form true
  obtain ⟨s,as',v,q⟩ := h.local_form false
  rw [w] at ar as'
  rcases table a b ⟨k,g⟩ r s (allowed_factor ar) (allowed_factor as') with
    ⟨rfl,rfl,p,rfl,rfl⟩|⟨rfl,rfl,p,rfl,rfl⟩
  · change k=4 at p
    subst k
    refine .inl ⟨(u rfl).1,?_,φ*z,?_⟩
    · intro i;cases i
      · exact (v rfl).2
      exact (u rfl).2
    rw [mul_pow,←mul_assoc,show ψ*φ^5=unitRep false false 4 by decide,w]
  change k=2 at p
  subst k
  refine .inr ⟨?_,z,?_⟩
  · intro i;cases i
    · exact q rfl
    exact t rfl
  rw [w,show unitRep true true 2=f by decide]

end Point
end GB33.Golden
