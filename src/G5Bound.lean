import G5Height
import G5Energy

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

theorem root_cap {γ : S} (b : 4*energy d≤35*52800000000000^2)
    (e : d=f*γ^5 ∨ d=ψ*γ^5) : energy γ≤1100000 := by
  have a : energy (γ^5)≤4*energy d := by
    rcases e with e|e
    · have g := submul (star f) d
      rw [e,←mul_assoc,show star f*f=inc 5 by decide,scale,show N 5=25 by decide,
        show energy (star f)=90 by decide,←e] at g
      norm_num at g
      linarith [energy_nonneg d]
    have g := submul φ d
    rw [e,←mul_assoc,inverse,one_mul,show energy φ=3 by decide,←e] at g
    linarith [energy_nonneg d]
  by_contra! bad
  have u := pow_le_pow_left₀ (by decide : (0:ℤ)≤1100000) bad.le 5
  linarith only [u,energy_root γ,a,b]

theorem forbid {γ : S} (h : Point j x y d) (b : 4*energy d≤35*52800000000000^2)
    (e : d=f*γ^5) : False := by
  obtain ⟨⟨t,ht⟩,nz⟩ := h.deep e
  have k : t≠0 := by intro a;apply nz;rw [ht,a,mul_zero]
  have n : N t≠0 := by simpa [N,GaussianInt.norm_eq_zero] using k
  have m := energy_as γ
  rw [ht,N_mul,N_pow,show N 5=25 by decide] at m
  have s := root_cap b (.inl e)
  norm_num at m
  omega

theorem only_unramified (h : Point j x y d) (b : 4*energy d≤35*52800000000000^2) :
    j=0 ∧ IsCoprime (5:G) x ∧ ∃ γ : S, d=ψ*γ^5 ∧ energy γ≤1040000 := by
  rcases h.classify with ⟨hj,g,γ,e⟩|⟨_,γ,e⟩
  · refine ⟨hj,cp_five g,γ,e,?_⟩
    have a := submul φ d
    rw [e,←mul_assoc,inverse,one_mul,show energy φ=3 by decide,←e] at a
    by_contra! bad
    have u := pow_le_pow_left₀ (by decide : (0:ℤ)≤1040000) bad.le 5
    linarith only [u,energy_root γ,a,b]
  exact (forbid h b e).elim

theorem last_form (narrow : ∃ j v, j≤1 ∧ Quintic.Narrow j (rho^j*v^5)) :
    ∃ x y d, Point 0 x y d ∧ IsCoprime (5:G) x ∧
      ∃ γ : S, d=ψ*γ^5 ∧ energy γ≤1040000 := by
  obtain ⟨j,v,g,n⟩ := narrow
  have k := point g n.toGood
  obtain ⟨rfl,t,z⟩ := only_unramified k (d_bound g n)
  exact ⟨_,_,_,k,t,z⟩
end GB33.Golden
