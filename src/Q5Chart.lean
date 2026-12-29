import Q5Residue

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

abbrev Mod (K : Type) [Field K] [NumberField K] :=
  𝓞 K ⧸ (Ideal.span ({5} : Set (𝓞 K)))
abbrev out : 𝓞 K →+* Mod K := Ideal.Quotient.mk _

theorem zero_mod (x : 𝓞 K) : out x=0 ↔ (5:𝓞 K)∣x := by
  rw [out,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem five_zero : (5:Mod K)=0 := by
  rw [←map_ofNat (out (K:=K)),zero_mod]

namespace Model
variable (m : Model K)

theorem unit_of_norm (v : Coef) (h : (nm v).natAbs=1) : IsUnit (value m.t v) := by
  rw [←Ideal.span_singleton_eq_top,←Ideal.absNorm_eq_one_iff,Ideal.absNorm_span_singleton,m.norm,h]

theorem top_ne : (out (value m.t (smallGen 5)))^4≠0 := by
  intro h
  rw [←map_pow,zero_mod] at h
  have s := map_dvd (Algebra.norm ℤ (S:=𝓞 K)) h
  rw [map_pow,m.norm,show nm (smallGen 5)=5 by decide +kernel] at s
  have n : Algebra.norm ℤ (5:𝓞 K)=(5:ℤ)^5 := by
    simpa only [RingOfIntegers.rank,m.dim,Nat.cast_ofNat] using
      (Algebra.norm_natCast (R:=ℤ) (S:=𝓞 K) 5)
  rw [n] at s
  exact (by decide : ¬(5:ℤ)^5∣5^4) s

include m in
theorem card_mod : Nat.card (Mod K)=5^5 := by
  rw [show Nat.card (Mod K)=Ideal.absNorm (Ideal.span ({5} : Set (𝓞 K))) from
    (Ideal.absNorm_eq_natCard _).symm]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,m.dim] using
    (Ideal.absNorm_span_natCast (S:=𝓞 K) 5)

def chart : Chart (Mod K) :=
  let _ : Nontrivial (Mod K) := ⟨_,_,m.top_ne⟩
  let _ : CharP (Mod K) 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
    (by simpa only [Nat.cast_ofNat] using five_zero (K:=K))
  ⟨ZMod.castHom (by decide : 5∣5) (Mod K),out (value m.t (smallGen 5)), by
    rw [←map_pow,m.over_five,map_mul,map_ofNat,five_zero,zero_mul],m.top_ne⟩

theorem t_param : out m.t=m.chart.e-1 := by
  have k : value m.t (smallGen 5)=1+m.t := by simp [value,smallGen]
  change out m.t=out (value m.t (smallGen 5))-1
  rw [k,map_add,map_one,add_sub_cancel_left]

theorem eval_surj : Function.Surjective m.chart.eval := by
  classical
  let _ : Finite (Mod K) := Nat.finite_of_card_ne_zero (by rw [m.card_mod];decide)
  let _ := Fintype.ofFinite (Mod K)
  have c : Fintype.card Vec=Fintype.card (Mod K) := by
    rw [←Nat.card_eq_fintype_card (α:=Mod K),m.card_mod]
    simp [Vec,F]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨m.chart.inj,c⟩).2

theorem scalar_fifth (x : 𝓞 K) : ∃ a : F, out (x^5)=m.chart.f a := by
  obtain ⟨j,h⟩ := m.eval_surj (out x)
  exact ⟨j.1^5, by rw [map_pow,←h,m.chart.five]⟩

end Model
end GB33.Quintic
