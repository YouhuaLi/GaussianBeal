import Q5Discriminant

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

/-- Explicit generators for the residue degree one primes in the
    Minkowski range. The default case has no degree one prime. -/
def smallGen : ℕ → Coef
  | 2  => ![-2,1,0,0,0]
  | 3  => ![-1,1,0,0,0]
  | 5  => ![1,1,0,0,0]
  | 7  => ![3,-2,-4,0,1]
  | 13 => ![3,0,-1,0,0]
  | 17 => ![-1,1,-1,-1,0]
  | 23 => ![1,-3,-1,1,0]
  | 31 => ![1,1,-3,-1,1]
  | 37 => ![-1,4,-4,-1,1]
  | 41 => ![1,-2,-1,1,0]
  | _  => ![0,0,0,0,0]

def over2 : Coef := ![1,-1,-1,0,0]
def over3 : Coef := ![-1,2,-3,-1,1]

theorem small_table (p : ℕ) (hp : p.Prime) (le : p≤42) :
    ∀ x : ZMod p, x^5-5*x^3+5*x-4=0 →
      value x (smallGen p)=0 ∧ (nm (smallGen p)).natAbs=p := by
  have list : ∀ i : Fin 43, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨
      i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨
      i.val=31 ∨ i.val=37 ∨ i.val=41 := by decide
  rcases list ⟨p,by omega⟩ hp with
    h|h|h|h|h|h|h|h|h|h|h|h|h <;> dsimp only at h <;> subst p <;> decide +kernel

namespace Model
variable (m : Model K) {P : Ideal (𝓞 K)}

theorem over_two : value m.t (smallGen 2)*(value m.t over2)^2=2 := by
  simp [value,smallGen,over2]
  linear_combination m.equation

theorem over_three : value m.t (smallGen 3)*(value m.t over3)^2=
    3*(2*m.t^4-4*m.t^3-2*m.t^2+5*m.t-3) := by
  simp [value,smallGen,over3]
  linear_combination (m.t^4-3*m.t^3+2*m.t^2-2)*m.equation

theorem over_five : (value m.t (smallGen 5))^5=
    5*(m.t^4+3*m.t^3+2*m.t^2+1) := by
  simp [value,smallGen]
  linear_combination m.equation

theorem principal_of (v : Coef) (mem : value m.t v ∈ P)
    (pos : 0<(nm v).natAbs) (le : (nm v).natAbs≤P.absNorm) :
    Submodule.IsPrincipal P := by
  obtain ⟨J,h⟩ := Ideal.dvd_iff_le.mpr (P.span_singleton_le_iff_mem.mpr mem)
  have id : (nm v).natAbs=P.absNorm*J.absNorm := by
    rw [←m.norm,←Ideal.absNorm_span_singleton,h,map_mul]
  have u : J.absNorm=1 := by
    have hP : 0<P.absNorm := pos.trans_le le
    rw [id] at le pos
    have e := (Nat.mul_le_mul_left_iff hP).mp (le.trans_eq (Nat.mul_one _).symm)
    by_contra! g
    rw [show J.absNorm=0 by omega,mul_zero] at pos
    omega
  rw [Ideal.absNorm_eq_one_iff.mp u,←Ideal.one_eq_top,mul_one] at h
  rw [←h]
  exact ⟨_,rfl⟩

include m in
theorem degree_one {p : ℕ} (hp : p.Prime) (le : p≤42) (n : P.absNorm=p) :
    Submodule.IsPrincipal P := by
  have c : Nat.card (𝓞 K ⧸ P)=p := by rwa [← Ideal.absNorm_eq_natCard]
  let _ : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [c];exact hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [←Nat.card_eq_fintype_card,c])
  let f := e.symm.toRingHom.comp (Ideal.Quotient.mk P)
  have h : (f m.t)^5-5*(f m.t)^3+5*f m.t-4=0 := by
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg f m.equation
  obtain ⟨a,b⟩ := small_table p hp le (f m.t) h
  apply m.principal_of (smallGen p) _ (by rw [b]; exact hp.pos) (by rw [b,n])
  rw [←Ideal.Quotient.eq_zero_iff_mem,←e.symm.injective.eq_iff,map_zero]
  change f (value m.t (smallGen p))=0
  rw [value_map,a]

include m in
theorem small_prime (hn : P≠⊥) (h : P.IsPrime) (lo : P.absNorm≤42) :
    Submodule.IsPrincipal P := by
  let _ : P.IsMaximal := h.isMaximal hn
  obtain ⟨p,n,hn,hp,pr,e⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  by_cases one : n=1
  · rw [one,pow_one] at e
    exact m.degree_one pr (by omega) e
  have b : p^2≤P.absNorm := e ▸ Nat.pow_le_pow_right pr.pos (show 2≤n by omega)
  have l : p≤6 := by nlinarith
  have cases : ∀ i : Fin 7, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide
  rcases cases ⟨p,by omega⟩ pr with a|a|a <;> dsimp only at a <;> subst p <;> norm_num at hp b
  · rw [←m.over_two] at hp
    rcases h.mem_or_mem hp with d|d
    · exact m.principal_of _ d (by decide +kernel)
        (le_trans (by decide +kernel : (nm (smallGen 2)).natAbs≤4) b)
    exact m.principal_of _ (h.mem_of_pow_mem _ d) (by decide +kernel)
        (le_trans (by decide +kernel : (nm over2).natAbs≤4) b)
  · have k := P.mul_mem_right (2*m.t^4-4*m.t^3-2*m.t^2+5*m.t-3) hp
    rw [←m.over_three] at k
    rcases h.mem_or_mem k with d|d
    · exact m.principal_of _ d (by decide +kernel)
        (le_trans (by decide +kernel : (nm (smallGen 3)).natAbs≤9) b)
    exact m.principal_of _ (h.mem_of_pow_mem _ d) (by decide +kernel)
        (le_trans (by decide +kernel : (nm over3).natAbs≤9) b)
  have k := P.mul_mem_right (m.t^4+3*m.t^3+2*m.t^2+1) hp
  rw [←m.over_five] at k
  exact m.principal_of _ (h.mem_of_pow_mem _ k) (by decide +kernel)
    (le_trans (by decide +kernel : (nm (smallGen 5)).natAbs≤25) b)

include m in
theorem principal : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I h l
  exact m.small_prime (nonZeroDivisors.coe_ne_zero I) h ((Nat.le_floor l).trans m.minkowski)

end Model
end GB33.Quintic
