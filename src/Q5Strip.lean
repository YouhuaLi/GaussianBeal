import Q5Denominator
import Q5Units

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def digits {p : ℕ} (a b c d e : Fin p) : Coef :=
  ![(a.val:ℤ),b.val,c.val,d.val,e.val]

def CanStrip (p : ℕ) := ∀ a b c d e : Fin p,
  (p:ℤ)^5∣nm (digits a b c d e) →
  (p:ℤ)^5∣nm (digits a b c d e + ![(p:ℤ),0,0,0,0]) →
  a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0 ∧ e.val=0
set_option maxHeartbeats 10000000 in
theorem can2 : CanStrip 2 := by unfold CanStrip;decide +kernel
set_option maxHeartbeats 22000000 in
theorem can3 : CanStrip 3 := by unfold CanStrip;decide +kernel

theorem value_add {A : Type} [CommRing A] (t : A) (v w : Coef) :
    value t (v+w)=value t v+value t w := by simp [value];ring

namespace Model
variable (m : Model K) {v : Coef}
theorem test {p : ℕ} (d : (p:𝓞 K)∣value m.t v) : (p:ℤ)^5∣nm v := by
  have a := map_dvd (Algebra.norm ℤ (S:=𝓞 K)) d
  rw [Algebra.norm_natCast,RingOfIntegers.rank,m.dim,m.norm] at a
  exact a

theorem strip {p : ℕ} (pos : 0<p) (g : CanStrip p)
    (d : (p:𝓞 K)∣value m.t v) : ∀ i, (p:ℤ)∣v i := by
  let r : Fin 5 → Fin p := fun i =>
    ⟨(v i%p).toNat,by
      have t := Int.emod_lt_of_pos (v i) (show (0:ℤ)<p by exact_mod_cast pos)
      omega⟩
  let s := digits (r 0) (r 1) (r 2) (r 3) (r 4)
  let q : Coef := fun i => v i/p
  have z (i) : (r i).val=(v i%p).toNat := rfl
  have re (i) : ((r i).val:ℤ)=v i%p := by
    rw [z,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have eq : s+(p:ℤ) • q=v := by
    funext i
    have e : s i=(r i).val := by fin_cases i <;> rfl
    rw [Pi.add_apply,e,re,Pi.smul_apply,smul_eq_mul]
    exact Int.emod_add_mul_ediv _ _
  have h : (p:𝓞 K)∣value m.t s := by
    rw [←eq,value_add,value_smul,Int.cast_natCast] at d
    simpa using dvd_sub d (dvd_mul_right (p:𝓞 K) (value m.t q))
  have h' : (p:𝓞 K)∣value m.t (s+![(p:ℤ),0,0,0,0]) := by
    rw [value_add]
    exact dvd_add h (by simp [value])
  obtain ⟨a,b,c,e,f⟩ := g _ _ _ _ _ (m.test h) (m.test h')
  intro i
  apply Int.dvd_of_emod_eq_zero
  rw [←re]
  fin_cases i <;> simp [a,b,c,e,f]

theorem strip5 (d : (5:𝓞 K)∣value m.t v) : ∀ i, (5:ℤ)∣v i := by
  have e := (zero_mod _).mpr d
  rw [m.reduced,←map_zero m.chart.f,←m.chart.scalar] at e
  have a := m.chart.inj e
  simp only [translate,Vec.scalar,Prod.mk.injEq] at a
  push_cast at a
  obtain ⟨a,b,c,d,e⟩ := a
  simp only [e,mul_zero,sub_zero,add_zero] at d c b a
  simp only [d,mul_zero,sub_zero,add_zero] at c b a
  simp only [c,mul_zero,sub_zero,add_zero] at b a
  simp only [b,sub_zero] at a
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  fin_cases i <;> assumption

end Model
end GB33.Quintic
