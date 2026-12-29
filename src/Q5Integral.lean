import Q5Strip

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

namespace Model
variable (m : Model K)
theorem descend (x : 𝓞 K) (p : ℕ) (hp : 0<p)
    (h : ∀ v, (p:𝓞 K)∣value m.t v → ∀ i, (p:ℤ)∣v i) (n : ℤ)
    (e : scaledVal m.t x (p*n)) : scaledVal m.t x n := by
  obtain ⟨v,e⟩ := e
  have g : (p:𝓞 K)∣value m.t v := by rw [e,Int.cast_mul,Int.cast_natCast,mul_assoc];exact dvd_mul_right ..
  choose c hc using h v g
  have q : v=(p:ℤ) • c := funext hc
  refine ⟨c,?_⟩
  rw [q,value_smul,Int.cast_mul,Int.cast_natCast,mul_assoc] at e
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne') e

theorem integral (x : 𝓞 K) : ∃ v, value m.t v=x := by
  have a := m.descend x 2 (by decide) (fun _ => m.strip (by decide) can2)
  have b := m.descend x 3 (by decide) (fun _ => m.strip (by decide) can3)
  have c := m.descend x 5 (by decide) (fun _ => m.strip5)
  have f := a 225000 (m.denominator x)
  have g := a 112500 f
  have h := a 56250 g
  have j := a 28125 h
  have l := b 9375 j
  have n := b 3125 l
  have p := c 625 n
  have q := c 125 p
  have r := c 25 q
  have s := c 5 r
  obtain ⟨v,hv⟩ := c 1 s
  exact ⟨v,by simpa using hv⟩

theorem coeff_inj {v w : Coef} (h : value m.t v=value m.t w) : v=w := by
  have e := congrArg (algebraMap (𝓞 K) K) h
  rw [value_map,value_map] at e
  funext i
  have u := congrArg (fun z => m.basis.repr z i) e
  change m.basis.repr (value (m.t:K) v) i=m.basis.repr (value (m.t:K) w) i at u
  rw [m.repr_eq,m.repr_eq] at u
  exact_mod_cast u
end Model
end GB33.Quintic
