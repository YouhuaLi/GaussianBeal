import Q5Adjusted

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

open Model
def beta : Coef := ![2,-2,-4,0,1]
def branch : Bool → Coef
  | false => ![0,1,0,0,0]
  | true => beta

def shape (u v : Bool) :=
  Vec.mul (Vec.mul (translate (branch u)) (translate (branch v)))
    (Vec.pow (translate over3) 4)

set_option maxHeartbeats 8000000 in
theorem incompatible : ∀ u v : Bool, ∀ l : Labels, ∀ a : F,
    shape u v ≠ Vec.mul (code l) (Vec.scalar a) := by decide +kernel

namespace Model
variable (m : Model K) {x : 𝓞 K} {d : ℕ}

theorem bmod (h : Basic x) :
    ∃ l : Labels, ∃ a : F, out x=m.chart.eval (code l)*m.chart.f a := by
  obtain ⟨n,u,y,rfl⟩ := h
  obtain ⟨l,z,rfl⟩ := m.complete u
  obtain ⟨b,hb⟩ := m.scalar_fifth (z:𝓞 K)
  obtain ⟨a,ha⟩ := m.scalar_fifth y
  refine ⟨l,(n:F)*b*a,?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_mul,map_mul,ha,hb,m.units_mod,
      map_intCast,map_mul,map_mul,map_intCast]
  ring

theorem mod_pi4 : out m.pi4^5=1 := by
  rw [pi4,m.reduced,m.chart.five,show (translate over2).1^5=1 by decide +kernel,map_one]
theorem mod_pi9 : out m.pi9^5=1 := by
  rw [pi9,m.reduced,m.chart.five,show (translate over3).1^5=1 by decide +kernel,map_one]

theorem adjusted_mod (hn : d≠0) (n : mag x=9*d^5) :
    out (m.adjust x)=out x*out m.pi9^4 := by
  have a : 2*(mag x).factorization 2=5*(2*d.factorization 2) := by
    rw [n,Nat.factorization_mul (by decide : 9≠0) (pow_ne_zero _ hn),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣9),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    ring
  have b : 2*(mag x).factorization 3=5*(2*d.factorization 3)+4 := by
    rw [n,Nat.factorization_mul (by decide : 9≠0) (pow_ne_zero _ hn),Finsupp.add_apply,
      show Nat.factorization 9 3=2 from Nat.factorization_pow_self (n:=2) Nat.prime_three,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    ring
  rw [adjust,a,b,map_mul,map_mul,map_pow,map_pow,pow_add,pow_mul (out m.pi4),pow_mul (out m.pi9),m.mod_pi4,
    m.mod_pi9,one_pow,one_pow,one_mul,mul_one]

theorem obstruction (h : Away 30 x) (pr : ¬5∣mag x) (n : mag x=9*d^5)
    (u v : Bool) {a : F} (na : a≠0)
    (e : out x=m.chart.f a*out (value m.t (branch u))*out (value m.t (branch v))) :
    False := by
  have nd : d≠0 := by intro z;apply pr;rw [n,z];decide
  obtain ⟨l,b,w⟩ := m.bmod (m.adjusted h pr)
  rw [m.adjusted_mod nd n,e,pi9,m.reduced,m.reduced,m.reduced] at w
  apply incompatible u v l (b/a)
  apply m.chart.inj
  simp only [shape,m.chart.mul,m.chart.pow,m.chart.scalar]
  calc
    _ = (m.chart.f a*m.chart.eval (translate (branch u))*m.chart.eval (translate (branch v))*
        m.chart.eval (translate over3)^4)*m.chart.f (a⁻¹) := by
      have g : m.chart.f a*m.chart.f (a⁻¹)=1 := by rw [←map_mul,mul_inv_cancel₀ na,map_one]
      linear_combination -(m.chart.eval (translate (branch u))*m.chart.eval (translate (branch v))*
        m.chart.eval (translate over3)^4)*g
    _ = _ := by rw [w,div_eq_mul_inv,map_mul,mul_assoc]

end Model
end GB33.Quintic
