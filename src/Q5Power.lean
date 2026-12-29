import Q5Parity

noncomputable section
namespace GB33.Quintic
open Cyclo Cubic NumberField
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
variable {a b c u : G} {m j : ℕ} {v z : R}
variable {K : Type} [Field K] [NumberField K]

namespace Model
variable (m : Model K) {x y : 𝓞 K}

/-- The residual support is confined to the single prime of norm 2. -/
def OnePrime (x : 𝓞 K) :=
  ∃ n : ℕ, ∃ u : (𝓞 K)ˣ, ∃ y : 𝓞 K, x=m.pi2^n*(u:𝓞 K)*y^5

theorem supported_bad (h4 : ¬m.pi4∣x) (h3 : ¬3∣mag x) (h5 : ¬5∣mag x)
    {p : 𝓞 K} (pr : Prime p) (d : p∣x) (h : p∣30) : m.OnePrime p := by
  have adjust {r : 𝓞 K} (hr : Irreducible r) (a : p∣r) : r∣x :=
    (pr.irreducible.associated_of_dvd hr a).symm.dvd.trans d
  have reject {r : 𝓞 K} {b : ℕ} (hr : Irreducible r) (a : p∣r)
      (e : b∣mag r) (ne : ¬b∣mag x) : False := by
    obtain ⟨z,hz⟩ := adjust hr a
    apply ne
    rw [hz,mag_mul]
    exact dvd_mul_of_dvd_left e _
  rw [show (30:𝓞 K)=2*(3*5) by ring] at h
  rcases pr.dvd_or_dvd h with a|a
  · rw [←m.p2_factor] at a
    rcases pr.dvd_or_dvd a with b|b
    · obtain ⟨u,h⟩ := (pr.irreducible.associated_of_dvd m.pi2_irred b).symm
      exact ⟨1,u,1,by rw [pow_one,one_pow,mul_one,h]⟩
    exact (h4 (adjust m.pi4_irred (pr.dvd_of_dvd_pow b))).elim
  rcases pr.dvd_or_dvd a with a|a
  · have g := dvd_mul_of_dvd_left a m.u3
    rw [←m.p3_factor] at g
    rcases pr.dvd_or_dvd g with b|b
    · exact (reject m.pi3_irred b (by rw [m.mag3]) h3).elim
    exact (reject m.pi9_irred (pr.dvd_of_dvd_pow b) (by rw [m.mag9];decide) h3).elim
  have g := dvd_mul_of_dvd_left a (m.t^4+3*m.t^3+2*m.t^2+1)
  rw [←m.over_five] at g
  exact (reject m.pi5_irred (pr.dvd_of_dvd_pow g) (by rw [m.mag5]) h5).elim

theorem quarter_power (h : Diagonal v) :
    ∃ l : Labels, ∃ y : 𝓞 K, quarter m v=(m.units l:𝓞 K)*y^5 := by
  let _ := m.principal
  obtain ⟨a,h3,h5,d,hd⟩ := quarter_support m h
  have ne : mag (quarter m v)≠0 := by intro e;apply h3;rw [e];simp
  have single : m.OnePrime (quarter m v) := by
    refine multiplicative_test (by norm_num : (30:𝓞 K)≠0) (mag_ne.mp ne) a m.OnePrime
      ?_ ?_ ?_ (fun _ => m.supported_bad (m.quarter_odd h.1.toGood) h3 h5)
    · rintro _ ⟨u,rfl⟩
      exact ⟨0,u,1,by simp⟩
    · rintro _ _ ⟨n,u,x,rfl⟩ ⟨k,w,y,rfl⟩
      exact ⟨n+k,u*w,x*y,by rw [Units.val_mul,mul_pow,pow_add];ring⟩
    exact fun z _ => ⟨0,1,z,by simp⟩
  obtain ⟨n,u,z,hz⟩ := single
  have g : mag (quarter m v)=2^n*(mag z)^5 := by
    rw [hz,mag_mul,mag_mul,mag_pow,mag_pow,mag_unit.mp u.isUnit,m.mag2,mul_one]
  have nz : mag z≠0 := by
    intro e
    apply ne
    rw [g,e];simp
  have e := congrArg (fun t : ℕ => t.factorization 2) (g.symm.trans hd)
  simp only [Nat.factorization_mul (pow_ne_zero n (by decide : 2≠0)) (pow_ne_zero _ nz),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization_self] at e
  obtain ⟨k,hk⟩ := (show 5∣n by omega)
  obtain ⟨l,w,wu⟩ := m.complete u
  refine ⟨l,m.pi2^k*(w:𝓞 K)*z,?_⟩
  rw [hz,hk,wu,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,mul_pow,←pow_mul,Nat.mul_comm k 5]
  ring

end Model
end GB33.Quintic
