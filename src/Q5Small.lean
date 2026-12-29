import Q5Support

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def mag (x : 𝓞 K) : ℕ := (Algebra.norm ℤ x).natAbs
omit [NumberField K] in
theorem mag_mul (x y : 𝓞 K) : mag (x*y)=mag x*mag y := by
  simp [mag,Int.natAbs_mul]
omit [NumberField K] in
theorem mag_pow (x : 𝓞 K) (n : ℕ) : mag (x^n)=mag x^n := by
  simp [mag,Int.natAbs_pow]
theorem mag_unit {x : 𝓞 K} : IsUnit x ↔ mag x=1 := by
  rw [←Ideal.span_singleton_eq_top,←Ideal.absNorm_eq_one_iff,Ideal.absNorm_span_singleton]
  rfl
theorem mag_ne {x : 𝓞 K} : mag x≠0 ↔ x≠0 := by
  simp [mag,Algebra.norm_eq_zero_iff]
theorem mag_value (m : Model K) (v : Coef) : mag (value m.t v)=(nm v).natAbs := by
  rw [mag,m.norm]

theorem irred_prime {x : 𝓞 K} (h : (mag x).Prime) : Irreducible x := by
  refine ⟨fun w => h.ne_one (mag_unit.mp w),?_⟩
  intro a b e
  rw [mag_unit,mag_unit]
  have q : mag x=mag a*mag b := e ▸ mag_mul a b
  obtain u|u := h.eq_one_or_self_of_dvd (mag a) ⟨mag b,q⟩
  · exact .inl u
  rw [u] at q
  exact .inr ((Nat.mul_left_cancel h.pos) ((Nat.mul_one _).trans q)).symm

namespace Model
variable (m : Model K)
theorem no_linear {p : ℕ} (hp : p.Prime) (v : Coef)
    (h : ∀ x : ZMod p, x^5-5*x^3+5*x-4=0 → value x v≠0)
    {a : 𝓞 K} (d : a∣value m.t v) : mag a≠p := by
  intro w
  let I := Ideal.span ({a} : Set (𝓞 K))
  have c : Nat.card (𝓞 K ⧸ I)=p := by
    rw [← Ideal.absNorm_eq_natCard I]
    rw [Ideal.absNorm_span_singleton]
    exact w
  let _ : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [c];exact hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 K ⧸ I)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (by rw [←Nat.card_eq_fintype_card,c])
  let f := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have r : (f m.t)^5-5*(f m.t)^3+5*f m.t-4=0 := by
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg f m.equation
  apply h (f m.t) r
  rw [←value_map]
  have hi : Ideal.Quotient.mk I (value m.t v)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr d)
  simp only [f,RingHom.comp_apply,hi,map_zero]

theorem square_irred {p : ℕ} (hp : p.Prime) (v : Coef)
    (h : ∀ x : ZMod p, x^5-5*x^3+5*x-4=0 → value x v≠0)
    (eq : (nm v).natAbs=p^2) : Irreducible (value m.t v) := by
  have E := (mag_value m v).trans eq
  constructor
  · intro H
    rw [mag_unit.mp H] at E
    have := hp.two_le
    nlinarith
  intro a b e
  have d := m.no_linear hp v h (a:=a) ⟨b,e⟩
  rw [e,mag_mul] at E
  obtain ⟨i,hi,t⟩ := (Nat.dvd_prime_pow hp).mp (show mag a∣p^2 from ⟨mag b,E.symm⟩)
  rw [mag_unit,mag_unit]
  interval_cases i
  · exact .inl t
  · exact (d (t.trans (pow_one _))).elim
  rw [t] at E
  exact .inr ((Nat.mul_left_cancel (pow_pos hp.pos 2)) (E.trans (Nat.mul_one _).symm))

def pi2 := value m.t (smallGen 2)
def pi3 := value m.t (smallGen 3)
def pi4 := value m.t over2
def pi5 := value m.t (smallGen 5)
def pi9 := value m.t over3
def u3 := value m.t ![-3,5,-2,-4,2]

theorem mag2 : mag m.pi2=2 := by rw [pi2,mag_value];decide +kernel
theorem mag3 : mag m.pi3=3 := by rw [pi3,mag_value];decide +kernel
theorem mag4 : mag m.pi4=4 := by rw [pi4,mag_value];decide +kernel
theorem mag5 : mag m.pi5=5 := by rw [pi5,mag_value];decide +kernel
theorem mag9 : mag m.pi9=9 := by rw [pi9,mag_value];decide +kernel

theorem pi2_irred : Irreducible m.pi2 := irred_prime (by rw [m.mag2];decide)
theorem pi3_irred : Irreducible m.pi3 := irred_prime (by rw [m.mag3];decide)
theorem pi4_irred : Irreducible m.pi4 :=
  m.square_irred Nat.prime_two over2 (by decide +kernel) (by decide +kernel)
theorem pi5_irred : Irreducible m.pi5 := irred_prime (by rw [m.mag5];decide)
theorem pi9_irred : Irreducible m.pi9 :=
  m.square_irred Nat.prime_three over3 (by decide +kernel) (by decide +kernel)

theorem p2_factor : m.pi2*m.pi4^2=2 := m.over_two
theorem p3_factor : m.pi3*m.pi9^2=3*m.u3 := by
  rw [pi3,pi9,m.over_three]
  simp [u3,value];ring
theorem u3_unit : IsUnit m.u3 := m.unit_of_norm unit2 (by decide +kernel)
end Model
end GB33.Quintic
