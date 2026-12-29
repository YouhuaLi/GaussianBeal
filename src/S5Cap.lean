import S5Height
import S5Numeric
import S5Factor
import Q5Normal
import FifthSpectralBoundPart01

namespace GB33.Quintic
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Cubes335
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2000

theorem bound335 {a b c : G} (w : Solution a b c 3 3 5) (j : ℕ) (hj : j≤1)
    (jc : j=1 ↔ (3:G)∣c) :
    N (a^2-a*b+b^2)<9^j*2^431 ∧ N (a+b)^2<9^j*2^431 := by
  obtain ⟨d,e,k,hk,hd,he,hde,hd0,he0,he2,hk3⟩ :=
    Cubes335.factor (by decide : Nat.Prime 5) le_rfl w.ha w.hb w.hc w.ab w.ac w.bc w.eqn
  let s : Cubes335.Data :=
    ⟨a,b,d,e,k,5,rfl,hk,hd,he,hde,hd0,he0,he2,hk3⟩
  have hg := global_of_spectral @Spectral.inequality localBridge
  have huge := s.max_height hg Fiber.valid337AuxFive
  have u := (le_max_left (s.level true) (s.level false)).trans_lt huge
  have v := (le_max_right (s.level true) (s.level false)).trans_lt huge
  change log (N (d^5) : ℝ)/2 - (k:ℝ)*(3*(log 3/2)) < 431/4*log 2 at u
  change log (N (e^5) : ℝ)/4 < 431/4*log 2 at v
  have kn : k≤j := by
    by_cases h : k=1
    · have pr : Prime (3:G) := by
        letI : Fact (Nat.Prime 3) := ⟨by decide⟩
        simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
      have eq : d^5*e^5=c^5 := by rw [←hd,←w.eqn];linear_combination -(a+b)*he
      have g : (3:G)∣c^5 := eq ▸ dvd_mul_of_dvd_left (dvd_pow (hk3 h) (by decide : 5≠0)) _
      exact le_of_eq (h.trans (jc.mpr (pr.dvd_of_dvd_pow g)).symm)
    omega
  have newb : N (e^5) < 2^431 := by
    have hn : 0 < N (e^5) := by simpa [N,GaussianInt.norm_eq_zero,Nat.pos_iff_ne_zero] using pow_ne_zero 5 he0
    have l : log (N (e^5) : ℝ) < log ((2:ℝ)^431) := by
      rw [log_pow];push_cast;linarith
    exact_mod_cast (log_lt_log_iff (by exact_mod_cast hn) (by positivity)).mp l
  have nh : a+b≠0 := right_ne_zero_of_mul (hd ▸ pow_ne_zero 5 hd0 : (3:G)^k*(a+b)≠0)
  have hn : 0 < N (a+b) := by simpa [N,GaussianInt.norm_eq_zero,Nat.pos_iff_ne_zero] using nh
  rw [←hd,N_mul,N_pow,show N 3=9 by decide,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_pow,
      show (9:ℝ)=3^2 by norm_num,log_pow] at u
  have d0 : N (a+b)^2<9^k*2^431 := by
    have h : log ((N (a+b):ℝ)^2) < log ((9:ℝ)^k * 2^431) := by
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
        show (9:ℝ)=3^2 by norm_num,log_pow]
      push_cast at u ⊢
      linarith
    exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp h
  have v0 : 9^k*2^431 ≤ 9^j*2^431 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) kn)
  rw [he,N_mul,N_pow,show N 3=9 by decide]
  exact ⟨lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left newb (by positivity)) v0,d0.trans_le v0⟩

theorem cap335 {a b c : G} (w : Solution a b c 3 3 5) : Cap a b c := by
  intro j hj jc
  have t := bound335 w j hj jc
  have s := Nat.mul_le_mul_left (9^j) (show 2^431≤2^433 by decide)
  exact ⟨t.1.trans_le s,t.2.trans_le s⟩

#print axioms bound335
#print axioms cap335
end GB33.Quintic
