import GBReduction
import Mathlib.NumberTheory.FLT.Four
namespace GaussianBeal.Quartic
open Spectral
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {x y u v D : ℤ}

private theorem real_case (hx : x ≠ 0) (hd : D ≠ 0) (h : u^2-v^2 = x^4+D^4)
    (i : 2*u*v = 0) : False := by
  rcases mul_eq_zero.mp i with e|e
  · have z : u = 0 := (mul_eq_zero.mp e).resolve_left (by decide)
    rw [z] at h
    nlinarith [sq_nonneg v,show 0 < x^4 by positivity,show 0 ≤ D^4 by positivity]
  rw [e,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  exact not_fermat_42 hx hd h.symm

private theorem third (x y n m q L K D : ℤ) (hy : y ≠ 0) (hd : D ≠ 0)
    (hl : L ≠ 0) (l : L = 2*y*m) (k : K = m^2+2*y*q+2*x*L)
    (e : 2*m*q = n*L-2*x*K) (f : q^2-y^2*D^4 = n*K) :
    K = 0 := by
  by_contra hk
  have val : (y*K^2-m*K*L+q*L^2)^2 - y^2*(K^4+D^4*L^4) = 0 := by
    linear_combination K^3*L*l - K^2*L^2*k - K*L^3*e + L^4*f
  apply not_fermat_42 (mul_ne_zero hy hk) (mul_ne_zero (mul_ne_zero hy hd) hl)
    (c:=y*(y*K^2-m*K*L+q*L^2))
  linear_combination -y^2*val

private theorem norm_eq (hn : x^2+y^2 ≠ 0) (hd : D ≠ 0)
    (R : u^2-v^2 = x^4-6*x^2*y^2+y^4+D^4)
    (I : 2*u*v = 4*x*y*(x^2-y^2)) : x^2+y^2 = D^2 := by
  by_cases hx : x = 0
  · subst x
    exact (real_case (show y ≠ 0 from fun e => hn (by rw [e]; decide)) hd
      (by simpa using R) (by simpa using I)).elim
  by_cases hy : y = 0
  · subst y
    exact (real_case hx hd (by simpa using R) (by simpa using I)).elim
  let n := x^2+y^2
  let m := v-2*x*y
  let q := y*u-x*v+y*n
  let L := 2*y*m
  let K := m^2+2*y*q+2*x*L
  have hm : m ≠ 0 := by
    intro bad
    have z : v = 2*x*y := sub_eq_zero.mp bad
    rw [z] at R I
    have t : u = x^2-y^2 := by
      apply mul_left_cancel₀ (show 4*x*y ≠ 0 by exact mul_ne_zero (mul_ne_zero (by decide) hx) hy)
      linear_combination I
    rw [t] at R
    exact (pow_ne_zero 4 hd) (by linear_combination -R)
  have hl : L ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hy) hm
  have e : 2*m*q = n*L-2*x*K := by
    unfold K L q m n
    linear_combination y*I
  have f : q^2-y^2*D^4 = n*K := by
    unfold K L q m n
    linear_combination y^2*R - x*y*I
  have hk := third x y n m q L K D hy hd hl rfl rfl e f
  rw [hk] at e f
  have hq : q = y*n := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hm)
    unfold L at e
    linear_combination e
  rw [hq] at f
  have h : (n-D^2)*(n+D^2) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hy)
    linear_combination f
  have pos : 0 < n+D^2 := by unfold n; positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right pos.ne')

theorem equal_norms (a b w : G) (ha : a ≠ 0) (hb : b ≠ 0)
    (eq : a^4+b^4=w^2) : N a = N b := by
  let d : G := ⟨b.re,-b.im⟩
  let D : ℤ := N b
  have bd : b*d = (⟨D,0⟩ : G) := by
    ext <;> simp [d,D,N_cast] <;> ring
  let X := a*d
  let W := w*d^2
  have id : W^2 = X^4 + (⟨D,0⟩ : G)^4 := by
    unfold W X
    rw [← bd,mul_pow,← eq]
    ring
  have nd : N d = N b := by
    have h : (N d : ℤ) = N b := by rw [N_cast,N_cast]; simp [d]
    exact_mod_cast h
  have nx : X.re^2+X.im^2 ≠ 0 := by
    rw [← N_cast,show N X = N a*N b by rw [show X=a*d from rfl,N_mul,nd]]
    exact_mod_cast mul_ne_zero (norm_ne ha) (norm_ne hb)
  have hd : D ≠ 0 := by unfold D; exact_mod_cast norm_ne hb
  have re := congrArg Zsqrtd.re id
  have im := congrArg Zsqrtd.im id
  simp only [show ∀ z : G, z^4=(z*z)*(z*z) from fun z => by ring,pow_two,
    Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul] at re im
  have eqn := norm_eq (u:=W.re) (v:=W.im) nx hd (by linear_combination re)
    (by linear_combination im)
  rw [← N_cast,show N X = N a*N b by rw [show X=a*d from rfl,N_mul,nd]] at eqn
  have e : N a * N b = N b * N b := by unfold D at eqn; rw [pow_two] at eqn; exact_mod_cast eqn
  exact mul_right_cancel₀ (norm_ne hb) e


private theorem odd_fourth {a b : G} (ha : N a % 2 = 1) (hb : N b % 2 = 1)
    (d : ram^3 ∣ a^4+b^4) : False := by
  have ev {v w : G} (h : N v % 2 = 1) (g : N w % 2 = 1) :
      ram ∣ v+w := even_ram (by rw [parity_add]; omega)
  have odd {v : G} (h : N v % 2 = 1) (n : ℕ) : N (v^n) % 2 = 1 := by
    rw [N_pow,Nat.pow_mod,h,one_pow]
    decide
  have diff : ram^3 ∣ a^4-b^4 := by
    rw [show a^4-b^4=(a+b)*(a+ -b)*(a^2+b^2) by ring,show ram^3=ram*ram*ram by ring]
    exact mul_dvd_mul (mul_dvd_mul (ev ha hb) (ev ha (by rwa [N_neg])))
      (ev (odd ha 2) (odd hb 2))
  have big : ram^3 ∣ 2*a^4 := by
    rw [show (2:G)*a^4=(a^4+b^4)+(a^4-b^4) by ring]
    exact dvd_add d diff
  obtain ⟨v,hv⟩ := big
  have h := congrArg N hv
  rw [N_mul,N_mul,N_pow ram,show N ram=2 by decide,show N (2:G)=4 by decide] at h
  have := odd ha 4
  omega

theorem no_444 {a b c : G} : ¬ Counterexample a b c 4 4 4 := by
  intro ex
  have sol := counterexample_iff.mp ex
  have nn := equal_norms a b (c^2) ex.1.1 ex.2.1.1 (by rw [← pow_mul]; exact sol.eqn)
  have oa : N a % 2 = 1 := by
    by_contra bad
    exact ram_prime.not_isUnit (sol.ab.isUnit_of_dvd' (even_ram (by omega)) (even_ram (by omega)))
  apply odd_fourth oa (by rwa [← nn] : N b % 2 = 1)
  have ec : 2 ∣ N (c^4) := by
    rw [← sol.eqn]
    have h := parity_add (a^4) (b^4)
    rw [N_pow,N_pow,nn] at h
    omega
  rw [sol.eqn]
  have rc : ram ∣ c := ram_prime.dvd_of_dvd_pow (n:=4) (even_ram (by omega))
  exact (pow_dvd_pow ram (by decide : 3 ≤ 4)).trans (pow_dvd_pow_of_dvd rc 4)

#print axioms no_444
end GaussianBeal.Quartic
