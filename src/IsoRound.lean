import I27Core
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def ii : G := ⟨0,1⟩
theorem ii_sq : ii^2= -1 := by decide
theorem ii_mul : ii*ii= -1 := by decide
theorem ii_unit : IsUnit ii := Zsqrtd.norm_eq_one_iff.mp (by decide)

private def inside (x y n : ℤ) : Prop :=
  3*|x|+|y|≤n ∧ |x|+3*|y|≤n

private theorem radius {x y n : ℤ} (h : inside x y n) : 8*(x^2+y^2)≤n^2 := by
  obtain ⟨a,b⟩ := h
  have aux (u v : ℤ) (p : 0≤v) (l : v≤u) (d : 3*u+v≤n) : 8*(u^2+v^2)≤n^2 := by
    have e := pow_le_pow_left₀ (show 0≤3*u+v by omega) d 2
    nlinarith only [e,mul_nonneg (show 0≤u-v by omega) (show 0≤u+7*v by omega)]
  rcases le_total |y| |x| with t|t
  · simpa only [sq_abs] using aux _ _ (abs_nonneg _) t a
  simpa only [sq_abs,add_comm] using aux _ _ (abs_nonneg _) t (by omega)

private theorem triangles (x y n : ℤ) (lo : 0≤y) (le : y≤x) (hi : 2*x≤n) :
    inside x y n ∨ inside (x-y) (x+y-n) n ∨ inside (2*x-n) (2*y) n ∨
    inside (x-2*y) (2*x+y-n) n ∨ inside (x-3*y) (3*x+y-n) n := by
  unfold inside
  rw [abs_of_nonneg (by omega : 0≤x),abs_of_nonneg lo,
    abs_of_nonneg (by omega : 0≤x-y),abs_of_nonpos (by omega : x+y-n≤0),
    abs_of_nonpos (by omega : 2*x-n≤0),abs_of_nonneg (by omega : 0≤2*y)]
  by_cases h : 3*x+y≤n
  · exact .inl ⟨h,by omega⟩
  rw [abs_of_nonneg (by omega : 0≤3*x+y-n)]
  rcases le_total (x-2*y) 0 with a|a <;>
    rcases le_total (x-3*y) 0 with b|b <;>
    rcases le_total (2*x+y-n) 0 with c|c <;>
    (first | rw [abs_of_nonpos a] | rw [abs_of_nonneg a]) <;>
    (first | rw [abs_of_nonpos b] | rw [abs_of_nonneg b]) <;>
    (first | rw [abs_of_nonpos c] | rw [abs_of_nonneg c]) <;> omega

def Near (z : G) (n : ℤ) : Prop :=
  ∃ s t : G, s∣10 ∧ 8*(N (s*z-(n:G)*t) : ℤ)≤n^2

variable {z : G} {n : ℤ}

theorem Near.translate (a : G) (h : Near (z-(n:G)*a) n) : Near z n := by
  obtain ⟨s,t,d,b⟩ := h
  exact ⟨s,s*a+t,d,by rwa [show s*z-(n:G)*(s*a+t)=s*(z-(n:G)*a)-(n:G)*t by ring]⟩

theorem Near.neg (h : Near (-z) n) : Near z n := by
  obtain ⟨s,t,d,b⟩ := h
  exact ⟨s,-t,d,by rwa [show s*z-(n:G)*(-t)= -(s*(-z)-(n:G)*t) by ring,N_neg]⟩

theorem N_star (a : G) : N (star a) = N a := by
  unfold N
  simp

theorem Near.conj (h : Near (star z) n) : Near z n := by
  obtain ⟨s,t,⟨d,dd⟩,b⟩ := h
  refine ⟨star s,star t,⟨star d,by simpa [mul_comm] using congrArg star dd⟩,?_⟩
  rwa [show star s*z-(n:G)*star t=star (s*star z-(n:G)*t) by simp [mul_comm],N_star]

theorem Near.turn (h : Near (ii*z) n) : Near z n := by
  obtain ⟨s,t,d,b⟩ := h
  exact ⟨s*ii,t,(associated_mul_unit_right s ii ii_unit).dvd_iff_dvd_left.mp d,by rwa [mul_assoc]⟩

private theorem sector (x y n : ℤ) (lo : 0≤y) (le : y≤x) (hi : 2*x≤n) :
    Near ⟨x,y⟩ n := by
  rcases triangles x y n lo le hi with h|h|h|h|h
  · refine ⟨1,0,one_dvd _,?_⟩
    simpa [N_cast] using radius h
  · refine ⟨⟨1,1⟩,ii,⟨⟨5,-5⟩,by decide⟩,?_⟩
    simpa [N_cast,ii,sub_eq_add_neg,add_comm] using radius h
  · refine ⟨⟨2,0⟩,1,⟨5,by decide⟩,?_⟩
    simpa [N_cast,sub_eq_add_neg] using radius h
  · refine ⟨⟨1,2⟩,ii,⟨⟨2,-4⟩,by decide⟩,?_⟩
    simp [N_cast,ii]
    convert radius h using 1; ring
  refine ⟨⟨1,3⟩,ii,⟨⟨1,-3⟩,by decide⟩,?_⟩
  simp [N_cast,ii]
  convert radius h using 1; ring

theorem centered (x n : ℤ) (hn : 0<n) : ∃ u : ℤ, 2*|x-n*u|≤n := by
  have e := Int.emod_add_mul_ediv x n
  have p := Int.emod_nonneg x hn.ne'
  have q := Int.emod_lt_of_pos x hn
  rcases le_total (2*(x%n)) n with h|h
  · exact ⟨x/n,by rw [show x-n*(x/n)=x%n by omega,abs_of_nonneg p];omega⟩
  exact ⟨x/n+1,by rw [show x-n*(x/n+1)=x%n-n by rw [mul_add,mul_one];omega,abs_of_nonpos (by omega : x%n-n≤0)];omega⟩

theorem nearest (z : G) (n : ℤ) (hn : 0<n) : Near z n := by
  obtain ⟨a,ha⟩ := centered z.re n hn
  obtain ⟨b,hb⟩ := centered z.im n hn
  apply Near.translate ⟨a,b⟩
  have pos (x y : ℤ) (x0 : 0≤x) (y0 : 0≤y) (x1 : 2*x≤n) (y1 : 2*y≤n) :
      Near ⟨x,y⟩ n := by
    rcases le_total y x with h|h
    · exact sector _ _ _ y0 h x1
    apply Near.conj
    apply Near.turn
    rw [show ii*star (⟨x,y⟩:G)=⟨y,x⟩ by ext <;> simp [ii]]
    exact sector _ _ _ x0 h y1
  have re (x y : ℤ) (x0 : 0≤x) (x1 : 2*x≤n) (y1 : 2*|y|≤n) :
      Near ⟨x,y⟩ n := by
    have := le_abs_self y
    have := neg_le_abs y
    by_cases yp : 0≤y
    · exact pos _ _ x0 yp x1 (by omega)
    exact Near.conj (pos x (-y) x0 (by omega) x1 (by omega))
  rw [show z-(n:G)*⟨a,b⟩=⟨z.re-n*a,z.im-n*b⟩ by ext <;> simp]
  have l := le_abs_self (z.re-n*a)
  have j := neg_le_abs (z.re-n*a)
  by_cases xp : 0≤z.re-n*a
  · exact re _ _ xp (by omega) hb
  exact Near.neg (re (-(z.re-n*a)) (-(z.im-n*b)) (by omega) (by omega) (by rwa [abs_neg]))

end GB355.Isogeny
