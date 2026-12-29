import I27CubicNorm

namespace GB355.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem small_form {n x y : ℤ} (hn : 0<n)
    (h : ∀ a b : ℤ, form x y ≤ form (x-n*a) (y-n*b)) :
    2*form x y < n^2 := by
  unfold form at h ⊢
  have f (a b : ℤ) (e : a^2-a*b+b^2=1) :
      (a*(2*x-y)+b*(2*y-x))^2 ≤ n^2 := by
    have hi : a*(2*x-y)+b*(2*y-x) ≤ n := by
      apply le_of_mul_le_mul_left _ hn
      linear_combination h a b + n^2*e
    have lo : -(a*(2*x-y)+b*(2*y-x)) ≤ n := by
      apply le_of_mul_le_mul_left _ hn
      linear_combination h (-a) (-b) + n^2*e
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have h₁ := f 1 0 (by decide)
  have h₂ := f 0 1 (by decide)
  have h₃ := f 1 1 (by decide)
  ring_nf at h₁ h₂ h₃
  by_contra! big
  have r : (2*x-y)^2=n^2 := by linarith
  have s : (2*y-x)^2=n^2 := by linarith
  have t : (x+y)^2=n^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with r|r <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with s|s <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with t|t <;> omega

theorem round_pair (x y n : ℤ) (hn : 0<n) :
    ∃ a b : ℤ, 2*form (x-n*a) (y-n*b) < n^2 := by
  classical
  let P := fun k : ℕ => ∃ a b : ℤ, form (x-n*a) (y-n*b)=k
  have ex : ∃ k, P k := by
    refine ⟨(form x y).toNat,0,0,?_⟩
    simp [Int.toNat_of_nonneg (form_nonneg x y)]
  obtain ⟨a,b,he⟩ := Nat.find_spec ex
  refine ⟨a,b,small_form hn ?_⟩
  intro c d
  rw [show x-n*a-n*c=x-n*(a+c) by ring,show y-n*b-n*d=y-n*(b+d) by ring]
  let z := form (x-n*(a+c)) (y-n*(b+d))
  have hz : 0 ≤ z := form_nonneg _ _
  have le := Nat.find_min' ex (m:=z.toNat) ⟨a+c,b+d,(Int.toNat_of_nonneg hz).symm⟩
  rw [he]
  change _ ≤ z
  omega

theorem approximate (z : R) (n : ℤ) (hn : 0<n) :
    ∃ q : R, (size (z-ι (n:G)*q) : ℤ) < n^4 := by
  obtain ⟨a,b,hr⟩ := round_pair z.re.re z.im.re n hn
  obtain ⟨c,d,hi⟩ := round_pair z.re.im z.im.im n hn
  let q : R := ⟨⟨a,c⟩,⟨b,d⟩⟩
  let r := z-ι (n:G)*q
  have small : energy r < n^2 := by
    simp [energy,r,q,ι]
    linarith
  refine ⟨q,?_⟩
  change (size r:ℤ) < _
  rw [←pell]
  nlinarith [energy_nonneg r, sq_nonneg (det r),
    mul_pos (sub_pos.mpr small) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hn) (energy_nonneg r))]

end GB355.Cubic
