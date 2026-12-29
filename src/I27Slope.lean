import TwinDepth

noncomputable section
namespace IsoThree
open GaussianBealOdd TwinDepth
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
variable {p : Nat.Primes} {n : ℕ} {j : ℝ}

def cost5 : ℝ := 1.2

structure Mode (n : ℕ) (j : ℝ) : Prop where
  lo : 5≤n
  pos : 0≤j
  hi : j≤0.67257
  valid : Fiber.three.Valid n j

theorem score_floor {d a : ℝ} (hd : 0 ≤ d*(2-d))
    (fit : (1+7*a/16)^8 ≤ (3/4:ℝ)*(15/8)^4*(d*(2-d))^4) :
    a ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 d := by
  have h : 1+7*a/16 ≤ exp (-(log (4/3)/4)/2)*√(15/8)*√(d*(2-d)) := by
    by_contra! q
    have ne := pow_lt_pow_left₀ q (by positivity) (by decide : 8 ≠ 0)
    have A : exp (-(log (4/3)/4)/2)^8 = (3/4:ℝ) := by
      rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(-(log (4/3)/4)/2)= -log (4/3) by push_cast;ring,
        exp_neg,exp_log (by norm_num)]
      norm_num
    have B (x : ℝ) (hx : 0≤x) : (√x)^8=x^4 := by
      rw [show (8:ℕ)=2*4 by decide,pow_mul,sq_sqrt hx]
    rw [mul_pow,mul_pow,A,B _ (by norm_num : 0 ≤ (15:ℝ)/8),B _ hd] at ne
    exact ne.not_ge fit
  simp only [Shape.score,Fiber.q,Shape.weightLog,mul_one]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<15/8-1)]
  linarith only [h]

theorem fifth_score :
    0.67257 ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 (4/5) :=
  score_floor (by norm_num) (by norm_num)

theorem mode5 : Mode 5 0.67257 := by
  refine ⟨by decide,by norm_num,le_rfl,?_,?_,?_⟩
  · norm_num [Fiber.minM]
  · norm_num [Fiber.cap]
  · have h : ((↑(5:ℕ):ℝ)-1)/↑(5:ℕ) = 4/5 := by norm_num
    simp only [Fiber.unitGain,show Fiber.three.s=Shape.hex by rfl,show Fiber.three.same=true by decide,h]
    linarith only [fifth_score]

theorem hex_expense : Fiber.three.expense 2 ≤ 2.2792 := by
  have h := Fiber.expense_three
  simp only [Fiber.expense, Nat.cast_one, mul_one] at h
  have t : max 0 (log (Fiber.three.d*2) + budget Fiber.three.q) ≤
      max 0 (log Fiber.three.d + budget Fiber.three.q) + log 2 := by
    rw [log_mul Fiber.three.d_pos.ne' (by norm_num)]
    refine max_le ?_ ?_
    · linarith only [log_two_gt_d9,le_max_left (0 : ℝ) (log Fiber.three.d + budget Fiber.three.q)]
    · linarith only [le_max_right (0 : ℝ) (log Fiber.three.d + budget Fiber.three.q)]
  simp only [Fiber.expense,Nat.cast_ofNat]
  linarith only [h,t,log_two_lt_d9]

#print axioms mode5
#print axioms hex_expense
end IsoThree
