/- Adapted from Conjectures.GaussianBeal.CubesEleven.Height on Goldbach. -/
import S5Sum

noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Cubes335.Data
open Real SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

variable (s : Data)
variable {i w : ℂ}

def height := max (s.level true) (s.level false)

lemma magY (hi : i^2 = -1) (hw : hex.Root w) :
    ‖s.Y (embG i hi) w‖ = exp (s.level true) := by
  have he : 0 < ‖s.Y (embG i hi) w‖ :=
    norm_pos_iff.mpr (s.Y_ne _ hw (embG_ne_zero _ hi s.hd0))
  have hp : 0 < (gN (s.d^s.r) : ℝ) := by
    exact_mod_cast (gN_pos_iff.mpr (pow_ne_zero s.r s.hd0))
  have hd : 0 < ‖hex.det w‖ := norm_pos_iff.mpr (det_ne hw)
  have hh : ‖hex.det w‖^2 = 3 := by rw [← norm_pow,det_sq hw]; norm_num
  have hl : 2 * log ‖hex.det w‖ = log 3 := by
    conv => rhs; rw [← hh, log_pow]
    norm_num
  apply log_injOn_pos (Set.mem_Ioi.mpr he) (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_exp,s.Y_eq,norm_div,embG_complex_norm,norm_mul,norm_pow,norm_pow]
  have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
  rw [h3,log_div (by positivity) (by positivity),log_sqrt hp.le,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  simp only [level,↓reduceIte]
  linear_combination -(s.k:ℝ)/2 * hl

lemma magXZ (hi : i^2 = -1) (hw : hex.Root w) :
    ‖s.X (embG i hi) w‖ * ‖s.Z (embG i hi) w‖ = (exp (s.level false))^2 := by
  have hp : 0 < (gN (s.e^s.r):ℝ) := by
    exact_mod_cast (gN_pos_iff.mpr (pow_ne_zero s.r s.he0))
  rw [← norm_mul,s.XZ _ hw,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    embG_complex_norm]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_sqrt hp.le,log_pow,log_exp]
  norm_num [level]
  ring

private lemma pair_max {x y z h : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hh : 0 < h)
    (hy : y ≤ h) (prod : x*z ≤ h^2) (tri : x ≤ y+z) : x ≤ 1.62*h := by
  by_contra! big
  have ge : 0.62*h < z := by linarith
  nlinarith only [prod,mul_lt_mul_of_pos_right big (show 0 < z by linarith),
    mul_lt_mul_of_pos_left ge (show 0<1.62*h by linarith),sq_nonneg h]

lemma maximum (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    ‖s.X f w‖ ≤ 1.62 * exp s.height ∧ ‖s.Y f w‖ ≤ 1.62 * exp s.height ∧
    ‖s.Z f w‖ ≤ 1.62 * exp s.height := by
  let f := embG i hi
  have hy : ‖s.Y f w‖ ≤ exp s.height := by
    rw [show ‖s.Y f w‖ = _ from s.magY hi hw]
    exact exp_le_exp.mpr (le_max_left _ _)
  have hp : ‖s.X f w‖ * ‖s.Z f w‖ ≤ (exp s.height)^2 := by
    rw [show ‖s.X f w‖ * ‖s.Z f w‖ = _ from s.magXZ hi hw]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    exact exp_le_exp.mpr (le_max_right _ _)
  have hx : ‖s.X f w‖ ≤ ‖s.Y f w‖ + ‖s.Z f w‖ := by
    simpa only [Z,sub_sub_cancel] using norm_sub_le (s.Y f w) (s.Z f w)
  have hz : ‖s.Z f w‖ ≤ ‖s.Y f w‖ + ‖s.X f w‖ := norm_sub_le _ _
  exact ⟨pair_max (norm_nonneg _) (norm_nonneg _) (exp_pos _) hy hp hx,
    by linarith [exp_pos s.height],
    pair_max (norm_nonneg _) (norm_nonneg _) (exp_pos _) hy (by rw [mul_comm]; exact hp) hz⟩

def overhead (b : Bool) := if b then (0.724:ℝ) else 0.794
def cap (b : Bool) := max 9 (overhead b + s.height/2)
private lemma sq_root {x : ℝ} (hx : 0 ≤ x) : (x^(1/2:ℝ))^2 = x := by
  rw [← rpow_mul_natCast hx]
  norm_num

private lemma rt_le {x M c : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (h : x ≤ c^2*M) : x ^ (1/2:ℝ) ≤ c * M ^ (1/2:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,sq_root hx,sq_root hm]
  exact h

private lemma combined {x z M : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hm : 0 < M)
    (a : x ≤ 1.62*M) (b : z ≤ 1.62*M) (prod : x*z ≤ M^2) :
    x ^ (1/2:ℝ) + z ^ (1/2:ℝ) ≤ 2.06 * M ^ (1/2:ℝ) := by
  let C := M ^ (1/2:ℝ)
  have hc : 0 < C := by unfold C; positivity
  have dx : x ^ (1/2:ℝ) ≤ 1.275*C := rt_le hx hm.le (by norm_num) (by linarith)
  have dz : z ^ (1/2:ℝ) ≤ 1.275*C := rt_le hz hm.le (by norm_num) (by linarith)
  have dp : x ^ (1/2:ℝ) * z ^ (1/2:ℝ) ≤ C^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow,sq_root hx,sq_root hz,pow_right_comm]
    unfold C
    rw [sq_root hm.le]
    exact prod
  change _ ≤ 2.06*C
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [dp,mul_nonneg (sub_nonneg.mpr dx) (sub_nonneg.mpr dz),sq_nonneg C]

private lemma boundZ {x y z M : ℝ} (hm : 0 < M)
    (hy : y ≤ 0.9*M) (prod : x*z ≤ M^2) (tri : z ≤ y+x) :
    z ≤ 1.56*M := by
  by_contra! big
  have zz : 0 < z := by linarith
  have xx : 0.66*M < x := by linarith
  nlinarith only [prod,mul_lt_mul_of_pos_right xx zz,
    mul_lt_mul_of_pos_left big (show 0<0.66*M by linarith),sq_nonneg M]

private lemma log_upper {x y M c a : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hm : 0 < M)
    (hc : 0 < c) (ha : log 2 + (c/2-1) ≤ a)
    (h : x^(1/2:ℝ) + y^(1/2:ℝ) ≤ c * M^(1/2:ℝ)) :
    log (x^(1/2:ℝ) + y^(1/2:ℝ)) ≤ a + log M/2 := by
  have b := log_le_sub_one_of_pos (show 0 < c/2 by positivity)
  rw [log_div hc.ne' (by norm_num)] at b
  apply (log_le_log (by positivity) h).trans
  rw [log_mul hc.ne' (by positivity),log_rpow hm]
  linarith

private lemma cap_Y (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    four.arch (s.X f w) (-s.Z f w) ≤ s.cap true := by
  let f := embG i hi
  have hp : ‖s.X f w‖ * ‖s.Z f w‖ ≤ (exp s.height)^2 := by
    rw [show ‖s.X f w‖ * ‖s.Z f w‖ = _ from s.magXZ hi hw]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    exact exp_le_exp.mpr (le_max_right _ _)
  obtain ⟨hx,_,hz⟩ := s.maximum hi hw
  have hn : 0 < ‖s.X f w‖ := norm_pos_iff.mpr (s.XZ_ne f hw (embG_ne_zero _ hi s.he0)).1
  apply le_trans _ (le_max_right _ _)
  rw [arch,norm_neg,show (2:ℝ)/four.d = 1/2 by norm_num [Fiber.d,Fiber.k,Fiber.s,n]]
  have h0 := combined (norm_nonneg _) (norm_nonneg _) (exp_pos _) hx hz hp
  have h := log_upper hn (norm_nonneg _) (exp_pos _) (by norm_num : (0:ℝ)<2.06)
    (show log 2 + (2.06/2-1) ≤ 0.724 by linarith [log_two_lt_d9]) h0
  rw [log_exp] at h
  exact h

private lemma cap_X (hi : i^2 = -1) (hw : hex.Root w)
    (gap : s.level true + 1/8 ≤ s.height) :
    let f := embG i hi
    four.arch (s.Y f w) (s.Z f w) ≤ s.cap false := by
  let f := embG i hi
  have hp : ‖s.X f w‖ * ‖s.Z f w‖ ≤ (exp s.height)^2 := by
    rw [show ‖s.X f w‖ * ‖s.Z f w‖ = _ from s.magXZ hi hw]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    exact exp_le_exp.mpr (le_max_right _ _)
  have hy : ‖s.Y f w‖ ≤ 0.9 * exp s.height := by
    have h := exp_le_exp.mpr gap
    rw [exp_add] at h
    rw [show ‖s.Y f w‖ = _ from s.magY hi hw]
    linarith only [h,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/8)) (exp_pos (s.level true)).le,
      exp_pos (s.level true)]
  have hz := boundZ (exp_pos _) hy hp (show ‖s.Z f w‖ ≤ ‖s.Y f w‖ + ‖s.X f w‖ from norm_sub_le _ _)
  have hn := norm_pos_iff.mpr (s.Y_ne f hw (embG_ne_zero _ hi s.hd0))
  have rt : ‖s.Y f w‖ ^ (1/2:ℝ) + ‖s.Z f w‖ ^ (1/2:ℝ) ≤ 2.2 * (exp s.height) ^ (1/2:ℝ) := by
    have em := exp_pos s.height
    have ay := rt_le hn.le em.le (by norm_num : (0:ℝ) ≤ 0.95) (by linarith)
    have az := rt_le (norm_nonneg (s.Z f w)) em.le (by norm_num : (0:ℝ) ≤ 1.25) (by linarith)
    linarith only [ay,az]
  apply le_trans _ (le_max_right _ _)
  rw [arch,show (2:ℝ)/four.d = 1/2 by norm_num [Fiber.d,Fiber.k,Fiber.s,n]]
  have h := log_upper hn (norm_nonneg _) (exp_pos _) (by norm_num : (0:ℝ)<2.2)
    (show log 2 + (2.2/2-1) ≤ 0.794 by linarith [log_two_lt_d9]) rt
  rw [log_exp] at h
  exact h

lemma arch_point (hi : i^2 = -1) (hw : hex.Root w) (b : Bool)
    (gap : b = false → s.level true + 1/8 ≤ s.height) :
    four.arch (s.lhs b (embG i hi) w) (s.rhs b (embG i hi) w) ≤ s.cap b := by
  cases b
  · exact s.cap_X hi hw (gap rfl)
  · exact s.cap_Y hi hw

private lemma arch_swap (x y : ℂ) : four.arch x y = four.arch y x := by
  unfold arch
  rw [add_comm]


lemma expense2 : four.expense 2 ≤ 2.7132 := by
  have h := expense_four
  simp only [Fiber.expense, Nat.cast_one, mul_one] at h
  have h2 := Real.log_two_lt_d9
  have hu : max 0 (log (four.d * 2) + budget four.q) ≤
      max 0 (log four.d + budget four.q) + log 2 := by
    rw [Real.log_mul four.d_pos.ne' (by norm_num)]
    refine max_le ?_ ?_
    · linarith only [log_two_gt_d9, le_max_left (0:ℝ) (log four.d + budget four.q)]
    · linarith only [le_max_right (0:ℝ) (log four.d + budget four.q)]
  simp only [Fiber.expense,Nat.cast_ofNat]
  linarith only [h,hu,h2]

theorem at_height (global : Global Shape.Local) (hc : four.Valid 5 0.56758) (b : Bool)
    (gap : b = false → s.level true + 1/8 ≤ s.height) :
    0.56758*s.level b - (1.42*log 2 + cost3 s.k * log 3) ≤ s.cap b + 2.7132 := by
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  have hi' : i^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Root,Shape.e] using hi)
  have h := squareBound5 hi 2 (id : Ix → Ix) (by norm_num [Ix]) (fun j => ⟨j,rfl⟩)
    global (s.family hi' hw b) (s.price_sum b) (show 9 ≤ s.cap b from le_max_left _ _) ?_ ?_
  · exact h.trans (add_le_add_right expense2 _)
  · intro σ j
    rw [(s.transportUV σ b hi' w j).1,(s.transportUV σ b hi' w j).2]
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    have ha := s.arch_point (turn_sq hiσ j.1) (spin_root (hw.map σ) j.2) b gap
    unfold U V
    split
    · exact ha
    · rw [arch_swap]
      exact ha
  · intro p σ
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    obtain ⟨u,hu,le⟩ := s.finite hc hiσ (hw.map σ) b
    refine ⟨u,fun j => ?_,le⟩
    rw [(s.transportUV σ b hi' w j).1,(s.transportUV σ b hi' w j).2]
    exact hu j


theorem max_height (global : Global Shape.Local) (hc : four.Valid 5 0.56758) :
    s.height < (431:ℝ)/4 * log 2 := by
  by_contra! large
  have hd := s.at_height global hc true (by simp)
  change 0.56758 * s.level true - (1.42*log 2 + 1/2 * log 3) ≤
    max 9 (0.724 + s.height / 2) + 2.7132 at hd
  have gap : s.level true + 1/8 ≤ s.height := by
    rcases max_choice (9:ℝ) (0.724 + s.height / 2) with g|g <;>
      rw [g] at hd <;>
      linarith only [hd,large,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have hh : s.height = s.level false := by
    apply max_eq_right
    by_contra! low
    have hhi : s.height = s.level true := max_eq_left low.le
    linarith
  have h := s.at_height global hc false (fun _ => gap)
  change 0.56758 * s.level false - (1.42*log 2 + 1/2 * log 3) ≤
    max 9 (0.794 + s.height / 2) + 2.7132 at h
  rw [← hh] at h
  rcases max_choice (9:ℝ) (0.794 + s.height / 2) with g|g <;>
    rw [g] at h <;> linarith only [h,large,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

#print axioms max_height
end Cubes335.Data
