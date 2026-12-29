import G5Targets

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

abbrev T3 := QuadraticAlgebra (ZMod 3) (-1) 0
def red3 : G →+* T3 := Zsqrtd.lift ⟨QuadraticAlgebra.omega,by
  rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
  ext1 <;> simp <;> rfl⟩
theorem red3_eq (x : G) : red3 x=⟨x.re,x.im⟩ := by
  ext1 <;> simp [red3,Zsqrtd.lift_apply_apply]

theorem red3_test : ∀ a b c d : ZMod 3,
    P (⟨a,b⟩:T3) ⟨c,d⟩=0 → a=0 ∧ b=0 := by decide +kernel

theorem divisible {r s : G} (t : Targets r s) :
    3∣r.re ∧ 3∣r.im := by
  obtain ⟨y,e⟩ := t.first
  have b : red3 (-3*y^2)=0 := by
    rw [map_mul,map_neg,map_ofNat,show (3:T3)=0 by decide,neg_zero,zero_mul]
  have a : P (red3 r) (red3 s)=0 := by
    have h : red3 (P r s)=P (red3 r) (red3 s) := by simp [P,map_ofNat]
    rw [←h,e,b]
  rw [red3_eq,red3_eq] at a
  obtain ⟨i,j⟩ := red3_test _ _ _ _ a
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp i,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp j⟩

end GB33.Golden
