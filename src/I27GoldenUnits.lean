import I27GoldenPID

noncomputable section
namespace GB355.Golden
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

variable {x y : S} {z : G}
theorem size_unit (h : IsUnit x) : size x=1 :=
  Zsqrtd.norm_eq_one_iff.mpr (h.map QuadraticAlgebra.norm)

theorem unit_size (h : size x=1) : IsUnit x := by
  have u : IsUnit x.norm := Zsqrtd.norm_eq_one_iff.mp h
  have e := u.map inc
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star] at e
  exact isUnit_of_mul_isUnit_left e

theorem elementary (h : energy x≤2) : x=inc x.re := by
  have a := energy_as x
  have g : N x.im=0 := by omega
  have t : x.im=0 := by simpa [N,GaussianInt.norm_eq_zero] using g
  ext1 <;> simp [inc,t]

theorem pos_step (x : S) : 2*energy (φ*x)=3*energy x+5*cross x := by
  simp [energy,form,cross,φ]
  ring
theorem neg_step (x : S) : 2*energy (ψ*x)=3*energy x-5*cross x := by
  rw [show ψ=⟨-1,1⟩ by decide]
  simp [energy,form,cross]
  ring

theorem smaller (h : size x=1) (e : 2<energy x) :
    energy (φ*x)<energy x ∨ energy (ψ*x)<energy x := by
  by_contra! g
  have a := pos_step x
  have b := neg_step x
  have u : 0≤energy x+5*cross x := by omega
  have v : 0≤energy x-5*cross x := by omega
  have p := pell x
  rw [h,Nat.cast_one] at p
  nlinarith only [p,mul_nonneg u v,show 3≤energy x by omega]

def Form (x : S) : Prop := ∃ k : ℕ, ∃ y : S, k<5 ∧ x=φ^k*y^5
theorem forward (h : Form x) : Form (φ*x) := by
  obtain ⟨k,y,hk,rfl⟩ := h
  by_cases g : k=4
  · subst k;exact ⟨0,φ*y,by decide,by ring⟩
  exact ⟨k+1,y,by omega,by ring⟩

theorem backward (h : Form x) : Form (ψ*x) := by
  obtain ⟨k,y,hk,rfl⟩ := h
  cases k with
  | zero =>
    refine ⟨4,ψ*y,by decide,?_⟩
    rw [pow_zero,one_mul,mul_pow,pow_succ ψ 4,←mul_assoc,←mul_assoc,←mul_pow,inverse,one_pow,one_mul]
  | succ n =>
    exact ⟨n,y,by omega,by rw [pow_succ',←mul_assoc,←mul_assoc,invφ,one_mul]⟩

theorem unit_classes (x : S) (h : size x=1) : Form x := by
  by_cases e : energy x≤2
  · have f := elementary e
    have g : N x.re=1 := by
      have a : size (inc x.re)=1 := by rw [←f,h]
      rw [size,QuadraticAlgebra.norm_algebraMap,N_pow] at a
      rw [sq] at a
      exact Nat.eq_one_of_dvd_one ⟨_,a.symm⟩
    refine ⟨0,x,by decide,?_⟩
    have g' : x^4=1 := by
      calc
        _ = inc x.re^4 := congrArg (·^4) f
        _ = 1 := by rw [←map_pow,Cubic.gauss_unit _ g,map_one]
    rw [pow_zero,one_mul,pow_succ,g',one_mul]
  rcases smaller h (by omega) with a|a
  · have v := backward (unit_classes (φ*x) (by rw [size_mul,h,show size φ=1 by decide,one_mul]))
    rw [←mul_assoc,invφ,one_mul] at v
    exact v
  have v := forward (unit_classes (ψ*x) (by rw [size_mul,h,show size ψ=1 by decide,one_mul]))
  rw [←mul_assoc,inverse,one_mul] at v
  exact v
termination_by (energy x).toNat
decreasing_by all_goals have := energy_nonneg x;omega

end GB355.Golden
