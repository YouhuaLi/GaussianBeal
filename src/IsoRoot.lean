import IsoHeight
import IsoResultant

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

variable {a b A P Q : G} {c H : ℕ} {x z : K}

theorem root_ht (n : A≠0) (q : g A*z^2+g P*z+g Q=0)
    (t1 : c*N A≤H) (t2 : N P≤H) (t3 : N Q≤c*H) : Bound c z (4*H) := by
  obtain ⟨u,v,nv,cp,e⟩ := ratio z
  have f : A*u^2+(P*u+Q*v)*v=0 := by
    apply inj
    rw [e] at q
    simp only [map_add,map_pow,map_mul,map_zero]
    field_simp [gn nv] at q
    linear_combination q
  have d : v∣A := cp.symm.pow_right.dvd_of_dvd_mul_right (z:=u^2) (by
    rw [eq_neg_of_add_eq_zero_left f];exact dvd_neg.mpr (dvd_mul_left ..))
  have l := (Nat.mul_le_mul_left c (leN n d)).trans t1
  refine ⟨u,v,nv,e,max_le ?_ (by omega)⟩
  by_cases p : N u ≤ c*N v
  · omega
  obtain ⟨w,hw⟩ := d
  have j : w*u^2= -(P*u+Q*v) := by
    apply mul_left_cancel₀ nv
    rw [hw] at f
    linear_combination f
  have wn := (mul_ne_zero_iff.mp (show v*w≠0 by rwa [←hw])).2
  have y := estimate_sum (P*u) (Q*v)
  rw [N_mul,N_mul,←N_neg,←j,N_mul,N_pow] at y
  have t : N u^2≤4*H*N u := calc
    _ ≤ N w*N u^2 := Nat.le_mul_of_pos_left _ (posN wn)
    _ ≤ 2*(N P*N u+N Q*N v) := y
    _ ≤ 2*(H*N u+c*H*N v) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ t2) (Nat.mul_le_mul_right _ t3))
    _ = 2*(H*N u+H*(c*N v)) := by ring
    _ ≤ 2*(H*N u+H*N u) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left H (le_of_not_ge p)) _)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (by rw [←sq];exact t) (by omega : 0<N u)

def da (a b r s : G) := (a*s-r*b)^2
def db (k a b r s : G) := -2*(a*r*(a*s+r*b)+2*k*(b*s)^2)
def dc (k a b r s : G) := a^2*r^2-4*k*(b*s)*(a*s+r*b)

theorem root_equation {k r s : G} (nb : b≠0) (ns : s≠0)
    (p : B (g k) (g a/g b) z (g r/g s)=0) :
    g (da a b r s)*z^2 + g (db k a b r s)*z + g (dc k a b r s)=0 := by
  simp only [da,db,dc,map_pow,map_neg,map_add,map_ofNat,map_mul,map_sub]
  unfold B at p
  field_simp [gn nb,gn ns] at p
  linear_combination p

theorem da_ne {r s : G} (nb : b≠0) (ns : s≠0)
    (p : g a/g b≠g r/g s) : da a b r s≠0 := by
  apply pow_ne_zero
  exact sub_ne_zero.mpr (fun e => p ((div_eq_div_iff (gn nb) (gn ns)).mpr (by
    rw [←map_mul,←map_mul,e])))

end GB355.Isogeny
