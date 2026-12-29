import IsoRoot
import Mathlib.Tactic.GCongr

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

def scale (p t : ℕ) := 2*(p+t)
def cost (c p t : ℕ) :=
  max (c*scale p t^2)
    (max (8*c*(p*scale p t+4*t^2)) (2*c*(p^2+16*t*scale p t)))

variable {a b r s k : G} {c p t H : ℕ} {z : K}
theorem shift_norm (ha : N a≤H) (hb : c*N b≤H) (hr : N r≤c*p) (hs : N s≤t) :
    N (a*s+r*b)≤scale p t*H ∧ N (a*s-r*b)≤scale p t*H := by
  have m : 2*(N (a*s)+N (r*b)) ≤ scale p t*H := by
    rw [N_mul,N_mul]
    have l : N r*N b ≤ p*H := calc
      _ ≤ c*p*N b := Nat.mul_le_mul_right _ hr
      _ = p*(c*N b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
    calc
      _ ≤ 2*(H*t+p*H) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul ha hs) l)
      _ = _ := by unfold scale;ring
  refine ⟨(estimate_sum _ _).trans m,?_⟩
  rw [sub_eq_add_neg]
  refine (estimate_sum _ _).trans ?_
  rw [N_neg]
  exact m

theorem shift_bounds (h : ht c a b≤H) (hr : N r≤c*p) (hs : N s≤t) (hk : N k≤c^3) :
    c*N (da a b r s)≤cost c p t * H^2 ∧ N (db k a b r s)≤cost c p t * H^2 ∧
    N (dc k a b r s)≤c*(cost c p t * H^2) := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp h
  obtain ⟨l,m⟩ := shift_norm ha hb hr hs
  have bs : c*N (b*s)≤H*t := by rw [N_mul,←mul_assoc];exact Nat.mul_le_mul hb hs
  refine ⟨?_,?_,?_⟩
  · rw [da,N_pow]
    calc
      _ ≤ c*(scale p t*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m _)
      _ = c*scale p t^2 * H^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left ..)
  · rw [db,N_mul,N_neg,show N 2=4 by decide]
    refine le_trans (Nat.mul_le_mul_left _ (estimate_sum _ _)) ?_
    rw [N_mul,N_mul,N_mul,N_mul,show N 2=4 by decide,N_pow]
    have gk : N k*N (b*s)^2 ≤ c*(H*t)^2 := calc
      _ ≤ c^3*N (b*s)^2 := Nat.mul_le_mul_right _ hk
      _ = c*(c*N (b*s))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bs _)
    calc
      _ ≤ 4*(2*(H*(c*p)*(scale p t*H)+4*(c*(H*t)^2))) := by
        rw [mul_assoc 4 (N k)]
        gcongr
      _ = 8*c*(p*scale p t+4*t^2)*H^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_left ..))
  rw [dc,sub_eq_add_neg]
  refine (estimate_sum _ _).trans ?_
  rw [N_neg,N_mul,N_pow,N_pow,N_mul,N_mul,N_mul,show N 4=16 by decide]
  have gk : N k*N (b*s)≤c^2*(H*t) := calc
    _ ≤ c^3*N (b*s) := Nat.mul_le_mul_right _ hk
    _ = c^2*(c*N (b*s)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bs
  calc
    _ ≤ 2*(H^2*(c*p)^2+16*(c^2*(H*t))*(scale p t*H)) := by
      rw [mul_assoc 16 (N k)]
      gcongr
    _ = c*(2*c*(p^2+16*t*scale p t)*H^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right ..)))

theorem shift_height (h : ht c a b≤H) (hr : N r≤c*p) (hs : N s≤t) (hk : N k≤c^3)
    (nb : b≠0) (ns : s≠0) (nv : g a/g b≠g r/g s)
    (q : B (g k) (g a/g b) z (g r/g s)=0) : Bound c z (4*cost c p t*H^2) := by
  obtain ⟨f,l,m⟩ := shift_bounds h hr hs hk
  rw [mul_assoc]
  exact root_ht (da_ne nb ns nv) (root_equation nb ns q) f l m

end GB355.Isogeny
