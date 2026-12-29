import CEBaseGrid
namespace FourthEleven.Geo
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem NZ (z : G) : (N z:ℤ) = z.re^2 + z.im^2 := by
  rw [N,GaussianInt.abs_natCast_norm,Zsqrtd.norm_def]; ring

theorem Nstar (z : G) : N (star z)=N z := by rw [N,N,Zsqrtd.norm_conj]

theorem scale (z : G) (r : ℕ) (h : N z ≤ r^2) :
    z.re≤r ∧ z.im≤r ∧ -(r:ℤ)≤z.re ∧ -(r:ℤ)≤z.im := by
  have a : (N z:ℤ) ≤ (r:ℤ)^2 := by exact_mod_cast h
  rw [NZ] at a
  have f (x : ℤ) (h : x^2≤(r:ℤ)^2) : x≤r ∧ -(r:ℤ)≤x := by
    constructor <;> by_contra! b <;> nlinarith
  have x := f z.re (by linarith [sq_nonneg z.im])
  have y := f z.im (by linarith [sq_nonneg z.re])
  exact ⟨x.1,y.1,x.2,y.2⟩

theorem triangle (x y : G) {a b : ℕ} (hx : N x≤a^2) (hy : N y≤b^2) :
    N (x+y) ≤ (a+b)^2 := by
  have t : N (x*star y) ≤ (a*b)^2 := by
    rw [normMul,Nstar,mul_pow]
    exact Nat.mul_le_mul hx hy
  have e := (scale _ _ t).1
  rw [Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,Int.natCast_mul] at e
  have u : (N x:ℤ)≤(a:ℤ)^2 := by exact_mod_cast hx
  have v : (N y:ℤ)≤(b:ℤ)^2 := by exact_mod_cast hy
  suffices (N (x+y):ℤ) ≤ ((a:ℤ)+(b:ℤ))^2 by exact_mod_cast this
  rw [NZ] at u v
  rw [NZ,Zsqrtd.re_add,Zsqrtd.im_add]
  nlinarith only [e,u,v]

theorem para (x y : G) : N (x-y)+N (x+y)=2*(N x+N y) := by
  apply Nat.cast_injective (R:=ℤ)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,NZ,Zsqrtd.re_sub,Zsqrtd.im_sub,
    Zsqrtd.re_add,Zsqrtd.im_add]
  ring

end FourthEleven.Geo
