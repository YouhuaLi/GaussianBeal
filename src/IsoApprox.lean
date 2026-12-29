import IsoNorm
import IsoPrincipal

namespace GB355.Isogeny.T
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem approx_scalar (z : G) (n : ℤ) (hn : 0<n) :
    ∃ a : G, (N (z-2*(n:G)*a) : ℤ)≤2*n^2 := by
  obtain ⟨u,h⟩ := centered z.re (2*n) (by omega)
  obtain ⟨v,k⟩ := centered z.im (2*n) (by omega)
  have aux {x : ℤ} (e : 2*|x|≤2*n) : x^2≤n^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) (show |x|≤n by omega) 2
  refine ⟨⟨u,v⟩,?_⟩
  simp [N_cast,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat]
  linarith only [aux h,aux k]

theorem approximate (z : T) (n : ℤ) (hn : 0<n) :
    ∃ s : G, ∃ q : T, s ∣ 10 ∧ (size (inc s*z-inc (n:G)*q) : ℤ)<n^4 := by
  obtain ⟨s,t,ds,bt⟩ := nearest z.im n hn
  obtain ⟨a,ha⟩ := approx_scalar (2*(s*z.re)+(s*z.im-(n:G)*t)) n hn
  let q : T := ⟨a,t⟩
  let r := inc s*z-inc (n:G)*q
  have ei : r.im=s*z.im-(n:G)*t := by simp [r,q,inc]
  have er : 2*r.re+r.im=2*(s*z.re)+(s*z.im-(n:G)*t)-2*(n:G)*a := by
    simp [r,q,inc];ring
  have e := energy_as r
  rw [ei] at er
  rw [ei,er] at e
  have small : energy r < 2*n^2 := by linarith [sq_pos_of_pos hn]
  refine ⟨s,q,ds,?_⟩
  change (size r:ℤ)<_
  nlinarith only [pell r, sq_nonneg (cross r),
    mul_pos (sub_pos.mpr small) (add_pos_of_pos_of_nonneg
      (show 0<2*n^2 by positivity) (energy_nonneg r))]

private theorem complementary (b : T) : ∃ d : T, b*d=inc ((size b : ℤ):G) := by
  refine ⟨star b * inc (star b.norm),?_⟩
  rw [←mul_assoc,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,←map_mul]
  congr 1
  unfold size N
  rw [←Zsqrtd.norm_eq_mul_conj, Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg _)]

theorem divide (x y : T) (hy : y ≠ 0) :
    ∃ s : G, ∃ q : T, s∣10 ∧ size (inc s*x-y*q) < size y := by
  let n : ℤ := size y
  have hn : 0 < n := by unfold n; exact_mod_cast size_pos hy
  obtain ⟨d,hd⟩ := complementary y
  obtain ⟨s,q,ds,hq⟩ := approximate (x*d) n hn
  have e : inc s*(x*d)-inc (n:G)*q = (inc s*x-y*q)*d := by
    unfold n
    rw [←hd]; ring
  have H : (size (y*d):ℤ)=n^4 := by
    rw [hd]
    change (size (inc (n:G)):ℤ)=n^4
    unfold size inc
    rw [QuadraticAlgebra.norm_algebraMap,N_pow,Nat.cast_pow,N_cast]
    simp
    ring
  rw [←H,e,size_mul,size_mul] at hq
  have le : size (inc s*x-y*q)*size d < size y*size d := by exact_mod_cast hq
  exact ⟨s,q,ds,lt_of_mul_lt_mul_right le (Nat.zero_le _)⟩

theorem control (I : Ideal T) (hz : I ≠ ⊥) :
    ∃ y : T, y≠0 ∧ line y≤I ∧ line (inc 10)*I≤line y := by
  classical
  let P := fun m : ℕ => ∃ y : T, y ∈ I ∧ y ≠ 0 ∧ size y=m
  have ex : ∃ m, P m := by
    by_contra h
    apply hz
    apply le_bot_iff.mp
    intro x hx
    change x=0
    by_contra hne
    exact h ⟨_,x,hx,hne,rfl⟩
  obtain ⟨y,mem,ny,eq⟩ := Nat.find_spec ex
  refine ⟨y,ny,I.span_singleton_le_iff_mem.mpr mem,Ideal.span_singleton_mul_le_iff.mpr ?_⟩
  intro x hx
  obtain ⟨s,q,⟨v,hv⟩,hq⟩ := divide x y ny
  rw [eq] at hq
  have z : inc s*x-y*q=0 := by
    by_contra ne
    exact Nat.find_min ex hq ⟨_,I.sub_mem (I.mul_mem_left _ hx) (I.mul_mem_right q mem),ne,rfl⟩
  apply Ideal.mem_span_singleton.mpr
  exact ⟨q*inc v,by rw [hv,map_mul,show inc s*inc v*x=inc s*x*inc v by ring,sub_eq_zero.mp z,mul_assoc]⟩

end GB355.Isogeny.T
