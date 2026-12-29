import I27GoldenNorm

noncomputable section
namespace GB355.Golden
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

private theorem small_form {n x y : ℤ} (hn : 0<n)
    (h : ∀ a b : ℤ, form x y ≤ form (x-n*a) (y-n*b)) :
    form x y < n^2 := by
  have hi (a b : ℤ) : 2*(a*(2*x+y)+b*(x+3*y)) ≤ n*form a b := by
    apply le_of_mul_le_mul_left _ hn
    unfold form at h ⊢
    linear_combination h a b
  have a : |2*x+y|≤n := by
    have f := hi 1 0
    have g := hi (-1) 0
    norm_num [form] at f g
    rw [abs_le];omega
  have c : |5*y|≤3*n-|2*x+y| := by
    have f := hi 0 1
    have g := hi 0 (-1)
    have i := hi (-1) 1
    have j := hi 1 (-1)
    norm_num [form] at f g i j
    rw [abs_le]
    rcases le_total (2*x+y) 0 with d|d
    · rw [abs_of_nonpos d];omega
    rw [abs_of_nonneg d];omega
  have b := pow_le_pow_left₀ (abs_nonneg _) c 2
  have u := mul_nonneg (abs_nonneg (2*x+y)) (sub_nonneg.mpr a)
  unfold form
  nlinarith only [b,u,sq_abs (2*x+y),sq_abs (5*y),sq_pos_of_pos hn]

theorem round_pair (x y n : ℤ) (hn : 0<n) :
    ∃ a b : ℤ, form (x-n*a) (y-n*b) < n^2 := by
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

theorem approximate (z : S) (n : ℤ) (hn : 0<n) :
    ∃ q : S, (size (z-inc (n:G)*q) : ℤ) < n^4 := by
  obtain ⟨a,b,hr⟩ := round_pair z.re.re z.im.re n hn
  obtain ⟨c,d,hi⟩ := round_pair z.re.im z.im.im n hn
  let q : S := ⟨⟨a,c⟩,⟨b,d⟩⟩
  let r := z-inc (n:G)*q
  have small : energy r < 2*n^2 := by
    simp [energy,r,q,inc]
    linarith
  refine ⟨q,?_⟩
  change (size r:ℤ) < _
  nlinarith [pell r,energy_nonneg r, sq_nonneg (cross r),
    mul_pos (sub_pos.mpr small) (add_pos_of_pos_of_nonneg (show 0<2*n^2 by positivity) (energy_nonneg r))]

/-- The relative conjugation and Gaussian conjugation clear the denominator. -/
private theorem complementary (b : S) : ∃ d : S, b*d=inc ((size b : ℤ):G) := by
  refine ⟨star b * inc (star b.norm),?_⟩
  rw [←mul_assoc,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,←map_mul]
  congr 1
  unfold size N
  rw [←Zsqrtd.norm_eq_mul_conj, Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg _)]

theorem divide (x y : S) (hy : y ≠ 0) :
    ∃ q : S, size (x-y*q) < size y := by
  let n : ℤ := size y
  have hn : 0 < n := by unfold n; exact_mod_cast size_pos hy
  obtain ⟨d,hd⟩ := complementary y
  obtain ⟨q,hq⟩ := approximate (x*d) n hn
  have e : x*d-inc (n:G)*q = (x-y*q)*d := by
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
  have le : size (x-y*q)*size d < size y*size d := by exact_mod_cast hq
  exact ⟨q,lt_of_mul_lt_mul_right le (Nat.zero_le _)⟩

theorem principal : IsPrincipalIdealRing S := by
  classical
  constructor
  intro I
  by_cases hz : I=⊥
  · subst I; infer_instance
  let P := fun m : ℕ => ∃ y : S, y ∈ I ∧ y ≠ 0 ∧ size y=m
  have ex : ∃ m, P m := by
    by_contra h
    apply hz
    apply le_bot_iff.mp
    intro x hx
    change x=0
    by_contra hne
    exact h ⟨_,x,hx,hne,rfl⟩
  obtain ⟨y,mem,ny,eq⟩ := Nat.find_spec ex
  refine ⟨⟨y,?_⟩⟩
  change I=Ideal.span {y}
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem))
  intro x hx
  obtain ⟨q,hq⟩ := divide x y ny
  rw [eq] at hq
  have z : x-y*q=0 := by
    by_contra ne
    exact Nat.find_min ex hq ⟨x-y*q,I.sub_mem hx (I.mul_mem_right q mem),ne,rfl⟩
  exact Ideal.mem_span_singleton.mpr ⟨q,sub_eq_zero.mp z⟩


scoped instance : IsDomain S := domain
scoped instance : IsPrincipalIdealRing S := principal
end GB355.Golden
