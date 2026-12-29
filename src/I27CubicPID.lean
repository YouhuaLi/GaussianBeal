import I27CubicRound

namespace GB355.Cubic
open Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- The relative conjugation and Gaussian conjugation clear the denominator. -/
private theorem complementary (b : R) : ∃ d : R, b*d=ι ((size b : ℤ):G) := by
  refine ⟨star b * ι (star b.norm),?_⟩
  rw [←mul_assoc,← QuadraticAlgebra.algebraMap_norm_eq_mul_star,←map_mul]
  congr 1
  unfold size N
  rw [←Zsqrtd.norm_eq_mul_conj, Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg _)]

theorem divide (x y : R) (hy : y ≠ 0) :
    ∃ q : R, size (x-y*q) < size y := by
  let n : ℤ := size y
  have hn : 0 < n := by unfold n; exact_mod_cast size_pos hy
  obtain ⟨d,hd⟩ := complementary y
  obtain ⟨q,hq⟩ := approximate (x*d) n hn
  have e : x*d-ι (n:G)*q = (x-y*q)*d := by
    unfold n
    rw [←hd]; ring
  have H : (size (y*d):ℤ)=n^4 := by
    rw [hd]
    change (size (ι (n:G)):ℤ)=n^4
    unfold size ι
    rw [QuadraticAlgebra.norm_algebraMap,N_pow,Nat.cast_pow,N_cast]
    simp
    ring
  rw [←H,e,size_mul,size_mul] at hq
  have le : size (x-y*q)*size d < size y*size d := by exact_mod_cast hq
  exact ⟨q,lt_of_mul_lt_mul_right le (Nat.zero_le _)⟩

theorem principal : IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  by_cases hz : I=⊥
  · subst I; infer_instance
  let P := fun m : ℕ => ∃ y : R, y ∈ I ∧ y ≠ 0 ∧ size y=m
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

#print axioms principal
end GB355.Cubic
