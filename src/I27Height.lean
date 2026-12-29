import I27FourFull

/-! A conditional interface for the cyclotomic height estimate, separated
    from all finite checks. The scalar bound is on a sum of squared absolute
    values over the two embeddings fixing i. -/
namespace GB355.Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000

def traceSq (s : R) : ℕ := N s.re + N s.im + N (s.re - s.im)

/-- A required consequence of the cyclotomic estimate, left as a hypothesis
    and distinct from the full spectral comparison statement.
    The factor 2 counts the two embeddings and the factor 3 allows for ρ. -/
def HeightBound : Prop :=
  ∀ s t u : R, s*t*u ≠ 0 → s+t+u = 0 → star s = s → star t = u →
    (∃ v w : R, v*s+w*t = rho) → FourFull s t u →
    traceSq s < 6*2^136 ∧ traceSq t < 6*2^136 ∧ traceSq u < 6*2^136

theorem coordsX (a b : G) : X a b = ⟨a+b,0⟩ := by
  change (⟨a,0⟩ : R) + ⟨b,0⟩ = _
  ext <;> simp

theorem coordsY (a b : G) : Y a b = ⟨-b,a-b⟩ := by
  change (⟨0,1⟩ : R) * (⟨a,0⟩ + (⟨0,1⟩ : R) * ⟨b,0⟩) = _
  apply QuadraticAlgebra.ext <;> simp
  ring

theorem coordsZ (a b : G) : Z a b = ⟨-a,b-a⟩ := by
  have he := sum_zero a b
  rw [coordsX,coordsY] at he
  rw [show Z a b = -(⟨a+b,0⟩ + (⟨-b,a-b⟩ : R)) by linear_combination he]
  apply QuadraticAlgebra.ext <;> simp

theorem symmetry (a b : G) : star (X a b) = X a b ∧ star (Y a b) = Z a b := by
  rw [coordsX,coordsY,coordsZ]
  constructor <;> apply QuadraticAlgebra.ext <;> simp
  ring

theorem parallelogram (a b : G) : N (a+b) + N (a-b) = 2*(N a + N b) := by
  suffices h : (N (a+b) : ℤ) + N (a-b) = 2*((N a : ℤ) + N b) by exact_mod_cast h
  simp only [N_cast, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
  ring

theorem traceSum (a b : G) :
    traceSq (X a b) + traceSq (Y a b) + traceSq (Z a b) = 6*(N a + N b) := by
  rw [coordsX,coordsY,coordsZ]
  simp only [traceSq, show N 0 = 0 by decide, sub_zero, N_neg,
    show -b - (a-b) = -a by ring, show -a - -(a-b) = -b by ring,
    show b-a = -(a-b) by ring]
  have := parallelogram a b
  omega

theorem sum_bound (H : HeightBound) {a b c : G} {k : ℕ}
    (h : Solution a b c 3 3 k) (hk : 4 ≤ k) : N a + N b < 3*2^136 := by
  have hn : X a b * Y a b * Z a b ≠ 0 := by
    rw [prod_cubes,h.eqn,← map_zero ι]
    exact inj.ne (pow_ne_zero _ ((nontrivial_iff _).mp h.hc).1)
  obtain ⟨h1,h2,h3⟩ := H _ _ _ hn (sum_zero a b) (symmetry a b).1 (symmetry a b).2
    (bezout h.ab) (cover_full h hk)
  have he := traceSum a b
  omega

end GB355.Cyclo

namespace GB355
set_option autoImplicit false
set_option maxRecDepth 12000

theorem estimate_sum (s t : G) : N (s+t) ≤ 2*(N s + N t) := by
  have := Cyclo.parallelogram s t
  omega

theorem exp_le {c : G} {k L : ℕ} (hc : 2 ≤ N c) (h : N (c^k) ≤ 2^L) : k ≤ L := by
  rw [N_pow] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left hc k).trans h)

set_option exponentiation.threshold 500 in
/-- One finite window suffices for every pair of cubes with k ≥ 4. -/
theorem two_cube_window (H : Cyclo.HeightBound) {a b c : G} {k : ℕ}
    (h : Solution a b c 3 3 k) (hk : 4 ≤ k) :
    N a + N b < 3*2^136 ∧ k ≤ 413 ∧ N (c^k) < 2^414 := by
  have hs := Cyclo.sum_bound H h hk
  have ht : N (c^k) < 2^414 := by
    rw [← h.eqn]
    apply lt_of_le_of_lt (estimate_sum _ _)
    rw [N_pow, N_pow]
    have hle : (N a)^3 + (N b)^3 ≤ (N a + N b)^3 := by
      nlinarith [Nat.zero_le ((N a)^2 * N b), Nat.zero_le (N a * (N b)^2)]
    have hp := hle.trans (Nat.pow_le_pow_left hs.le 3)
    omega
  have he : k < 414 := by
    have he' := Nat.pow_le_pow_left h.hc k
    rw [N_pow] at ht
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (he'.trans_lt ht)
  exact ⟨hs,by omega,ht⟩
end GB355
