import I27Cyclotomic

/-! Projective 4-fullness. Subtracting the common order is done numerically.
    Thus we do not have to choose generators of arbitrary prime ideals. -/
namespace GB355.Cyclo
set_option autoImplicit false
set_option maxRecDepth 12000

def LocalFull (i j k : ℕ) : Prop :=
  ∃ d e : ℕ, (e = 0 ∨ 4 ≤ e) ∧
    ((i = d+e ∧ j = d ∧ k = d) ∨ (j = d+e ∧ i = d ∧ k = d) ∨
      (k = d+e ∧ i = d ∧ j = d))

def FourFull (s t u : R) : Prop :=
  ∀ P : Place, LocalFull (P.ord s) (P.ord t) (P.ord u)

private theorem min_le (P : Place) {s t u : R} (h : s+t+u=0) (hu : u ≠ 0) :
    min (P.ord s) (P.ord t) ≤ P.ord u := by
  have he : (-1)*s + (-1)*t = u := by linear_combination -h
  have hm := P.lin (x:=s) (y:=t) (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
    (-1) (-1) (by rw [he]; exact hu)
  rwa [he] at hm

private theorem local_calc {i j l m t k : ℕ}
    (ha : min i j ≤ l) (hb : min j l ≤ i) (hc : min l i ≤ j)
    (hd : min i j ≤ t) (ht : t ≤ 1)
    (hk : 4 ≤ k) (he : i+j+l = k*m) (hr : t = 1 → 0 < m → 2 ≤ m) :
    LocalFull i j l := by
  have h0 : m = 0 ∨ 4 ≤ i+j+l := by
    by_cases h : m = 0
    · exact Or.inl h
    exact Or.inr (he.symm ▸ hk.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < m)))
  have h1 : min i j = 1 → 8 ≤ i+j+l := by
    intro hm
    have hm' : 0 < m := by
      by_contra! hh
      rw [show m = 0 by omega,mul_zero] at he
      omega
    rw [he]
    exact Nat.mul_le_mul hk (hr (by omega) hm')
  have h2 : m = 0 → i+j+l = 0 := fun h => by rw [he,h,mul_zero]
  refine ⟨min i j, i+j+l - 3*min i j, ?_, ?_⟩ <;> omega

theorem cover_full {a b c : G} {k : ℕ} (h : Solution a b c 3 3 k) (hk : 4 ≤ k) :
    FourFull (X a b) (Y a b) (Z a b) := by
  have hc : ι c ≠ 0 := by
    rw [← map_zero ι]
    exact inj.ne ((nontrivial_iff _).mp h.hc).1
  have hprod : X a b * Y a b * Z a b = (ι c)^k := by rw [prod_cubes, h.eqn, map_pow]
  have hpow : (ι c)^k ≠ 0 := by
    rw [← map_pow, ← map_zero ι]
    exact inj.ne (pow_ne_zero _ ((nontrivial_iff _).mp h.hc).1)
  have hn : X a b * Y a b * Z a b ≠ 0 := hprod ▸ hpow
  have hxy := left_ne_zero_of_mul hn
  have hx := left_ne_zero_of_mul hxy
  have hy := right_ne_zero_of_mul hxy
  have hz := right_ne_zero_of_mul hn
  intro P
  have hsum := sum_zero a b
  have h1 := min_le P hsum hz
  have h2 := min_le P (s:=Y a b) (t:=Z a b) (by linear_combination hsum) hx
  have h3 := min_le P (s:=Z a b) (t:=X a b) (by linear_combination hsum) hy
  obtain ⟨u,v,huv⟩ := bezout h.ab
  have h4 := P.lin (x:=X a b) (y:=Y a b) (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
    u v (by rw [huv]; exact rho_ne)
  rw [huv] at h4
  apply local_calc (m:=P.ord (ι c)) h1 h2 h3 h4 P.simple hk _ (fun hr => P.ramified hr hc)
  rw [← P.mul _ _ hxy, ← P.mul _ _ hn, hprod,P.ord_pow _ _ hpow]

end GB355.Cyclo
