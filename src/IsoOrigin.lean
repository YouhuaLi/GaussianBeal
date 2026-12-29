import IsoModel

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2400

variable {j : Case} {a b u z : G}

theorem ht_origin (ha : N a≤2^418) (hb : N b≤2^418)
    (h : u^3=numY j a b^2*(a+b)^2-j.k*(a+b)^6) : ht j.c u ((a+b)^2) ≤ 2^900 := by
  have f : N (a+b) ≤ 2^420 := (estimate_sum a b).trans (by omega)
  have w : N (a^2+b^2)≤2^838 := by
    refine (estimate_sum _ _).trans ?_
    rw [N_pow,N_pow]
    have x := Nat.pow_le_pow_left ha 2
    have y := Nat.pow_le_pow_left hb 2
    omega
  have v : N (numY j a b)≤2^852 := by
    rw [numY,N_mul]
    exact le_trans (Nat.mul_le_mul (show N (20*j.δ) ≤ 10000 by cases j <;> decide) w)
      (by decide)
  apply max_le
  · apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [←N_pow,h,sub_eq_add_neg]
    refine (estimate_sum _ _).trans ?_
    rw [N_neg,N_mul,N_mul,N_pow,N_pow,N_pow]
    have hl := Nat.mul_le_mul (Nat.pow_le_pow_left v 2) (Nat.pow_le_pow_left f 2)
    have hr := Nat.mul_le_mul (show N j.k≤4000000 by cases j <;> decide) (Nat.pow_le_pow_left f 6)
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add hl hr)).trans (by decide)
  rw [N_pow]
  exact (Nat.mul_le_mul (show j.c≤160 by cases j <;> decide) (Nat.pow_le_pow_left f 2)).trans (by decide)

theorem origin_point (n : a+b≠0)
    (h : u^3=numY j a b^2*(a+b)^2-j.k*(a+b)^6) :
    On (g j.k) (g u/g (a+b)^2) (g (numY j a b)/g (a+b)^2) := by
  unfold On
  rw [div_pow,div_pow,←map_pow g u,h]
  simp only [map_mul,map_pow,map_sub,map_add]
  have ne : g a+g b≠0 := by rw [←map_add]; exact gn n
  field_simp
  ring

theorem origin_test (j : Case) (n : a+b≠0) :
    Test j (g (numY j a b)/g (a+b)^2) a b := by
  refine ⟨g (a-b)/g (a+b),?_,div_mul_cancel₀ _ (gn n)⟩
  unfold numY
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat]
  have ne : g a+g b≠0 := by rw [←map_add];exact gn n
  field_simp
  ring

theorem compare5 (done : ∀ j, Final j) (n : a+b≠0)
    (ha : N a≤2^418) (hb : N b≤2^418) (f : Factors5 j.den a b) : a∣b ∨ b∣a := by
  obtain ⟨u,h⟩ := model f
  apply done j (origin_point n h) _ (origin_test j n)
  exact ⟨u,(a+b)^2,pow_ne_zero _ n,by rw [map_pow],ht_origin ha hb h⟩

theorem star_back (h : star a∣star b) : a∣b := by
  obtain ⟨w,f⟩ := h
  exact ⟨star w,by simpa only [star_mul,star_star,mul_comm] using congrArg star f⟩

theorem small_comparable (done : ∀ j, Final j)
    (ha : N a≤2^418) (hb : N b≤2^418) (p : IsCoprime a b)
    (nz : z≠0) (e : a^5+b^5=z^3) : a∣b ∨ b∣a := by
  have n : a+b≠0 := by
    intro f
    apply pow_ne_zero 3 nz
    rw [←e,eq_neg_of_add_eq_zero_left f];ring
  obtain ⟨d,l,f⟩ := factor_fifth p e
  rcases l with rfl|rfl|rfl|rfl
  · exact compare5 (j:=.plain) done n ha hb f
  · exact compare5 (j:=.both) done n ha hb f
  · exact compare5 (j:=.split) done n ha hb f
  have c := compare5 (j:=.split) done (a:=star a) (b:=star b)
    (by rw [←star_add];exact star_ne_zero.mpr n) (by rw [N_star];exact ha)
    (by rw [N_star];exact hb) f.conj
  exact c.imp star_back star_back

#print axioms small_comparable
end GB355.Isogeny
