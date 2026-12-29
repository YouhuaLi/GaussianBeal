import I27Slope

noncomputable section
namespace IsoThree
open GaussianBealOdd TwinDepth
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {p : Nat.Primes} {n : ℕ} {j : ℝ}
theorem hex_active (hp : p.val=2) (P : Mode n j) {r : PadicAlgCl p.val} {m : ℝ}
    (h : JBound (r-1) m (m-1)) (lo : 2≤ m) (gap : m=2 ∨ 2.5≤ m) :
    Shape.hex.Local p Fiber.three.q r (j*(m+0.5)-cost5) := by
  have le := mul_le_mul_of_nonneg_right P.hi (show 0≤ m+0.5 by linarith)
  unfold cost5
  have step (d a : ℝ) (hd : 0≤d) (hu : d≤1) (fit : m*d≤ m-1)
      (ok : a ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 d)
      (pay : j*(m+0.5)-1.2≤ m*a) :
      Shape.hex.Local p Fiber.three.q r (j*(m+0.5)-1.2) := by
    refine Shape.Local.scaled true m d a h ?_ ?_ hd hu ?_ ?_ ok ?_
    all_goals norm_num [Shape.depth,Shape.vf,Shape.vd,Shape.wild,Shape.n,hp] <;> linarith
  rcases gap with e|e
  · apply step (1/2) 0.3290 (by norm_num) (by norm_num) (by linarith) _ (by linarith)
    exact score_floor (by norm_num) (by norm_num)
  rcases le_total m 3 with u|u
  · apply step (3/5) 0.4815 (by norm_num) (by norm_num) (by linarith) _ (by linarith)
    exact score_floor (by norm_num) (by norm_num)

  rcases le_total m 5 with v|v
  · apply step (2/3) 0.5609 (by norm_num) (by norm_num) (by linarith) _ (by linarith)
    exact score_floor (by norm_num) (by norm_num)
  apply step (4/5) 0.67257 (by norm_num) (by norm_num) (by linarith) fifth_score (by linarith)

variable (f : G →+* PadicAlgCl p.val) {x y : G}

private theorem unramified_value (hp : p.val = 2) {z : G} (hz : z ≠ 0)
    (h : ¬2 ∣ N z) : padVal (f z) = 0 := by
  have he := sum_val f z hz
  rw [Nat.factorization_eq_zero_of_not_dvd (by rwa [hp]),Nat.cast_zero] at he
  linarith [nonneg f _ hz,nonneg f (star z) (by simpa using hz)]

theorem half_integer (hp : p.val=2) {z : G} (hz : z≠0) :
    ∃ k : ℕ, padVal (f z) = k/2 := by
  by_cases e : 2 ∣ N z
  · obtain ⟨b,rfl⟩ := even_ram (a:=z) (by omega)
    have hb := right_ne_zero_of_mul hz
    have m : N b < N (ram*b) := by
      rw [N_mul,show N ram=2 by decide]
      have := norm_ne hb
      omega
    obtain ⟨n,r⟩ := half_integer hp hb
    have l := (val_ram f hp).mul (value f b hb)
    rw [←map_mul] at l
    refine ⟨n+1,?_⟩
    rw [l.padVal,r]
    push_cast
    ring
  exact ⟨0,by rw [unramified_value f hp hz e];norm_num⟩
termination_by N z

theorem zero_when_close (hx : x≠0) (hy : y≠0) (_ht : x-y≠0)
    (cp : IsCoprime x y) (t : 0<padVal (f (x-y))) : padVal (f y)=0 := by
  have mn := coprime_min f hx hy cp
  by_cases k : padVal (f x)=padVal (f y)
  · rwa [k,min_self] at mn
  have a := (value f x hx).sub_of_ne (value f y hy) k
  rw [←map_sub,mn] at a
  linarith [a.padVal]

theorem abs_order (hx : x≠0) (hy : y≠0) (cp : IsCoprime x y) :
    |padVal (f x)-padVal (f y)| = padVal (f x)+padVal (f y) := by
  have mn := coprime_min f hx hy cp
  rcases le_total (padVal (f x)) (padVal (f y)) with a|a
  · rw [min_eq_left a] at mn
    rw [abs_of_nonpos (by linarith)];linarith
  rw [min_eq_right a] at mn
  rw [abs_of_nonneg (by linarith)];linarith

theorem deep3_pays (hp : p.val≠2) (hx : x≠0) (fx : Deep 3 x) :
    Fiber.three.Pays (f x) (padVal (f x)) 0 := by
  have k := jet f _ hx
  rw [wild_zero hp,add_zero] at k
  refine ⟨nonneg f _ hx,k,?_⟩
  rw [Fiber.d_three]
  rcases deep_gap f hp hx fx with a|a
  · exact ((integral f x).exact (value f x hx)).mono (by rw [wild_zero hp,a];norm_num)
  push_cast at a
  exact k.mono (by linarith)

theorem hex_two (hp : p.val=2) (P : Mode n j) (hx : x≠0) (hy : y≠0) (ht : x-y≠0)
    (cp : IsCoprime x y) (fx : Deep 3 x) (fy : Deep 3 y) (ft : Deep n (x-y)) :
    Shape.hex.Local p Fiber.three.q (f x/f y) (j*padVal (f (x-y))-cost5) := by
  by_cases et : 2 ∣ N (x-y)
  · have lo : 2.5≤padVal (f (x-y)) := by
      have u : (5:ℝ)≤ n := by exact_mod_cast P.lo
      linarith [dyadic_deep f hp ht ft et]
    have vy := zero_when_close f hx hy ht cp (by linarith)
    have close := (dyadic_jet f hp ht).div_loss (dyadic_jet f hp hy)
    rw [map_sub,sub_div,div_self (emb_ne f hy),vy,sub_zero,←map_sub] at close
    have m := half_integer f hp ht
    rw [←show padVal (f (x-y))-0.5+0.5=padVal (f (x-y)) by ring]
    apply hex_active hp P (close.bound.mono (by linarith) (by linarith)) (by linarith)
    obtain ⟨k,e⟩ := m
    rcases (show k≤5 ∨ 6≤k by omega) with h|h
    · have : (k:ℝ)≤5 := by exact_mod_cast h
      left;linarith
    have : (6:ℝ)≤k := by exact_mod_cast h
    right;linarith
  have high : 1.5≤padVal (f x)+padVal (f y) := by
    have e := parity_add x (-y)
    rw [←sub_eq_add_neg,N_neg] at e
    rcases (show 2∣N x ∨ 2∣N y by omega) with e|e
    · have k := dyadic_deep f hp hx fx e
      push_cast at k
      linarith [nonneg f y hy]
    have k := dyadic_deep f hp hy fy e
    push_cast at k
    linarith [nonneg f x hx]
  rw [unramified_value f hp ht et,mul_zero]
  refine .inactive ((dyadic_jet f hp hx).div_loss (dyadic_jet f hp hy)) (by norm_num) ?_
  rw [abs_order f hx hy cp]
  norm_num [Shape.vd,Shape.wild,Shape.n,hp,cost5]
  linarith

theorem hex_input (P : Mode n j) (hx : x≠0) (hy : y≠0) (ht : x-y≠0)
    (cp : IsCoprime x y) (fx : Deep 3 x) (fy : Deep 3 y) (ft : Deep n (x-y)) :
    Fiber.three.Flexible (p:=p) n j (f x) (f y) (saving j cost5 p (padVal (f (x-y)))) := by
  by_cases hp : p.val=2
  · right
    intro a b ha hb
    change a^1=f x at ha
    change b^1=f y at hb
    rw [pow_one] at ha hb
    rw [ha,hb,saving,ite_eq_left hp,
        show Fiber.three.loss p.val=0 by simp [Fiber.loss,Fiber.s,Shape.vd,Shape.wild,Shape.n,hp],
        sub_zero,Shape.padMin,coprime_min f hx hy cp,mul_zero]
    exact ⟨hex_two f hp P hx hy ht cp fx fy ft,rfl⟩
  have k := jet f _ ht
  rw [wild_zero hp,add_zero] at k
  left
  exact .mk (deep3_pays f hp hx fx) (deep3_pays f hp hy fy) (coprime_min f hx hy cp)
    (by rwa [←map_sub]) (deep_gap f hp ht ft) le_rfl (by simp [saving,hp])


#print axioms hex_input
end IsoThree
