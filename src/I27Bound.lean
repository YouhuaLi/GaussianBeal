import I27Fiber
import I27Local
import FifthSpectralBoundPart01

noncomputable section
namespace IsoThree
open GaussianBealOdd TwinDepth
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4200
variable {n k L : ℕ} {j τ : ℝ} {x y : G}

theorem embeddings (f : G →+* Qbar) : ∃ i, f = pair i := by
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_i f).trans (sq_i emb).symm)
  rcases h with h|h
  · exact ⟨true,Zsqrtd.hom_ext _ _ h⟩
  · refine ⟨false,Zsqrtd.hom_ext _ _ ?_⟩
    change f ii = emb (star ii)
    rwa [show star ii = -ii by decide,map_neg]

theorem family {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (ht : x-y ≠ 0) :
    Fiber.four.Family (fun i => pair i x) (fun i => pair i y) := by
  refine ⟨fun i => emb_ne _ hx,fun i => emb_ne _ hy,?_,by simp,?_⟩
  · intro i
    simpa only [map_sub,sub_ne_zero] using emb_ne (pair i) ht
  · intro σ i
    obtain ⟨j,he⟩ := embeddings (σ.comp (pair i))
    refine ⟨j, ?_⟩
    rw [map_div₀,← he]
    rfl

theorem hex_family (hx : x≠0) (hy : y≠0) (ht : x-y≠0) (opp : x≠ -y) :
    Fiber.three.Family (fun i => pair i x) (fun i => pair i y) := by
  have h := family hx hy ht
  refine ⟨h.x,h.y,h.xy,?_,h.map⟩
  intro _ i
  simpa only [map_sub,map_neg,sub_ne_zero] using emb_ne (pair i) (sub_ne_zero.mpr opp)

theorem simple_arch (F : Fiber) (f : G →+* ℂ) {x y : G} {L : ℕ} (hl : 0<L)
    (hx : x≠0) (hxL : N x≤L) (hyL : N y≤L) :
    F.arch (f x) (f y) ≤ log 2 + log L / F.d := by
  have p : 0<(L:ℝ) := by exact_mod_cast hl
  have aux (z : G) (h : N z≤L) : ‖f z‖ ^ (2/F.d) ≤ (L:ℝ)^(1/F.d) := by
    have w : ‖f z‖ ^ (2/F.d) = (N z:ℝ)^(1/F.d) := by
      rw [←square_norm f z,←rpow_natCast_mul (norm_nonneg _)]
      push_cast
      rw [←mul_div_assoc,mul_one]
    rw [w]
    exact rpow_le_rpow (by positivity) (by exact_mod_cast h) (by have := F.d_pos;positivity)
  unfold Fiber.arch
  rw [show log (L:ℝ)/F.d = log ((L:ℝ)^(1/F.d)) by rw [log_rpow p]; ring,
      ←log_mul (by norm_num) (by positivity),two_mul]
  exact log_le_log (by have := norm_pos_iff.mpr (emb_ne f hx);positivity)
    (add_le_add (aux x hxL) (aux y hyL))

theorem sum_saving (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) {t : G} (ht : t ≠ 0) :
    (Fintype.card Bool : ℝ) * saving j τ p (((N t).factorization p.val : ℝ) / 2) ≤
      ∑ i : Bool, saving j τ p (padVal (σ (pair i t))) := by
  have he := sum_val (σ.comp emb) t ht
  rw [Fintype.sum_bool,Fintype.card_bool]
  change (↑(2:ℕ) : ℝ) * saving j τ p _ ≤ saving j τ p (padVal ((σ.comp emb) t)) +
    saving j τ p (padVal ((σ.comp emb) (star t)))
  unfold saving
  push_cast
  rw [← he]
  exact le_of_eq (by ring)

theorem hex_comparison (P : Mode n j)
    (hx : x≠0) (hy : y≠0) (ht : x-y≠0) (opp : x≠ -y) (hc : IsCoprime x y)
    (fx : Deep 3 x) (fy : Deep 3 y) (ft : Deep n (x-y))
    (hl : 0<L) (hxl : N x≤L) (hyl : N y≤L)
    (big : 9 ≤ log 2 + log L / 3) :
    j * (log (N (x-y)) / 2) - cost5 * log 2 ≤
      log 2 + log L / 3 + 2.2792 := by
  have g := global_of_spectral @Spectral.inequality localBridge
  have hs : HasPrimeSum (fun p => saving j cost5 p (((N (x-y)).factorization p.val : ℝ)/2))
      (j * (log (N (x-y)) / 2) - cost5 * log 2) := by
    simpa only [saving,Nat.cast_ofNat] using
      (((HasPrimeSum.factorization (N (x-y))).div_const 2).const_mul j).sub
        (HasPrimeSum.single Nat.prime_two cost5)
  refine le_trans (Fiber.boundIsoFamily g P.valid (hex_family hx hy ht opp)
    hs big ?_ ?_) (add_le_add le_rfl hex_expense)
  · intro σ i
    have hh := simple_arch Fiber.three (σ.comp (pair i)) hl hx hxl hyl
    rw [Fiber.d_three] at hh
    exact hh
  intro p σ
  exact ⟨fun i => saving j cost5 p (padVal (σ (pair i (x-y)))),
    fun i => hex_input (p:=p) (σ.comp (pair i)) P hx hy ht hc fx fy ft, sum_saving p σ ht⟩

/-- A test for a term whose norm is at least a quarter of the peak. -/
structure Threshold (k : ℕ) (rate d fee : ℝ) : Prop where
  pos : 0<rate
  slope : 1/d≤rate/2
  tall : 9≤log 2 + k*log 2/d
  strict : fee+(1+rate)*log 2 < (rate/2-1/d)*(k*log 2)

theorem cut5 : Threshold 2088 0.67257 3 (2.2792+cost5*log 2) := by
  unfold cost5
  constructor <;> push_cast <;> linarith only [log_two_gt_d9,log_two_lt_d9]

variable {r d fee : ℝ} {s t u : G} {a b c : ℕ}

theorem below (C : Threshold k r d fee) (hd : 0<d)
    (ns : s≠0) (m : L≤4*N s)
    (cmp : 0<L → 9≤log 2 + log L / d →
      r*(log (N s)/2) ≤ log 2 + log L/d + fee) : L < 2^k := by
  by_contra! h
  have hl : 0<L := lt_of_lt_of_le (by positivity) h
  have lo : (k:ℝ)*log 2 ≤ log L := by
    have t := log_le_log (by positivity : (0:ℝ)<2^k) (show (2:ℝ)^k≤L by exact_mod_cast h)
    rwa [log_pow] at t
  have big := C.tall.trans (add_le_add le_rfl (div_le_div_of_nonneg_right lo hd.le))
  have ns' : 0 < (N s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (norm_ne ns)
  have q := log_le_log (show (0:ℝ)<L by exact_mod_cast hl) (show (L:ℝ)≤2^2 * N s by
    norm_num;exact_mod_cast m)
  rw [log_mul (by positivity) ns'.ne',log_pow] at q
  push_cast at q
  have low := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr C.slope)
  have up := mul_le_mul_of_nonneg_left q C.pos.le
  have stop := cmp hl big
  rw [show log (L:ℝ)/d = (1/d)*log L by ring] at stop
  linarith only [stop,low,up,C.strict]

theorem compare (hx : x≠0) (hy : y≠0) (ny : 2 ≤ N y)
    (hc : IsCoprime x y) (fx : Deep 3 x) (fy : Deep 3 y) (ft : Deep 5 (x-y))
    (ht : x-y ≠ 0) (hxl : N x≤L) (hyl : N y≤L) (big : L≤4*N (x-y)) : L<2^2088 := by
  have opp : x ≠ -y := by
    intro h
    exact ((nontrivial_iff _).mp ny).2 (hc.isUnit_of_dvd' (by rw [h];simp) dvd_rfl)
  apply below cut5 (by norm_num) ht big
  intro hl high
  have cmp := hex_comparison mode5 hx hy ht opp hc fx fy ft hl hxl hyl high
  linarith only [cmp]

theorem bounded {a b c : G} (ha : 2≤N a) (hb : 2≤N b) (hc : 2≤N c)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (he : a^3+b^5=c^5) :
    N b≤2^418 ∧ N c≤2^418 := by
  have na := ((nontrivial_iff _).mp ha).1
  have nb := ((nontrivial_iff _).mp hb).1
  have nc := ((nontrivial_iff _).mp hc).1
  let L := 4*max (N (b^5)) (N (c^5))
  have am : N (a^3) ≤ L := by
    rw [show a^3=c^5 + -(b^5) by linear_combination he]
    have h := estimate_sum (c^5) (-(b^5))
    rw [N_neg] at h
    unfold L
    omega
  have bh : 2 ≤ N (b^5) := by rw [N_pow]; exact hb.trans (Nat.le_self_pow (by decide) _)
  have ch : 2 ≤ N (c^5) := by rw [N_pow]; exact hc.trans (Nat.le_self_pow (by decide) _)
  have h : L<2^2088 := by
    rcases le_total (N (b^5)) (N (c^5)) with z|z
    · have eq : a^3 - -(b^5) = c^5 := by rw [sub_neg_eq_add,he]
      apply compare (pow_ne_zero 3 na) (neg_ne_zero.mpr (pow_ne_zero 5 nb))
        (by rw [N_neg]; exact bh) (ab.pow_left.pow_right.neg_right)
        (deep_pow a le_rfl) (deep_pow b (by decide : 3 ≤ 5)).neg
        (by rw [eq];exact deep_pow c le_rfl)
        (by rw [eq];exact pow_ne_zero _ nc) am
      · rw [N_neg];unfold L;omega
      rw [eq];unfold L;omega
    · have eq : c^5 - a^3 = b^5 := by linear_combination -he
      apply compare (pow_ne_zero 5 nc) (pow_ne_zero 3 na)
        (by rw [N_pow]; exact ha.trans (Nat.le_self_pow (by decide) _)) ac.symm.pow_left.pow_right
        (deep_pow c (by decide)) (deep_pow a le_rfl)
        (by rw [eq];exact deep_pow b le_rfl) (by rw [eq];exact pow_ne_zero _ nb)
        (by unfold L;omega) am
      rw [eq];unfold L;omega
  have small (z : G) (hz : N (z^5) ≤ L) : N z ≤ 2^418 := by
    rw [N_pow] at hz
    apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
    rw [←pow_mul]
    exact (hz.trans h.le).trans (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨small _ (by unfold L;omega),small _ (by unfold L;omega)⟩

#print axioms bounded
end IsoThree
