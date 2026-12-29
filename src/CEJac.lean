import CEExtra
namespace FourthEleven
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {k : ℕ} {c p q : G} {f : Form}

def J (f : Form) (p q : G) : G :=
  (f.b^3 - 2*f.a*f.b*f.d)*p^3 - 3*f.a*f.d^2*p^2*q +
    3*(f.b^2*f.e - f.a*f.d*f.e - f.b*f.d^2)*p*q^2 +
    (f.b*f.d*f.e - f.d^3 - f.a*f.e^2)*q^3

theorem cross (f : Form) (p q r s : G) :
    (p*s-q*r)*(Disc f*(p*s-q*r)^2 + 3*H f p q*H f r s) =
      J f p q * V f r s - J f r s * V f p q := by
  unfold J Disc V H
  ring

theorem normMul (x y : G) : N (x*y) = N x * N y := by
  unfold N
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

theorem normCast (t : ℕ) : N (t : G) = t^2 := by
  unfold N
  rw [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two] <;> simp

theorem normSub (x y : G) : N (x-y) ≤ 2 * (N x + N y) := by
  have hp : N (x-y) + N (x+y) = 2 * (N x + N y) := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, N, GaussianInt.abs_natCast_norm]
    simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
    ring
  exact (Nat.le_add_right _ _).trans hp.le

def K (f : Form) (p q : G) := 2 * J f p q + (f.b*f.d+f.a*f.e)*V f p q

theorem jacSquare (f : Form) (p q : G) :
    K f p q ^2 = 4*H f p q ^3 + Disc f * V f p q ^2 := by
  unfold K J Disc V H
  ring

theorem jacCross (f : Form) (p q r s : G) :
    2*Disc f*(p*s-q*r)^3 =
      K f p q * V f r s - K f r s * V f p q - 6*H f p q*H f r s*(p*s-q*r) := by
  unfold K
  linear_combination 2 * cross f p q r s

theorem normPow (x : G) (i : ℕ) : N (x ^ i) = N x ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero];decide
  | succ i ih => rw [pow_succ,normMul,ih,←pow_succ]

theorem normNeg (x : G) : N (-x) = N x := by
  simp [N]

theorem normNonzero {x : G} (h : x ≠ 0) : 0 < N x := by
  unfold N
  have e := mt GaussianInt.norm_eq_zero.mp h
  omega

theorem normDvd {x y : G} (hy : y ≠ 0) (hd : x ∣ y) : N x ≤ N y := by
  obtain ⟨a,rfl⟩ := hd
  rw [normMul]
  exact Nat.le_mul_of_pos_right _ (normNonzero (right_ne_zero_of_mul hy))

theorem h_limit (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194) :
    N (H f p q) ≤ 2^68 := by
  have tt := normSub (H f p q ^ 3 + (c^k)^2*c) ((c^k)^2*c)
  rw [add_sub_cancel_right,normPow, normMul ((c^k)^2) c,normPow,normPow,←pow_mul (N c),←pow_succ (N c)] at tt
  have hh := h.energy
  by_contra! he
  have hh' := Nat.pow_le_pow_left he.le 3
  omega

theorem k_limit (h : Tight k c f p q) : N (K f p q) ≤ 2^103 := by
  have u := jacSquare f p q
  rw [h.dc,h.value,neg_sq,show 4*H f p q ^ 3+4*c*(c^k)^2 =
    4*(H f p q ^ 3+(c^k)^2*c) by ring] at u
  have j := congrArg N u
  rw [normPow,normMul, show N 4=16 by decide] at j
  have v := h.energy
  by_contra! t
  have l := Nat.pow_le_pow_left t.le 2
  omega
end FourthEleven
