import GBSharper
import GBHighMasks
import GBSector
import Mathlib.Tactic.IntervalCases

namespace GaussCloser
open GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 4000

lemma high_window {n S T : ℕ} (hn : 107 ≤ n) (ht : 2 ≤ T) (h : Windows S T n) :
    T = 2 ∧ n < 124 ∧ S ≤ 28526 := by
  have h2 : 2^n ≤ T^n := Nat.pow_le_pow_left ht n
  have low := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans h2
  unfold Windows at h
  split at h
  next he =>
    rcases h with ⟨_,sb,t⟩|⟨_,_,t⟩
    · have lim : n < 124 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h2.trans_lt t)
      refine ⟨?_,lim,sb⟩
      by_contra! ne
      have h3 : 3^107 ≤ T^n := (Nat.pow_le_pow_left (show 3 ≤ T by omega) 107).trans
        (Nat.pow_le_pow_right (by omega) hn)
      exact t.not_ge ((by decide +kernel : 2^124 ≤ 3^107).trans h3)
    · exact (t.not_ge ((by decide +kernel : 2^106 ≤ 2^107).trans low)).elim
  next he =>
    have h3 : 3^107 ≤ T^n := (Nat.pow_le_pow_left (show 3 ≤ T by omega) 107).trans
      (Nat.pow_le_pow_right (by omega) hn)
    rcases h with ⟨_,_,t⟩|⟨_,_,t⟩
    · exact (t.not_ge ((by decide +kernel : 2^531 ≤ (3^107)^4).trans
        (Nat.pow_le_pow_left h3 4))).elim
    · exact (t.not_ge ((by decide +kernel : 2^108 ≤ 3^107).trans h3)).elim

lemma unique_two {c : GaussianInt} (h : c.norm.natAbs = 2)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) : c = gauss 1 1 := by
  obtain ⟨r,i⟩ := GBCrowdBounds.coordinates c h.le (by decide : 2 < (1+1)^2)
  have hh : c.re ^ 2 + c.im ^ 2 = (2 : ℤ) := by
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg c)] at h'
    simp only [Zsqrtd.norm_def,Nat.cast_ofNat] at h'
    linear_combination h'
  have r' : c.re = 0 ∨ c.re = 1 := by omega
  have i' : c.im = 0 ∨ c.im = 1 := by omega
  rcases r' with hr|hr <;> rcases i' with hi|hi <;> norm_num [hr,hi] at hh
  ext <;> simp [hr,hi,gauss]

theorem upper_sector {a b c : GaussianInt} {n : ℕ} (hp : n.Prime) (hn : 107 ≤ n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    a ^ 3 + b ^ 5 ≠ c ^ n := by
  intro eq
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨ct,lim,cap⟩ := high_window hn hc (windows (by omega) odd ha hb hc ab ac bc eq)
  rw [unique_two ct sec] at eq
  have cases : n = 107 ∨ n = 109 ∨ n = 113 := by
    interval_cases n <;> first | omega | exact (absurd hp (by decide +kernel))
  rcases cases with rfl|rfl|rfl
  · exact no107 cap eq
  · exact no109 cap eq
  · exact no113 cap eq

/-- No size bound or sector is required on the input. -/
theorem upper {a b c : GaussianInt} {n : ℕ} (hp : n.Prime) (hn : 107 ≤ n)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c) :
    a ^ 3 + b ^ 5 ≠ c ^ n := by
  intro eq
  have s : GaussianBeal.Solution a b c 3 5 n :=
    ⟨ha,hb,hc,by decide,by decide,by omega,ab,ac,bc,eq⟩
  obtain ⟨_,_,_,h,sec⟩ := GaussianBeal.Crowd.sectorFifth s
  exact upper_sector hp hn h.ha h.hb h.hc h.ab h.ac h.bc sec h.eqn

#print axioms upper
#print axioms upper_sector
end GaussCloser
