import GBPrelude
namespace GaussianBeal
set_option autoImplicit false

def Reduced (k : ℕ) : Prop := k = 3 ∨ k = 4 ∨ (k.Prime ∧ 5 ≤ k)

theorem exponent_factor (n : ℕ) (hn : 3 ≤ n) :
    ∃ d m : ℕ, Reduced d ∧ 0 < m ∧ n = m*d := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, hm⟩ := h3
    exact ⟨3,m,Or.inl rfl,by omega,hm.trans (mul_comm _ _)⟩
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, hm⟩ := h4
    exact ⟨4,m,Or.inr (Or.inl rfl),by omega,hm.trans (mul_comm _ _)⟩
  obtain ⟨k, hk, h2, hkn⟩ : ∃ k : ℕ, k ≠ 1 ∧ ¬ 2 ∣ k ∧ k ∣ n := by
    by_cases h : 2 ∣ n
    · obtain ⟨k, he⟩ := h
      exact ⟨k,by omega,by omega,⟨2,he.trans (mul_comm _ _)⟩⟩
    exact ⟨n,by omega,h,dvd_refl n⟩
  obtain ⟨d, hd, hdk⟩ := Nat.exists_prime_and_dvd hk
  have hdn := hdk.trans hkn
  have hd5 : 5 ≤ d := by
    have := hd.two_le
    by_contra! hlt
    interval_cases d
    · exact h2 hdk
    · exact h3 hdn
    · exact absurd hd (by decide)
  obtain ⟨m, hm⟩ := hdn
  have hm' : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  exact ⟨d,m,Or.inr (Or.inr ⟨hd,hd5⟩),by omega,hm.trans (mul_comm _ _)⟩


def Uniqueness : Prop :=
  ∀ a b c : G, ∀ x y z : ℕ, Solution a b c x y z → Helenius a b c x y z

def Classification : Prop :=
  ∀ a b c : G, ∀ x y z : ℕ, Counterexample a b c x y z ↔ Helenius a b c x y z

variable {k : ℕ}
theorem Reduced.ge (h : Reduced k) : 3 ≤ k := by
  unfold Reduced at h
  omega

def ReducedUniqueness : Prop :=
  ∀ a b c : G, ∀ x y z : ℕ, Reduced x → Reduced y → Reduced z →
    Solution a b c x y z → Helenius a b c x y z

theorem uniqueness_iff_reduced : Uniqueness ↔ ReducedUniqueness := by
  constructor
  · exact fun H a b c x y z _ _ _ => H a b c x y z
  intro H a b c x y z h
  obtain ⟨d,i,hd,hi,rfl⟩ := exponent_factor x h.hx
  obtain ⟨e,j,he,hj,rfl⟩ := exponent_factor y h.hy
  obtain ⟨f,k,hf,hk,rfl⟩ := exponent_factor z h.hz
  have hh := H _ _ _ d e f hd he hf (h.lower hi hj hk hd.ge he.ge hf.ge)
  exact hh.lift h.ha h.hb h.hc hi hj hk

end GaussianBeal

#print axioms GaussianBeal.uniqueness_iff_reduced
