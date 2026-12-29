import GBQuartic

/- Full reduction, including both positions of two fourth powers.
   No numerical height estimate is assumed in this file. -/
namespace GaussianBeal.Crowd

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def Ban (p q r : ℕ) : Prop := ∀ a b c : G, ¬ Solution a b c p q r

def Row (p q r : ℕ) : Prop :=
  ∃ a b c : G, Solution a b c p q r ∨ Solution b c a q r p ∨ Solution c a b r p q

def Coverage : Prop :=
  (∀ r : ℕ, r.Prime → 5 ≤ r → Ban 4 4 r ∧ Ban r 4 4) ∧
  (∀ p q r : ℕ, Reduced p → Reduced q → r.Prime → 5 ≤ r →
    p ≤ q → q ≤ r → (p ≠ 4 ∨ q ≠ 4) → Ban p q r)

variable {a b c : G} {p q r x y z : ℕ}

theorem Row.swap (h : Row p q r) : Row q p r := by
  obtain ⟨a,b,c,h|h|h⟩ := h
  · exact ⟨b,a,c,.inl h.swap⟩
  · exact ⟨b,a,c,.inr (.inr h.swap)⟩
  exact ⟨b,a,c,.inr (.inl h.swap)⟩

theorem Row.turn (h : Row p q r) : Row q r p := by
  obtain ⟨a,b,c,h|h|h⟩ := h
  · exact ⟨b,c,a,.inr (.inr h)⟩
  · exact ⟨b,c,a,.inl h⟩
  exact ⟨b,c,a,.inr (.inl h)⟩

theorem shift (s : Solution b c a q r p) (o : Odd q ∨ Odd p) (hr : Odd r) :
    ∃ u v w, Solution u v w p q r := by
  rcases o with h|h
  · refine ⟨a,-b,c,s.hc,by rw [N_neg]; exact s.ha,s.hb,s.hz,s.hx,s.hy,
      s.ac.symm.neg_right,s.bc.symm,s.ab.neg_left,?_⟩
    rw [h.neg_pow]
    linear_combination -s.eqn
  refine ⟨-a,b,-c,by rw [N_neg]; exact s.hc,s.ha,by rw [N_neg]; exact s.hb,
    s.hz,s.hx,s.hy,s.ac.symm.neg_left,s.bc.symm.neg_left.neg_right,s.ab.neg_right,?_⟩
  rw [h.neg_pow,hr.neg_pow]
  linear_combination s.eqn

theorem orient (row : Row p q r) (odd : Odd p ∨ Odd q) (hr : Odd r) :
    ∃ u v w, Solution u v w p q r := by
  obtain ⟨a,b,c,h|h|h⟩ := row
  · exact ⟨a,b,c,h⟩
  · exact shift h odd.symm hr
  obtain ⟨u,v,w,s⟩ := shift h.swap odd hr
  exact ⟨v,u,w,s.swap⟩

private theorem odd_of (hp : Reduced p) (ne : p ≠ 4) : Odd p := by
  rcases hp with rfl|rfl|⟨prime,h⟩
  · decide
  · exact (ne rfl).elim
  exact prime.odd_of_ne_two (by omega)

private theorem sorted (t : Coverage) (hp : Reduced p) (hq : Reduced q)
    (hr : Reduced r) (pq : p ≤ q) (qr : q ≤ r) (hi : 5 ≤ r) (row : Row p q r) : False := by
  have prime : r.Prime := by
    rcases hr with rfl|rfl|⟨v,_⟩
    · omega
    · omega
    exact v
  by_cases both : p = 4 ∧ q = 4
  · obtain ⟨rfl,rfl⟩ := both
    obtain ⟨sum,diff⟩ := t.1 r prime hi
    obtain ⟨a,b,c,h|h|h⟩ := row
    · exact sum a b c h
    · exact diff c b a h.swap
    exact diff c a b h
  have gap : p ≠ 4 ∨ q ≠ 4 := by omega
  have odd : Odd p ∨ Odd q := gap.imp (odd_of hp) (odd_of hq)
  obtain ⟨a,b,c,s⟩ := orient row odd (prime.odd_of_ne_two (by omega))
  exact t.2 p q r hp hq prime hi pq qr gap a b c s

private theorem small (s : Solution a b c x y z) (lo : x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4) :
    Helenius a b c x y z := by
  have := s.hx
  have := s.hy
  have := s.hz
  by_cases k : (x = 3 ∧ y = 3 ∧ z = 4) ∨ (x = 3 ∧ y = 4 ∧ z = 3) ∨
      (x = 4 ∧ y = 3 ∧ z = 3)
  · exact Five.all_positions s k
  by_cases d : x = 3 ∧ y = 3 ∧ z = 3
  · obtain ⟨rfl,rfl,rfl⟩ := d
    exact (Cubic.no_333 s).elim
  by_cases f : x = 4 ∧ y = 4 ∧ z = 4
  · obtain ⟨rfl,rfl,rfl⟩ := f
    exact (Quartic.no_444 (counterexample_iff.mpr s)).elim
  exact (Cubic.no_344_multiples (by omega) (counterexample_iff.mpr s)).elim

theorem sufficesForAll (t : Coverage) : Classification := by
  have complete : Uniqueness := by
    apply uniqueness_iff_reduced.mpr
    intro a b c x y z hx hy hz s
    by_cases lo : x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4
    · exact small s lo
    have row : Row x y z := ⟨a,b,c,.inl s⟩
    exfalso
    rcases le_total x y with xy|yx
    · rcases le_total y z with yz|zy
      · exact sorted t hx hy hz xy yz (by omega) row
      rcases le_total x z with xz|zx
      · exact sorted t hx hz hy xz zy (by omega) row.swap.turn
      exact sorted t hz hx hy zx xy (by omega) row.turn.turn
    rcases le_total x z with xz|zx
    · exact sorted t hy hx hz yx xz (by omega) row.swap
    rcases le_total y z with yz|zy
    · exact sorted t hy hz hx yz zx (by omega) row.turn
    exact sorted t hz hy hx zy yx (by omega) row.swap.turn.turn
  exact fun a b c x y z =>
    ⟨fun h => complete a b c x y z (counterexample_iff.mp h), Helenius.counterexample⟩

theorem impossible (h : Classification) (s : Solution a b c x y z)
    (big : 5 ≤ x ∨ 5 ≤ y ∨ 5 ≤ z) : False := by
  have u := (h a b c x y z).mp (counterexample_iff.mpr s)
  unfold Helenius at u
  omega

theorem exactCover : Coverage ↔ Classification := by
  refine ⟨sufficesForAll,fun h => ⟨?_,?_⟩⟩
  · intro r _ hi
    exact ⟨fun _ _ _ s => impossible h s (.inr (.inr hi)),
      fun _ _ _ s => impossible h s (.inl hi)⟩
  exact fun _ _ _ _ _ _ hi _ _ _ _ _ _ s => impossible h s (.inr (.inr hi))

#print axioms exactCover
end GaussianBeal.Crowd
