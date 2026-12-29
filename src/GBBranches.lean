import GBSpec
import GBSector

/- Each theorem below consumes only the displayed fields of the packet.
   The analytic inputs and previously solved cases are supplied by GBResources. -/
namespace GaussianBeal.Crowd
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

variable {a b c : G} {p q r : ℕ}

private theorem prime_cases (pr : Nat.Prime r) (lo : 5 ≤ r) :
    r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ 23 ≤ r := by
  by_cases hi : 23 ≤ r
  · omega
  interval_cases r <;> first | omega | exact absurd pr (by decide)

private theorem prime_start (pr : Nat.Prime r) (lo : 5 ≤ r) :
    r = 5 ∨ r = 7 ∨ 11 ≤ r := by
  have := prime_cases pr lo
  omega

private theorem bounded {t n k : ℕ} (lo : 2 ≤ t) (hi : t ^ n < 2 ^ k) : n < k :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left lo n).trans_lt hi)

theorem oddTriple (t : Packet) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (lo : 5 ≤ p) (l : p ≤ q) (u : q ≤ r) : Ban p q r := by
  intro a b c s
  by_cases h : 7 ≤ p
  · exact t.hLargePrimeTriple p q r a b c pp pq pr h l u s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  have five : p = 5 := by have := prime_start pp lo; omega
  subst p
  rcases prime_start pq l with rfl|rfl|large
  · exact t.hFiveFivePrime r a b c pr u s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  · exact t.hFiveSevenPrime r a b c pr u s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  exact t.hFiveLargePair q r a b c pq pr large u s.ha s.hb s.hc s.ab s.ac s.bc s.eqn

theorem oneFourth (t : Packet) (pq : q.Prime) (pr : r.Prime)
    (lo : 5 ≤ q) (u : q ≤ r) : Ban 4 q r := by
  intro a b c s
  by_cases big : 7 ≤ q
  · exact t.hFourPrimePair q r a b c pq pr big u s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  have five : q = 5 := by have := prime_start pq lo; omega
  subst q
  rcases prime_start pr u with rfl|rfl|large
  · exact t.hFourFiveFive a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  · exact t.hFourFiveSeven a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  exact t.hFourFiveLarge r a b c pr large s.ha s.hb s.hc s.ab s.ac s.bc s.eqn

theorem twoCubes (t : Packet) (pr : r.Prime) (lo : 5 ≤ r) : Ban 3 3 r := by
  intro a b c s
  have h : r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ 17 ≤ r := by
    have := prime_cases pr lo
    omega
  rcases h with rfl|rfl|rfl|rfl|large
  · exact t.hCubesFive a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  · exact t.hCubesSeven a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  · exact t.hCubesEleven a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  · exact t.hCubesThirteen a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  exact t.hCubesLarge r a b c pr large s.ha s.hb s.hc s.ab s.ac s.bc s.eqn

theorem cubeLarge (t : Packet) (pq : q.Prime) (pr : r.Prime)
    (lo : 7 ≤ q) (u : q ≤ r) : Ban 3 q r := by
  intro a b c s
  by_cases big : 11 ≤ q
  · exact t.hCubeLargePair q r a b c pq pr big u s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  have seven : q = 7 := by have := prime_start pq (by omega); omega
  subst q
  by_cases hi : 11 ≤ r
  · exact t.hCubeSevenLarge r a b c pr hi s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  have eq : r = 7 := by have := prime_start pr (by omega); omega
  subst r
  exact t.hCubeSevenSeven a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn

theorem klein (t : Packet) : Ban 3 4 5 := by
  intro a b c s
  exact t.hKleinFull a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn

theorem cubeFourth (v : VerifiedInputs) (t : Packet) (pr : r.Prime) (lo : 5 ≤ r) :
    Ban 3 4 r := by
  intro a b c s
  by_cases five : r = 5
  · subst r
    exact klein t a b c s
  have seven : 7 ≤ r := by have := prime_start pr lo; omega
  obtain ⟨bnd,cnd⟩ := v.fourth seven s
  rcases prime_cases pr lo with e|rfl|rfl|rfl|rfl|rfl|big
  · omega
  · rcases le_or_gt (N c) 31238 with h|h
    · exact t.hQuarticSevenLow a b c s.ha s.hb s.hc s.ab s.ac s.bc bnd cnd h s.eqn
    exact t.hQuarticSevenHigh a b c s.ha s.hb s.hc s.ab s.ac s.bc bnd cnd h s.eqn
  · exact t.hQuarticEleven a b c s.ha s.hb s.hc s.ab s.ac s.bc bnd cnd s.eqn
  · exact t.hQuarticThirteen a b c s.ha s.hb s.hc s.ab s.ac s.bc bnd cnd s.eqn
  · exact t.hQuarticSeventeen a b c s.ha s.hb s.hc s.ab s.ac s.bc bnd cnd s.eqn
  · exact t.hQuarticNineteen a b c s.ha s.hb s.hc s.ab s.ac s.bc bnd cnd s.eqn
  exact t.hQuarticTail r a b c pr big s.ha s.hb s.hc s.ab s.ac s.bc
    (bounded s.hc cnd) bnd cnd s.eqn

theorem cubeFifth (v : VerifiedInputs) (t : Packet) (pr : r.Prime) (lo : 5 ≤ r) :
    Ban 3 5 r := by
  intro a b c s
  by_cases five : r = 5
  · subst r
    exact t.hCubeFiveFive a b c s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  obtain ⟨a,b,c,s,sector⟩ := sectorFifth s
  have odd := pr.odd_of_ne_two (by omega)
  rcases prime_cases pr lo with e|rfl|rfl|rfl|rfl|rfl|big
  · contradiction
  · rcases le_or_gt (max (N b^5) (N c^7)) (2^85) with h|h
    · exact t.hQuinticSevenLow a b c s.ha s.hb s.hc s.ab s.ac s.bc h sector s.eqn
    rcases v.seven s with ⟨l,u⟩|⟨g,l,u⟩
    · exact t.hQuinticSevenInner a b c s.ha s.hb s.hc s.ab s.ac s.bc h l u sector s.eqn
    rcases le_or_gt (N b) 1825676 with lim|lim
    · exact t.hQuinticSevenInner a b c s.ha s.hb s.hc s.ab s.ac s.bc h lim
        (u.trans (by decide)) sector s.eqn
    exact t.hQuinticSevenGap a b c s.ha s.hb s.hc s.ab s.ac s.bc h g l u lim sector s.eqn
  · rcases le_or_gt (max (N b^5) (N c^11)) (2^90) with h|h
    · exact t.hQuinticElevenLow a b c s.ha s.hb s.hc s.ab s.ac s.bc h sector s.eqn
    rcases v.eleven s h with ⟨l,u⟩|⟨g,l,u⟩
    · exact t.hQuinticElevenInner a b c s.ha s.hb s.hc s.ab s.ac s.bc h l u sector s.eqn
    exact t.hQuinticElevenGap a b c s.ha s.hb s.hc s.ab s.ac s.bc h g l u sector s.eqn
  · rcases le_or_gt (max (N b^5) (N c^13)) (2^90) with h|h
    · exact t.hQuinticThirteenLow a b c s.ha s.hb s.hc s.ab s.ac s.bc h sector s.eqn
    rcases v.thirteen s h with ⟨l,u⟩|⟨g,l,u⟩
    · exact t.hQuinticThirteenInner a b c s.ha s.hb s.hc s.ab s.ac s.bc h l u sector s.eqn
    exact t.hQuinticThirteenGap a b c s.ha s.hb s.hc s.ab s.ac s.bc h g l u sector s.eqn
  · obtain ⟨l,pow,_⟩ := v.window le_rfl odd s
    have u : N c ≤ 226 := by
      by_contra! ne
      exact pow.not_ge ((by decide +kernel : 2^133 ≤ (227:ℕ)^17).trans (Nat.pow_le_pow_left ne 17))
    exact t.hResidualSeventeen a b c s.ha s.hb s.hc s.ab s.ac s.bc l u sector
      (v.split (.inl rfl) s) s.eqn
  · obtain ⟨l,pow,_⟩ := v.window (by decide) odd s
    have u : N c ≤ 127 := by
      by_contra! ne
      exact pow.not_ge ((by decide +kernel : 2^133 ≤ (128:ℕ)^19).trans (Nat.pow_le_pow_left ne 19))
    exact t.hResidualNineteen a b c s.ha s.hb s.hc s.ab s.ac s.bc l u sector
      (v.split (.inr rfl) s) s.eqn
  obtain ⟨l,pow,hi⟩ := v.window (by omega) odd s
  exact t.hQuinticTail r a b c pr big s.ha s.hb s.hc s.ab s.ac s.bc hi l pow sector s.eqn

theorem combine (v : VerifiedInputs) (t : Packet) : Coverage := by
  constructor
  · intro r pr lo
    constructor
    · exact fun a b c s => t.hFourthSum r a b c pr lo s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
    exact fun a b c s => t.hFourthDifference r a b c pr lo s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  intro p q r hp hq pr lo l u diff
  rcases hp with rfl|rfl|⟨pp,l5⟩
  · rcases hq with rfl|rfl|⟨pq,h⟩
    · exact twoCubes t pr lo
    · exact cubeFourth v t pr lo
    by_cases y : q = 5
    · subst q
      exact cubeFifth v t pr lo
    exact cubeLarge t pq pr (by have := prime_start pq h; omega) u
  · rcases hq with rfl|rfl|⟨pq,h⟩
    · omega
    · omega
    exact oneFourth t pq pr h u
  rcases hq with rfl|rfl|⟨pq,h⟩
  · omega
  · omega
  exact oddTriple t pp pq pr l5 l u

theorem completeUsing (v : VerifiedInputs) : Packet ↔ HeleniusUnique :=
  ⟨fun p => endpoint_iff.mpr (exactCover.mp (combine v p)),
    fun h => required (endpoint_iff.mp h)⟩

#print axioms completeUsing
end GaussianBeal.Crowd
