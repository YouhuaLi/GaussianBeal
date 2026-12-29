import TriSector
import TriTail
import TriHeight

namespace Tri
open GaussianBealOdd
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem ordered {a b c : G} {m n : Nat} (hm : 7 ≤ m) (hn : 7 ≤ n)
    (pm : m.Prime) (pn : n.Prime) (s : Solution a b c 7 m n)
    (le : N b ^ m ≤ N c ^ n) : False := by
  obtain ⟨a',c',b',s',le',sector⟩ := sectorPair (pn.odd_of_ne_two (by omega)) (swapPair s) le
  have t := swapPair s'
  have h := large (by decide) hm hn (by decide) pm pn t le'
  have lim : N c' ^ n < 2^77 :=
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by unfold cap; split <;> decide))
  exact finite hm hn pm pn t (lt_of_le_of_lt le' lim) lim sector

theorem solve {a b c : G} {l m n : Nat} (hl : 7 ≤ l) (lm : l ≤ m) (mn : m ≤ n)
    (pl : l.Prime) (pm : m.Prime) (pn : n.Prime) (s : Solution a b c l m n) : False := by
  by_cases h : l = 7
  · subst l
    rcases le_total (N b ^ m) (N c ^ n) with le|le
    · exact ordered lm (lm.trans mn) pm pn s le
    · exact ordered (lm.trans mn) lm pn pm (swapPair s) le
  have h11 : 11 ≤ l := by
    by_contra! t
    interval_cases l <;> first | contradiction | revert pl; decide
  have hm := h11.trans lm
  have hn := hm.trans mn
  have Y := boundPair hl hm hn pl pm pn s
  have X := boundPair (hl.trans lm) h11 hn pm pl pn (commute s)
  exact Tail.impossible h11 hm hn pl pm pn s X.1 Y.1 Y.2
#print axioms solve
end Tri

theorem Conjectures.GaussianBeal.LargePrimeTriple : (by
  classical
  exact ∀ p q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime p → Nat.Prime q → Nat.Prime r → 7 ≤ p → p ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ p + b ^ q ≠ c ^ r) := by
  intro p q r a b c
  dsimp only
  intro pp pq pr hp hpq hqr ha hb hc ab ac bc eq
  exact Tri.solve hp hpq hqr pp pq pr (a:=a) (b:=b) (c:=c)
    ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,eq⟩
#print axioms Conjectures.GaussianBeal.LargePrimeTriple
