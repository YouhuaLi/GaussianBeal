import CEFast
namespace FourthEleven.Code
open Candidates

def Span (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∀ x∈chunk i, Closed x

theorem batch (word len a b bits : ℕ) (h : check word len
    ((List.range' a (b-a)).flatMap chunk) bits = true) :
    Smaller word len → Span a b := by
  intro s i hl hu x hx
  exact sound s _ _ h x (List.mem_flatMap.mpr ⟨i,List.mem_range'_1.mpr (by omega),hx⟩)

theorem join {a b d : ℕ} (u : Span a b) (v : Span b d) : Span a d := by
  intro i hl hu
  rcases Nat.lt_or_ge i b with h|h
  · exact u i hl h
  · exact v i h hu

theorem combine {word len a b d : ℕ} (u : Smaller word len → Span a b)
    (v : Smaller word len → Span b d) : Smaller word len → Span a d :=
  fun h => join (u h) (v h)

theorem exclude {c p q : G} {f : Form} (h0 : 2≤N c) (hc : N c^11 <2^194)
    (hr : 0≤c.re) (hi : 0≤c.im) (ha : Reg f.a) (hb : Rep f.b f.a)
    (he : side (U2 f*orient f.a)=true) (h : Tight 5 c f p q) (all : Span 0 704000) : False := by
  have hm : N c≤203739 := by
    by_contra! e
    have b := Nat.pow_le_pow_left (show 203740≤N c from e) 11
    omega
  obtain ⟨i,lt,mem⟩ := complete c f p q h0 hm hr hi ha hb he h
  exact all i (Nat.zero_le _) lt _ mem p q h h0 hc
end FourthEleven.Code
