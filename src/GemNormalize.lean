import GemLink
import GemScan
import GemSector

namespace Gem
open GaussianBealOdd Zsqrtd
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {a b c t : G} {k : ℕ}

theorem rotated (s : Solution a b c 3 7 7) (hb : N b ^ 7 < 2^94) (hc : N c ^ 7 < 2^135)
    (hk : k=1 ∨ k=49) (hd : c-b=(k:G)*t^3)
    (u : G) (hu : N u = 1) (ht : 0 ≤ (u*t).im ∧ (u*t).im ≤ (u*t).re) : False := by
  have unit : IsUnit u := norm_eq_one_iff.mp hu
  have g : Solution (u^7*a) (u^3*b) (u^3*c) 3 7 7 := by
    refine ⟨by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.ha,
      by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.hb,
      by simpa only [N_mul,N_pow,hu,one_pow,one_mul] using s.hc,s.hx,s.hy,s.hz,
      (isCoprime_mul_units_left (unit.pow 7) (unit.pow 3) _ _).mpr s.ab,
      (isCoprime_mul_units_left (unit.pow 7) (unit.pow 3) _ _).mpr s.ac,
      (isCoprime_mul_units_left (unit.pow 3) (unit.pow 3) _ _).mpr s.bc,?_⟩
    rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,show 7*3=3*7 by decide,←mul_add,s.eqn]
  refine finite validAll allLines g ?_ ?_ hk ?_ ht
  · simpa only [N_mul,N_pow,hu,one_pow,one_mul] using hb
  · simpa only [N_mul,N_pow,hu,one_pow,one_mul] using hc
  · rw [←mul_sub,hd]; ring

theorem normalized (s : Solution a b c 3 7 7) (hb : N b ^ 7 < 2^94) (hc : N c ^ 7 < 2^135)
    (hk : k=1 ∨ k=49) (hd : c-b=(k:G)*t^3) : False := by
  have starN (z : G) : N (star z) = N z := by
    apply Int.ofNat_inj.mp
    rw [N_cast, N_cast, re_star, im_star, neg_sq]
  have h := rotated s hb hc hk hd
  have h' := rotated (conjugatePair s) (by rwa [starN]) (by rwa [starN]) hk
      (t:=star t) (by rw [←star_sub,hd,star_mul,star_pow,star_natCast,mul_comm])
  rcases t with ⟨x,y⟩
  have q : (0 ≤ y ∧ y ≤ x) ∨
      (0 ≤ -y ∧ -y ≤ x) ∨ (0 ≤ -y ∧ -y ≤ -x) ∨
      (0 ≤ y ∧ y ≤ -x) ∨ (0 ≤ -x ∧ -x ≤ y) ∨
      (0 ≤ -x ∧ -x ≤ -y) ∨ (0 ≤ x ∧ x ≤ -y) ∨
      (0 ≤ x ∧ x ≤ y) := by omega
  rcases q with e|e|e|e|e|e|e|e
  · exact h 1 (by decide) (by simpa using e)
  · exact h' 1 (by decide) (by simpa using e)
  · exact h (-1) (by decide) (by simpa using e)
  · exact h' (-1) (by decide) (by simpa using e)
  · exact h ⟨0,-1⟩ (by decide) (by simpa using e)
  · exact h' ⟨0,-1⟩ (by decide) (by simpa using e)
  · exact h ⟨0,1⟩ (by decide) (by simpa using e)
  · exact h' ⟨0,1⟩ (by decide) (by simpa using e)

theorem bounded (s : Solution a b c 3 7 7) (hb : N b ^ 7 < 2^94) (hc : N c ^ 7 < 2^135) : False := by
  obtain ⟨t,h|h⟩ := splitDifference s
  · exact normalized s hb hc (k:=1) (t:=t) (.inl rfl) (by simpa using h)
  · exact normalized s hb hc (k:=49) (t:=t) (.inr rfl) (by simpa using h)
#print axioms bounded
end Gem
