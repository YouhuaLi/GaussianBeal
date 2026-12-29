import GBLineCore
import Conjectures.Erdos.Oai14Beal.TwoCubesPart01
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import FifthCyclicPart02
import FifthCyclicPart03
import FifthPairPart01
import FifthSpectralBoundPart01

/- Only the two-cubes and bulk families of the integer theorem are required
   for a cube, a fifth power, and an arbitrary odd power. -/
namespace GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem integer {n : ℕ} (hn : 3 ≤ n) (odd : Odd n) : Exclude 3 5 n := by
  intro a b c s
  have height := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨p,pr,div⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have two : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
  obtain ⟨d,ed⟩ := div
  rw [ed, Nat.mul_comm p d, pow_mul] at s
  by_cases three : p = 3
  · subst p
    exact exclude33k height (k := 5) (by decide) le_rfl s.acb
  have f : 5 ≤ p := by
    have h := pr.two_le
    have ne : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    omega
  exact Pair.exclude (rationalBounds height) (degreeSix_of_global height)
    (degreeTwelve_of_global height) (i := 3) (j := 5) (k := p)
    ⟨le_rfl,.inl (by decide)⟩ ⟨by decide,.inl (by decide)⟩ ⟨by omega,.inl pr⟩
    (by decide) f (.inr le_rfl) s

theorem cop_mag {u v : ℤ} {w : G} (cp : IsCoprime ((u:G)*w) ((v:G)*w)) :
    Nat.Coprime u.natAbs v.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp pu pv
  have unit := cp.isUnit_of_dvd' (div_cast pu) (div_cast pv)
  have val : N (p:G)=1 := Zsqrtd.norm_eq_one_iff.mpr unit
  have sq : N (p:G)=p^2 := by simpa using int_norm p
  nlinarith [hp.two_le]

theorem not_parallel {a b c : G} {n : ℕ} (s : Solution a b c 3 5 n) (oz : Odd n) :
    ¬Parallel (a^3) (b^5) := by
  intro par
  obtain ⟨w,d,e,u,g,i,j⟩ := line s par
  obtain ⟨r,hr,f⟩ := odd_length s.ha (by decide : Odd 3) (length_eq g u)
  obtain ⟨t,ht,k⟩ := odd_length s.hb (by decide : Odd 5) (length_eq i u)
  obtain ⟨v,hv,l⟩ := odd_length s.hc oz (length_eq j u)
  have ab : IsCoprime (a^3) (b^5) := s.ab.pow_left.pow_right
  have bc : IsCoprime (b^5) (c^n) := s.bc.pow_left.pow_right
  have ac : IsCoprime (a^3) (c^n) := s.ac.pow_left.pow_right
  rw [g,i] at ab
  rw [i,j] at bc
  rw [g,j] at ac
  have A := cop_mag ab
  have B := cop_mag bc
  have C := cop_mag ac
  rw [f,k] at A
  rw [k,l] at B
  rw [f,l] at C
  exact integer s.hz oz (a := r) (b := t) (c := v)
    ⟨pow_pos hr _,pow_pos ht _,pow_pos hv _,A,B,C,by omega⟩

theorem area_of_fifth {a b c : GaussianInt} {z : ℕ}
    (hz : 3 ≤ z) (oz : Odd z)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a^3 + b^5 = c^z) :
    (a^3).re * (b^5).im - (a^3).im * (b^5).re ≠ 0 := by
  have s : Solution a b c 3 5 z := ⟨ha,hb,hc,le_rfl,by decide,hz,ab,ac,bc,he⟩
  exact fun eq => not_parallel s oz (sub_eq_zero.mp eq)

#print axioms integer
#print axioms not_parallel
#print axioms area_of_fifth
end GaussianBealOdd
