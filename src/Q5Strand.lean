import Q5Support
import Mathlib.Algebra.QuadraticAlgebra.Basic

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

section
variable {A : Type} [CommRing A]

def strand (w u : A) := Ideal.span {w,u}

lemma pow_sup_single (I J : Ideal A) (n : ℕ) :
    (I ⊔ J)^n ≤ I ⊔ J^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine (Ideal.mul_mono ih le_rfl).trans ?_
    rw [Ideal.sup_mul,Ideal.mul_sup (J^n)]
    exact sup_le (Ideal.mul_le_left.trans le_sup_left)
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

theorem strand_low {w u : A} (h : w∣30*u^5) :
    Ideal.span {(30:A)}*(strand w u)^5 ≤ Ideal.span {w} := by
  rw [strand,Ideal.span_insert]
  refine (Ideal.mul_mono le_rfl (pow_sup_single _ _ _)).trans ?_
  rw [Ideal.mul_sup,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton (30:A) (u^5)]
  exact sup_le Ideal.mul_le_right ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr h))

theorem strand_high {w q u : A} (h : u^5∣w*q)
    (c : (30:A)∈(Ideal.span {w^4,q}).radical) :
    ∃ n : ℕ, 30^n*w∈(strand w u)^5 := by
  obtain ⟨n,hn⟩ := c
  obtain ⟨a,b,hb⟩ := Ideal.mem_span_pair.mp hn
  have hw : w∈strand w u := Ideal.subset_span (by simp)
  have hu : u∈strand w u := Ideal.subset_span (by simp)
  obtain ⟨v,hv⟩ := h
  refine ⟨n,?_⟩
  rw [←hb,show (a*w^4+b*q)*w=a*w^5+b*(w*q) by ring,hv]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hw 5))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu 5)))

lemma fifth_mono {I J : Ideal A} (h : I ≤ J) (n : ℕ) : I^n ≤ J^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h

section
variable [StarRing A]

lemma conj_strand {w u x : A} (hx : x∈strand w u) :
    star x∈strand (star w) (star u) := by
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hx
  refine Ideal.mem_span_pair.mpr ⟨star a,star b,?_⟩
  rw [star_add,star_mul,star_mul]
  ring

def both (w u : A) := strand w u * strand (star w) (star u)

lemma conj_both {w u x : A} (hx : x ∈ both w u) : star x ∈ both w u := by
  unfold both at *
  refine Submodule.mul_induction_on (C:=fun z => star z∈both w u) hx ?_ ?_
  · intro a ha b hb
    rw [star_mul]
    have h := conj_strand hb
    rw [star_star,star_star] at h
    exact Ideal.mul_mem_mul h (conj_strand ha)
  · intro a b ha hb;rw [star_add];exact add_mem ha hb

lemma both_low {w u : A} (h : w∣30*u^5) {x : A} (hx : x∈both w u) :
    w*star w ∣ 30^2*x^5 := by
  have h' : star w ∣ 30*star u^5 := by
    obtain ⟨v,hv⟩ := h
    refine ⟨star v,?_⟩
    simpa [star_mul,star_pow,mul_comm] using congrArg star hv
  have g := Ideal.mul_mono (strand_low h) (strand_low h')
  rw [mul_mul_mul_comm,←sq,Ideal.span_singleton_pow,←mul_pow,
    Ideal.span_singleton_mul_span_singleton] at g
  apply Ideal.mem_span_singleton.mp
  exact g (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.pow_mem_pow hx 5))

lemma both_high {w u q : A} (h : u^5∣w*q)
    (c : (30:A)∈(Ideal.span {w^4,q}).radical) :
    ∃ n : ℕ, 30^n*(w*star w)∈(both w u)^5 := by
  obtain ⟨n,hn⟩ := strand_high h c
  have cn : ∀ (k : ℕ) (x : A), x ∈ (strand w u)^k → star x∈(strand (star w) (star u))^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx ⊢
      refine Submodule.mul_induction_on (C:=fun z => star z∈(strand (star w) (star u))^k * strand (star w) (star u)) hx ?_ ?_
      · intro a ha b hb
        rw [star_mul,mul_comm (star b)]
        exact Ideal.mul_mem_mul (ih _ ha) (conj_strand hb)
      · intro a b ha hb;rw [star_add];exact add_mem ha hb
  have h' : 30^n*star w∈(strand (star w) (star u))^5 := by
    simpa [star_mul,star_pow,mul_comm] using cn _ _ hn
  refine ⟨n+n,?_⟩
  rw [both,mul_pow,pow_add,mul_mul_mul_comm]
  exact Ideal.mul_mem_mul hn h'
end
end

end GB33.Quintic
