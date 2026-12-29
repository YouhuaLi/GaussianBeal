import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

namespace GB355.Isogeny
open Ideal
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {R : Type*} [CommRing R] [IsDomain R] {A B I J K : Ideal R}
abbrev line (x : R) : Ideal R := Ideal.span {x}

def Twice (I : Ideal R) := ∃ x : R, x≠0 ∧ I^2=line x
def Above (I : Ideal R) := ∀ J : Ideal R, I≤J → Twice J

omit [IsDomain R] in
theorem divide_line {x : R} (h : I≤line x) : ∃ J : Ideal R, I=line x * J := by
  refine ⟨I.colon {x},?_⟩
  apply le_antisymm
  · apply Ideal.le_span_singleton_mul_iff.mpr
    intro y hy
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp (h hy)
    refine ⟨r,Submodule.mem_colon_singleton.mpr ?_,rfl⟩
    simpa [mul_comm] using hy
  apply Ideal.span_singleton_mul_le_iff.mpr
  intro y hy
  simpa [mul_comm] using Submodule.mem_colon_singleton.mp hy

theorem Twice.split (h : Twice I) (le : J≤I) : ∃ K, J=I*K := by
  obtain ⟨x,hx,e⟩ := h
  have l : I*J≤line x := by rw [←e,sq];gcongr
  obtain ⟨K,h⟩ := divide_line l
  refine ⟨K,(Ideal.span_singleton_mul_right_inj hx).mp ?_⟩
  change line x*J=line x*(I*K)
  calc
    line x*J = I*(I*J) := by rw [←e,sq,mul_assoc]
    _ = line x*(I*K) := by rw [h,mul_left_comm]

theorem Twice.cancel (h : Twice I) (e : I*J ≤ I*K) : J ≤ K := by
  obtain ⟨x,hx,z⟩ := h
  apply (Ideal.span_singleton_mul_right_mono hx).mp
  change line x*J≤line x*K
  rw [←z,sq,mul_assoc,mul_assoc]
  gcongr

theorem Twice.mul (h : Twice I) (g : Twice J) : Twice (I*J) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := g
  exact ⟨x*y,mul_ne_zero hx hy,by rw [mul_pow,e,f];exact Ideal.span_singleton_mul_span_singleton ..⟩

theorem Twice.top : Twice (⊤ : Ideal R) :=
  ⟨1,one_ne_zero,by simp [line,←Ideal.one_eq_top]⟩

theorem Above.mul (h : Above A) (g : Above B) : Above (A*B) := by
  intro I e
  let J := A⊔I
  have t : Twice J := h J le_sup_left
  obtain ⟨K,f⟩ := t.split (show I≤J from le_sup_right)
  have l : J*B≤I := by
    rw [show J=A+I by rfl,add_mul]
    exact sup_le e Ideal.mul_le_left
  have s : B≤K := t.cancel (l.trans_eq f)
  rw [f]
  exact t.mul (g K s)

theorem Above.pow2 (h : Above A) : Above (A^2) := by rw [sq];exact h.mul h

theorem Above.of_maximal (h : A.IsMaximal) (t : Twice A) : Above A := by
  intro J l
  by_cases e : A=J
  · exact e ▸ t
  rw [h.1.2 J (lt_of_le_of_ne l e)]
  exact Twice.top

theorem Twice.unscale {x : R} (hx : x ≠ 0) (h : Twice (line x*I)) : Twice I := by
  obtain ⟨y,hy,e⟩ := h
  have ex : line (x^2)*I^2=line y := by
    rw [mul_pow] at e
    simpa only [line,Ideal.span_singleton_pow] using e
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp
    (show y∈line (x^2) from (show line y≤line (x^2) by rw [←ex];exact Ideal.mul_le_left)
      (Ideal.mem_span_singleton_self y))
  refine ⟨z,right_ne_zero_of_mul (by rw [←hz];exact hy : x^2*z≠0),(Ideal.span_singleton_mul_right_inj (pow_ne_zero 2 hx)).mp ?_⟩
  change line (x^2)*I^2=line (x^2)*line z
  rw [ex,hz]
  exact (Ideal.span_singleton_mul_span_singleton ..).symm

theorem above_control {c y : R} (hn : c≠0) (hn' : y≠0)
    (good : Above (line c)) (a : line y≤I) (b : line c*I≤line y) : Twice I := by
  obtain ⟨J,g⟩ := divide_line b
  have l : line c≤J := by
    apply (Ideal.span_singleton_mul_right_mono hn').mp
    change line y * line c≤line y*J
    rw [←g,mul_comm]
    gcongr
  have u : Twice (line y) :=
    ⟨y^2,pow_ne_zero _ hn',by simp [line,Ideal.span_singleton_pow]⟩
  exact Twice.unscale hn (by rw [g];exact u.mul (good _ l))

end GB355.Isogeny
