import Q5Strand

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

abbrev Ext (S : Type) [CommRing S] := QuadraticAlgebra S (-1) 0
variable {S : Type} [CommRing S]
abbrev inc : S →+* Ext S := algebraMap _ _
abbrev ii : Ext S := QuadraticAlgebra.omega

lemma inc_dvd {x y : S} (h : inc x∣inc y) : x∣y := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v.re,by simpa [inc] using congrArg QuadraticAlgebra.re hv⟩

theorem descend_ideal [IsPrincipalIdealRing S] (w u : Ext S) :
    ∃ d : S, inc d∈both w u ∧ Ideal.span {(30:Ext S)}*both w u ≤ Ideal.span {inc d} := by
  obtain ⟨d,hd⟩ := Submodule.IsPrincipal.principal ((both w u).comap inc)
  have dv : ∀ a : S, inc a∈both w u ↔ d∣a := by
    intro a
    rw [←Ideal.mem_comap,hd]
    exact Ideal.mem_span_singleton
  refine ⟨d,(dv d).mpr dvd_rfl,Ideal.span_singleton_mul_le_iff.mpr ?_⟩
  intro z hz
  apply Ideal.mem_span_singleton.mpr
  have hz' := conj_both hz
  have hr := (dv (2*z.re)).mp (by
    rw [show inc (2*z.re)=z+star z by ext1 <;> simp [inc,two_mul]]
    exact add_mem hz hz')
  have hi := (dv (2*z.im)).mp (by
    rw [show inc (2*z.im)=ii*(star z-z) by ext1 <;> simp [inc,ii];ring]
    exact Ideal.mul_mem_left _ _ (sub_mem hz' hz))
  have decomp : 30*z=15*(inc (2*z.re)+inc (2*z.im)*ii) := by
    ext1 <;> simp [inc,ii,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
  rw [decomp]
  exact dvd_mul_of_dvd_right (dvd_add (map_dvd inc hr) (dvd_mul_of_dvd_left (map_dvd inc hi) _)) _

theorem relative_fifth [IsPrincipalIdealRing S] {w u q : Ext S}
    (l : w∣30*u^5) (h : u^5∣w*q)
    (c : (30:Ext S)∈(Ideal.span {w^4,q}).radical) : Away 30 w.norm := by
  obtain ⟨d,hd,hs⟩ := descend_ideal w u
  obtain ⟨n,hn⟩ := both_high h c
  refine ⟨d,n+5+2,inc_dvd ?_,inc_dvd ?_⟩
  · rw [map_mul,map_pow,map_pow,map_ofNat,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      pow_add,mul_assoc]
    exact dvd_mul_of_dvd_right (both_low l hd) _
  have s := fifth_mono hs 5
  rw [mul_pow,Ideal.span_singleton_pow,Ideal.span_singleton_pow] at s
  rw [map_mul,map_pow,map_pow,map_ofNat,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    show n+5+2=2+(5+n) by omega,pow_add,mul_assoc,pow_add,mul_assoc (30^5)]
  exact dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp
    (s (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hn))) _

end GB33.Quintic
