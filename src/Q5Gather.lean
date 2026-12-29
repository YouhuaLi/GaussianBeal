import Q5List
import Q5Read
noncomputable section
namespace GB33.Quintic
open Sieve335 QuinticScan
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
variable {w : Coef}

theorem grid_at (p : ℕ) (hp : 0<p) (w : Coef) :
    pack (residues w p) ∈ grid p := by
  have g (i) : residues w p i∈(List.range p).map Int.ofNat := by
    have b : 0<(p:ℤ) := by omega
    have e := Int.emod_lt_of_pos (w i) b
    have l := Int.emod_nonneg (w i) b.ne'
    exact List.mem_map.mpr ⟨(w i%p).toNat,List.mem_range.mpr (by omega),by
      exact Int.toNat_of_nonneg l⟩
  exact List.mem_flatMap.mpr ⟨_,g 0,List.mem_flatMap.mpr ⟨_,g 1,
    List.mem_flatMap.mpr ⟨_,g 2,List.mem_flatMap.mpr ⟨_,g 3,List.mem_map.mpr ⟨_,g 4,rfl⟩⟩⟩⟩⟩

theorem row_entry {u : P} {v : List P} {p : ℕ}
    (hp : ∀ a, a<p → goodRow v p a=true)
    (hu : u∈grid p) (hg : gate p u=true) : u∈v := by
  obtain ⟨a,h,g⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have hk : u∈part p x := g
  have k := List.all_eq_true.mp (hp _ (List.mem_range.mp hx)) u hk
  simpa only [hg,Bool.not_true,Bool.false_or,List.contains_iff_mem] using k

theorem seed_at (h : Necessary (output w)) : pack (residues w 3)∈more3 := by
  have g : seed (pack (residues w 3))=true := by
    have u : ∀ i,(3:ℤ)∣w i-residues w 3 i := by intro i;unfold residues;omega
    have a := output_mod 3 u
    rw [seed,pack_output]
    simp only [pack]
    have a0 := a 0
    have a1 := a 1
    have a2 := a 2
    have a3 := a 3
    have a4 := a 4
    unfold Necessary at h
    norm_num [period] at a0 a1 a2 a3 a4 ⊢
    omega
  have k := List.all_eq_true.mp coarse _ (grid_at 3 (by decide) w)
  change (!seed (pack (residues w 3)) || more3.contains (pack (residues w 3)))=true at k
  simpa only [g,Bool.not_true,Bool.false_or,List.contains_iff_mem] using k

theorem ninth_at (h : Necessary (output w)) : pack (residues w 9)∈more9 := by
  let v : Coef := fun i => w i/3
  have k := List.all_eq_true.mp (check9 (seed_at h)) _ (grid_at 3 (by decide) v)
  have e : add3 (pack (residues w 3)) (pack (residues v 3))=pack (residues w 9) := by
    simp only [add3,pack,residues,v,Prod.mk.injEq];omega
  have g := gate_of h (p:=9) (by decide)
  change (!(gate 9 (add3 (pack (residues w 3)) (pack (residues v 3)))) ||
    more9.contains (add3 (pack (residues w 3)) (pack (residues v 3))))=true at k
  simpa only [e,g,Bool.not_true,Bool.false_or,List.contains_iff_mem] using k

theorem fifth_at (h : Necessary (output w)) : pack (residues w 5)∈more5 := by
  exact row_entry check5 (grid_at 5 (by decide) w) (gate_of h (by decide))

theorem orient (b : InBox w) (h : Necessary (output w)) :
    ∃ v : Coef, InBox v ∧ Necessary (output v) ∧ pack (residues v 4)∈more4 := by
  have g : pack (residues w 4)∈more4 ++ more4.map opp :=
    row_entry check4 (grid_at 4 (by decide) w) (gate_of h (by decide))
  rcases List.mem_append.mp g with q|q
  · exact ⟨w,b,h,q⟩
  obtain ⟨⟨a,c,d,e,f⟩,u,t⟩ := List.mem_map.mp q
  have v : pack (residues (-w) 4)=(a,c,d,e,f) := by
    have l := congrArg opp t
    have j : opp (opp (a,c,d,e,f))=(a,c,d,e,f) := by
      clear l t
      simp only [more4,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at u
      simp only [opp,Prod.mk.injEq];omega
    rw [j] at l
    rw [l]
    simp only [pack,residues,Pi.neg_apply,opp,Prod.mk.injEq];omega
  refine ⟨-w,fun i => by simpa using b i,?_,by rw [v];exact u⟩
  rw [←neg_one_smul ℤ w,scaling]
  simp only [Necessary,Pi.smul_apply,smul_eq_mul] at h ⊢
  norm_num
  omega
end GB33.Quintic
