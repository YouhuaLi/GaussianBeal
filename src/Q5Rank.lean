import Q5Principal

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.Units

theorem unique_root {x y : ℝ} (hx : x^5-5*x^3+5*x-4=0)
    (hy : y^5-5*y^3+5*y-4=0) : x=y := by
  have step {u : ℝ} (h : u^5-5*u^3+5*u-4=0) :
      0<u-2 ∧ (u-2)*((u-2)^2+5*(u-2)+5)^2=2 := by
    have k : (u-2)*((u-2)^2+5*(u-2)+5)^2=2 := by linear_combination h
    exact ⟨pos_of_mul_pos_left (by rw [k];norm_num) (sq_nonneg _),k⟩
  obtain ⟨a,e⟩ := step hx
  obtain ⟨b,f⟩ := step hy
  have g {u v : ℝ} (hu : 0<u) (h : u<v) :
      u*(u^2+5*u+5)^2<v*(v^2+5*v+5)^2 := by gcongr
  rcases lt_trichotomy x y with l|l|l
  · exact False.elim ((ne_of_lt (g a (sub_lt_sub_right l 2))) (e.trans f.symm))
  · exact l
  exact False.elim ((ne_of_lt (g b (sub_lt_sub_right l 2))) (f.trans e.symm))

namespace Model
variable (m : Model K)
include m

theorem real_unique (f g : K →+* ℝ) : f=g := by
  have e (r : K →+* ℝ) :
      r m.t^5-5*r m.t^3+5*r m.t-4=0 := by
    let s := r.comp (algebraMap (𝓞 K) K)
    have q := congrArg s m.equation
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero] at q
    exact q
  have t := unique_root (e f) (e g)
  ext x
  rw [← m.basis.sum_repr x]
  simp [Algebra.smul_def,m.entries,map_sum,t]

theorem unit_rank : rank K=2 := by
  classical
  have u : Subsingleton {w : InfinitePlace K // IsReal w} := by
    constructor
    rintro ⟨v,hv⟩ ⟨w,hw⟩
    apply Subtype.ext
    have h := m.real_unique (embedding_of_isReal hv) (embedding_of_isReal hw)
    ext x
    rw [←norm_embedding_of_isReal hv,←norm_embedding_of_isReal hw,h]
  have r : nrRealPlaces K≤1 := Fintype.card_le_one_iff_subsingleton.mpr u
  have h := card_add_two_mul_card_eq_rank K
  rw [m.dim] at h
  rw [rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

abbrev Keys (K : Type) [Field K] [NumberField K] := Fin (rank K) → Fin 5
def rep (j : Keys K) : (𝓞 K)ˣ := ∏ i, (fundSystem K i)^(j i).val

theorem classes (x : (𝓞 K)ˣ) : ∃ j : Keys K, ∃ z : (𝓞 K)ˣ, x=rep j*z^5 := by
  obtain ⟨⟨u,a⟩,eq,_⟩ := exist_unique_eq_mul_prod K x
  dsimp only at eq
  let j : Keys K := fun i => ⟨(a i%5).toNat,by omega⟩
  let b := ∏ i, (fundSystem K i)^(a i/5)
  have d (i : Fin (rank K)) :
      (fundSystem K i)^(a i)=(fundSystem K i)^(j i).val*((fundSystem K i)^(a i/5))^5 := by
    rw [←zpow_natCast,←zpow_natCast ((fundSystem K i)^(a i/5)) 5,←zpow_mul,←zpow_add]
    congr 1
    dsimp [j]
    omega
  have hu : (u : (𝓞 K)ˣ)^5=(u : (𝓞 K)ˣ) := by
    rcases torsion_eq_one_or_neg_one_of_odd_finrank (K:=K) (by rw [m.dim];decide) u with h|h <;>
      rw [h] <;> apply Units.ext <;> norm_num
  refine ⟨j,u*b,?_⟩
  rw [eq,mul_pow,hu]
  simp_rw [d]
  rw [Finset.prod_mul_distrib]
  unfold rep b
  rw [Finset.prod_pow]
  exact mul_left_comm ..

abbrev Labels := Fin 5 × Fin 5

theorem full_classes (u : Labels → (𝓞 K)ˣ)
    (ind : ∀ i j : Labels, ∀ w : (𝓞 K)ˣ, u i=u j*w^5 → i=j)
    (x : (𝓞 K)ˣ) : ∃ i : Labels, ∃ w : (𝓞 K)ˣ, x=u i*w^5 := by
  classical
  choose f g h using fun i : Labels => m.classes (u i)
  have inj : Function.Injective f := by
    intro i j e
    apply ind i j (g i/g j)
    rw [h i,h j,e,div_pow,mul_assoc,mul_comm (g j^5),div_mul_cancel]
  have card : Fintype.card Labels=Fintype.card (Keys K) := by
    simp [Labels,Keys,m.unit_rank]
  obtain ⟨l,y,hy⟩ := m.classes x
  obtain ⟨i,hi⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩ |>.2 l
  exact ⟨i,y/g i,by rw [hy,h i,hi,div_pow,mul_assoc,mul_comm (g i^5),div_mul_cancel]⟩

end Model
end GB33.Quintic
