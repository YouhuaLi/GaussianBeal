import Q5Ray
import Q5Bridge
noncomputable section
namespace GB33.Quintic
open Sieve335
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

variable {w : Coef} {m p : ℕ} [Fact p.Prime]

theorem scaling (w : Coef) (n : ℤ) : output (n • w)=n^5 • output w := by
  have r : rebuild (n • w)=n • rebuild w := by
    funext i
    simp [rebuild];ring
  apply realize
  intro K _ _ k
  apply k.coeff_inj
  rw [output,output,value_smul,r,k.times_eq,k.times_eq,k.fifth_eq,k.fifth_eq,value_smul]
  push_cast
  ring

def prCoords (x : Fin 5 → ZMod p) : Coef := fun i => (x i).val
def central (x : Fin 5 → ZMod p) : Prop :=
  x 4=1 ∨ x 4=0 ∧ (x 3=1 ∨ x 3=0 ∧ (x 2=1 ∨ x 2=0 ∧ (x 1=1 ∨ x 1=0 ∧ x 0=1)))
def loc (x : Fin 5 → ZMod p) := pos (x 0).val (x 1).val (x 2).val (x 3).val (x 4).val

theorem diag_ok (hp : p≠5) (h : Necessary (output w)) (q : ZMod p) :
    diag p (q*(w 0:ZMod p)).val (q*(w 1:ZMod p)).val (q*(w 2:ZMod p)).val
      (q*(w 3:ZMod p)).val (q*(w 4:ZMod p)).val=true := by
  let y := prCoords fun i => q*(w i:ZMod p)
  have g : ∀ i, (p:ℤ) ∣ y i-((q.val:ℤ) • w) i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [y,prCoords]
  have l := output_mod p g
  have hn : (p:ℤ)≠5 := by omega
  simp only [period,hn,ite_false,scaling,Pi.smul_apply,smul_eq_mul] at l
  have u : (p:ℤ) ∣ output y 4 := by simpa [h.1] using l 4
  have v : (p:ℤ) ∣ output y 1+3*output y 3 := by
    have e := dvd_add (l 1) (dvd_mul_of_dvd_right (l 3) (3:ℤ))
    rw [show output y 1+3*output y 3 =
      output y 1-(q.val:ℤ)^5*output w 1+3*(output y 3-(q.val:ℤ)^5*output w 3) by
        linear_combination (q.val:ℤ)^5*h.2.1]
    exact e
  unfold diag
  change (let (_,b,_,d,e) := QuinticScan.out (pack y)
          decide (e%(p:ℤ)=0 ∧ (b+3*d)%(p:ℤ)=0))=true
  rw [pack_output]
  exact decide_eq_true ⟨Int.emod_eq_zero_of_dvd u,Int.emod_eq_zero_of_dvd v⟩

theorem ray_at (ok : projective m p = true) {x : Fin 5 → ZMod p} (c : central x) :
    ray m p (x 0).val (x 1).val (x 2).val (x 3).val (x 4).val = true := by
  simp only [projective,edge,Bool.and_eq_true] at ok
  have t {f : ℕ → Bool} {v : ZMod p} (h : spanB f 0 p=true) : f v.val=true :=
    readSpan h (Nat.zero_le _) (by simpa using ZMod.val_lt v)
  have q {i j k} (h : plane m p i j k=true) : ray m p (x 0).val (x 1).val i j k=true :=
    t (v:=x 0) (t (v:=x 1) h)
  have b {i j} (h : slab m p i j=true) : ray m p (x 0).val (x 1).val (x 2).val i j=true :=
    q (t (v:=x 2) h)
  rcases c with c|⟨u,c|⟨v,c|⟨z,c|⟨a,c⟩⟩⟩⟩
  · rw [c,ZMod.val_one]; exact b (t (v:=x 3) ok.1.1)
  · rw [u,c,ZMod.val_one,ZMod.val_zero]; exact b ok.1.2
  · rw [u,v,c,ZMod.val_one,ZMod.val_zero]; exact q ok.2.1.1.1
  · simp only [u,v,z,c,ZMod.val_one,ZMod.val_zero]; exact t (v:=x 0) ok.2.1.1.2
  · simp only [u,v,z,a,c,ZMod.val_one,ZMod.val_zero]; exact ok.2.1.2

theorem pivot_exists {x : Fin 5 → ZMod p} (nx : x ≠ 0) :
    ∃ t : ZMod p, t≠0 ∧ central (fun i => x i * t⁻¹) := by
  by_cases h4 : x 4 ≠ 0
  · exact ⟨x 4,h4,Or.inl (mul_inv_cancel₀ h4)⟩
  by_cases h3 : x 3 ≠ 0
  · exact ⟨x 3,h3,by simp [central,not_ne_iff.mp h4,mul_inv_cancel₀ h3]⟩
  by_cases h2 : x 2 ≠ 0
  · exact ⟨x 2,h2,by simp [central,not_ne_iff.mp h4,not_ne_iff.mp h3,mul_inv_cancel₀ h2]⟩
  by_cases h1 : x 1 ≠ 0
  · exact ⟨x 1,h1,by simp [central,not_ne_iff.mp h4,not_ne_iff.mp h3,not_ne_iff.mp h2,mul_inv_cancel₀ h1]⟩
  have h0 : x 0 ≠ 0 := by
    intro h;apply nx;funext i;fin_cases i <;>
      simp [h,not_ne_iff.mp h1,not_ne_iff.mp h2,not_ne_iff.mp h3,not_ne_iff.mp h4]
  exact ⟨x 0,h0,by simp [central,not_ne_iff.mp h4,not_ne_iff.mp h3,not_ne_iff.mp h2,
    not_ne_iff.mp h1,mul_inv_cancel₀ h0]⟩

theorem located (hp : p≠5) (ok : projective m p=true)
    (h : Necessary (output w)) (q : ZMod p) :
    m.testBit (loc (fun i => q*(w i:ZMod p)))=true := by
  let x : Fin 5 → ZMod p := fun i => q*(w i:ZMod p)
  change m.testBit (loc x)=true
  by_cases z : x=0
  · simp only [projective,edge,Bool.and_eq_true] at ok
    rw [z]
    simpa [loc,pos] using ok.2.2
  obtain ⟨t,nt,k⟩ := pivot_exists z
  let y : Fin 5 → ZMod p := fun i => x i*t⁻¹
  have g := ray_at (x:=y) ok k
  have d : diag p (y 0).val (y 1).val (y 2).val (y 3).val (y 4).val=true := by
    have a : y=fun i => q*t⁻¹*(w i:ZMod p) := by funext i;unfold y x;ring
    rw [a];exact diag_ok hp h _
  rw [ray,d,Bool.not_true,Bool.false_or] at g
  have u := readSpan g (Nat.zero_le t.val) (by simpa using ZMod.val_lt t)
  have b (i) : (y i).val*t.val%p=(x i).val := by
    rw [←ZMod.val_mul];unfold y;rw [mul_assoc,inv_mul_cancel₀ nt,mul_one]
  simp only [b] at u
  exact u
end GB33.Quintic
