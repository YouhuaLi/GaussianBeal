import G5Mod

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

open scoped Quintic
open Quintic (L F red view)
def P {A : Type} [CommRing A] (r s : A) :=
  r^5+10*r^3*s^2+10*r^2*s^3+10*r*s^4+3*s^5
def R4 {A : Type} [CommRing A] (r s : A) :=
  r^4+2*r^3*s+4*r^2*s^2+3*r*s^3+s^4
def Q {A : Type} [CommRing A] (r s : A) := 5*s*R4 r s

theorem fifth (z : S) : z^5=⟨P z.re z.im,Q z.re z.im⟩ := by
  ext1 <;> simp [P,Q,R4,pow_succ] <;> ring

theorem half_proj (x y : S) :
    proj (x*y)=proj x*y.re+(x.im-3*x.re)*y.im := by
  simp [proj]
  ring

def allowed (b : Bool) (t : S) (ramified : Bool) : Prop :=
  if ramified then Quintic.proj b (proj t)=0 ∧ view b t.im≠0
  else view b (proj t)≠0 ∧ view b t.im= -3*view b (proj t)

instance (b : Bool) (t : S) (r : Bool) : Decidable (allowed b t r) := by
  unfold allowed;infer_instance

theorem table : ∀ a b : Bool, ∀ k : Fin 5, ∀ r s : Bool,
    allowed true (unitRep a b k.val) r → allowed false (unitRep a b k.val) s →
    (a=false ∧ b=false ∧ k.val=4 ∧ r=false ∧ s=false) ∨
    (a=true ∧ b=true ∧ k.val=2 ∧ r=true ∧ s=true) := by decide +kernel

theorem allowed_factor {t w : S} {b r : Bool} (h : allowed b (t*w^5) r) :
    allowed b t r := by
  let g := Quintic.proj b
  let f := view b
  have q : f (w^5).im=0 := by
    rw [fifth]
    change f (Q w.re w.im)=0
    rw [Q,map_mul,map_mul,map_ofNat,show (5:F)=0 by decide,zero_mul,zero_mul]
  have c : f (proj (t*w^5))=f (proj t)*f (w^5).re := by
    rw [half_proj,map_add,map_mul,map_mul,q,mul_zero,add_zero]
  have i : f (t*w^5).im=f t.im*f (w^5).re := by
    simp [q]
  cases r
  · change f (proj (t*w^5))≠0 ∧ f (t*w^5).im= -3*f (proj (t*w^5)) at h
    rw [i,c,←mul_assoc] at h
    exact ⟨left_ne_zero_of_mul h.1,mul_right_cancel₀ (right_ne_zero_of_mul h.1) h.2⟩
  change g (proj (t*w^5))=0 ∧ f (t*w^5).im≠0 at h
  rw [i] at h
  have u := right_ne_zero_of_mul h.2
  have d : f (proj t)=0 := by
    have z : f (proj (t*w^5))=0 := (congrArg red h.1).trans (map_zero red)
    rw [c] at z
    exact (mul_eq_zero.mp z).resolve_right u
  have e : g (t.im-3*t.re)*5=0 := by
    have k := (by decide +kernel : ∀ a b : L, red (4*a-3*b)=0 → (b-3*a)*5=0)
    rw [map_sub,map_mul,map_ofNat]
    apply k
    change red (g (proj t))=0 at d
    rwa [proj,map_sub,map_mul,map_mul,map_ofNat,map_ofNat] at d
  have v : g (t.im-3*t.re)*g (w^5).im=0 := by
    rw [fifth]
    change g (t.im-3*t.re)*g (Q w.re w.im)=0
    rw [Q,map_mul,map_mul,map_ofNat,←mul_assoc,←mul_assoc,e,zero_mul,zero_mul]
  rw [half_proj,map_add,map_mul,map_mul,v,add_zero] at h
  have z := (by decide +kernel : ∀ a b : L, a*b=0 → red b≠0 → a=0) _ _ h.1 u
  exact ⟨z,left_ne_zero_of_mul h.2⟩
end GB33.Golden
