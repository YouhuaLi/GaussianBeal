import Q5Element

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

abbrev L := ZMod 25
def red : L →+* F := ZMod.castHom (by decide : 5∣25) F
def proj (b : Bool) : G →+* L :=
  Zsqrtd.lift ⟨if b then 7 else -7,by cases b <;> decide⟩

def view (b : Bool) := red.comp (proj b)
theorem vplus (z : G) : view true z=z.re+2*(z.im:F) := by
  change red ((z.re:L)+z.im*7)=_
  rw [map_add,map_mul,map_ofNat,map_intCast,map_intCast,show (7:F)=2 by decide,mul_comm]
theorem vminus (z : G) : view false z=z.re-2*(z.im:F) := by
  change red ((z.re:L)+z.im*(-7))=_
  rw [map_add,map_mul,map_neg,map_ofNat,map_intCast,map_intCast,show (7:F)=2 by decide]
  ring

theorem vnorm (z : G) : view true z*view false z=(N z:F) := by
  rw [vplus,vminus,←Int.cast_natCast (R:=F) (N z),N_cast,Int.cast_add,Int.cast_pow,Int.cast_pow]
  exact (by decide +kernel : ∀ a b : F, (a+2*b)*(a-2*b)=a^2+b^2) _ _

def hit (w : L) := w=0 ∨ w=1 ∨ w=7 ∨ w=18 ∨ w=24
instance (w : L) : Decidable (hit w) := by unfold hit;infer_instance

theorem hits : ∀ w : L, hit (w^5) := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem axial : ∀ x y : L, hit (17*binary x y) → ¬(red x=0 ∧ red y=0) →
    (red x=0 ∨ red y=0) ∧ red (binary x y)≠0 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem diagonal : ∀ x y : L, hit (binary x y) → ¬(red x=0 ∧ red y=0) →
    red x+red y=0 ∧ red (binary x y)≠0 := by decide +kernel

theorem viewed {x y : G} (cp : primitive x y) (b : Bool) :
    ¬(view b x=0 ∧ view b y=0) := by
  obtain ⟨u,v,h⟩ := cp
  rintro ⟨a,c⟩
  have d := congrArg (view b) h
  rw [map_add,map_mul,map_mul,a,c,mul_zero,mul_zero,add_zero,map_ofNat] at d
  exact (by decide : (0:F)≠6) d

theorem map_binary {A : Type} [CommRing A] (f : G →+* A) (x y : G) :
    f (binary x y)=binary (f x) (f y) := by simp [binary,map_ofNat]

theorem projected {x y u : G} (cp : primitive x y) (e : binary x y=3*u^5) (b : Bool) :
    (view b x=0 ∨ view b y=0) ∧ view b (binary x y)≠0 := by
  have h : hit (17*binary (proj b x) (proj b y)) := by
    rw [←map_binary,e,map_mul,map_ofNat,map_pow,←mul_assoc,show (17:L)*3=1 by decide,one_mul]
    exact hits _
  have z := axial _ _ h (viewed cp b)
  rw [←map_binary] at z
  exact z

theorem regular {z : G} (h : ∀ b, view b z≠0) : ¬5∣N z := by
  intro d
  have m := mul_ne_zero (h true) (h false)
  rw [vnorm] at m
  obtain ⟨n,hn⟩ := d
  apply m
  rw [hn,Nat.cast_mul,Nat.cast_ofNat,show (5:F)=0 by decide,zero_mul]

end GB33.Quintic
