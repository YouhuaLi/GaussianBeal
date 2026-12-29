import IsoLocal
import IsoBoth

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def Choice (m v b e y : G) (ok : Prop) :=
  (∃ r : J m, mark m v b e=r^3) ∨
    (ok ∧ ∃ f : G, (f=y ∨ f= -y) ∧ ∃ r : J m, mark m v b e*mark m v 1 f=r^3)

def dualX : G := 15
def dualY : G := ⟨0,225⟩

theorem dual_point : dualY^2=dualX^3+Case.plain.dual := by decide

variable {m a b e y v f : G} {j : Case} {u r t : J m}
theorem pair_cube (g : mark m v b e=u*r^3) (x : f=y ∨ f= -y)
    (h : u*mark m v 1 f=t^3) :
    ∃ w : G, (w=y ∨ w= -y) ∧ ∃ z : J m, mark m v b e*mark m v 1 w=z^3 :=
  ⟨f,x,r*t,by rw [g,mul_pow,←h];ring⟩

open scoped Golden in
theorem first_choice (p : Raw j.k a b e) : Choice 1 j.δ b e j.ry True := by
  obtain ⟨r,h⟩ := extend_classes s_classes (p.primary s_two)
  rcases h with h|h|h
  · exact .inl ⟨r,h⟩
  · refine .inr ⟨trivial,?_⟩
    cases j
    · exact pair_cube h (.inr rfl) (t:=⟨2,-4⟩) (by decide)
    · exact pair_cube h (.inl rfl) (t:=⟨0,2⟩) (by decide)
    exact pair_cube h (.inr rfl) (t:=⟨-2,⟨0,2⟩⟩) (by decide)
  refine .inr ⟨trivial,?_⟩
  cases j
  · exact pair_cube h (.inl rfl) (t:=⟨-2,4⟩) (by decide)
  · exact pair_cube h (.inr rfl) (t:=⟨2,-2⟩) (by decide)
  exact pair_cube h (.inl rfl) (t:=⟨⟨-2,2⟩,⟨0,-2⟩⟩) (by decide)

theorem second_choice (p : Raw j.dual a b e) :
    Choice (-4) (3*j.δ) b e dualY (j=Case.plain) := by
  by_cases h : j=Case.plain
  · subst j
    obtain ⟨r,g|g|g⟩ := extend_classes T.classes p.secondary
    · exact .inl ⟨r,g⟩
    · exact .inr ⟨rfl,pair_cube g (.inr rfl) (t:=⟨1,-2⟩) (by decide)⟩
    exact .inr ⟨rfl,pair_cube g (.inl rfl) (t:=⟨1,-2⟩) (by decide)⟩
  exact .inl (raw_other p h)

end GB355.Isogeny
