import IsoChord
import IsoLift
import IsoNormalize

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

theorem map_eqn {x y k : G} (e : y^2=x^3+k) : On (g k) (g x) (g y) := by
  unfold On
  rw [←map_pow,←map_pow,←map_add,e]

theorem Case.dual_eq (j : Case) : g j.dual= -27*g j.k := by
  simp [Case.dual,map_ofNat]

section
variable {j : Case} {x y : K}
theorem first (p : On (g j.k) x y) :
    x=g j.rx ∨ ∃ t s, On (g j.dual) t s ∧ Shift (g j.k) x (psi (g j.k) t) (g j.rx) True := by
  obtain ⟨a,b,e,h,_,hy⟩ := normalize_point p (first_ne p)
  have o := (first_choice h).options h.nb hy
  have eq : g j.k=(4*g j.δ)^2*g (disc 1) := by
    rw [show j.k=(4*j.δ)^2*disc 1 by cases j <;> decide]
    simp [map_ofNat]
  have nr : g j.rx≠0 := gn (by cases j <;> decide)
  rcases o.shift p (fun _ => map_eqn j.point) (first_ne p) nr eq with h|⟨u,v,h,c,r⟩
  · exact .inl h.2
  obtain ⟨t,s,p,rfl⟩ := cube_left h r eq (mul_ne_zero (by norm_num) (gn j.δ_ne))
  rw [←j.dual_eq] at p
  exact .inr ⟨t,s,p,c⟩

theorem other (p : On (g j.dual) x y) :
    (j=.plain ∧ x=15) ∨ ∃ t s, On (g j.k) t s ∧
      Shift (g j.dual) x (phi (g j.k) t) 15 (j=.plain) := by
  obtain ⟨a,b,e,h,_,hy⟩ := normalize_point p (second_ne p)
  have o := (second_choice h).options h.nb hy
  have eq : g j.dual=(4*g (3*j.δ))^2*g (disc (-4)) := by
    rw [show j.dual=(4*(3*j.δ))^2*disc (-4) by cases j <;> decide]
    simp only [map_mul,map_pow,map_ofNat]
  have q : j=.plain → On (g j.dual) 15 (g dualY) := by
    rintro rfl
    simpa only [dualX,map_ofNat] using map_eqn dual_point
  rcases o.shift p q (second_ne p) (by norm_num) eq with h|⟨u,v,h,c,r⟩
  · exact .inl h
  rw [j.dual_eq] at h eq
  obtain ⟨t,s,p,rfl⟩ := cube_right h r eq (mul_ne_zero (by norm_num)
    (gn (mul_ne_zero (by decide) j.δ_ne)))
  exact .inr ⟨t,s,p,c⟩

theorem phi_ne (p : On (g j.k) x y) : phi (g j.k) x≠0 := by
  have h := phi_curve p (first_ne p)
  rw [←j.dual_eq] at h
  exact second_ne h

theorem trip_curve (p : On (g j.k) x y) : ∃ v, On (g j.k) (trip (g j.k) x) v :=
  psi_curve (phi_curve p (first_ne p)) (phi_ne p)

end
structure Seed where
  a : G
  b : G
  e : G
deriving DecidableEq, Repr, Inhabited

def Seed.x (s : Seed) := g s.a/g s.b^2
def Seed.y (s : Seed) := g s.e/g s.b^3
def small (j : Case) : Seed := ⟨j.rx,1,j.ry⟩
def secondSeed : Seed := ⟨-105,1,⟨0,1075⟩⟩
def plusSeed : Seed := ⟨⟨-20,88⟩,⟨2,1⟩,⟨-616,396⟩⟩
def minusSeed : Seed := ⟨⟨-20,-88⟩,⟨2,-1⟩,⟨-616,-396⟩⟩

def seeds (j : Case) := small j :: (if j=.plain then [secondSeed,plusSeed,minusSeed] else [])

theorem primary_mem (j : Case) : small j ∈ seeds j := List.mem_cons_self
theorem small_x (j : Case) : (small j).x=g j.rx := by simp [small,Seed.x]
theorem secondary_mem : secondSeed ∈ seeds .plain := by decide
theorem secondary_x : secondSeed.x= -105 := by simp [secondSeed,Seed.x,map_ofNat]
theorem k_plain : g Case.plain.k=2000 := by rw [show Case.plain.k=2000 by decide,map_ofNat]
theorem x_plain : g Case.plain.rx=20 := by rw [show Case.plain.rx=20 by decide,map_ofNat]

theorem seed_pair :
    plusSeed.x+minusSeed.x=584/25 ∧ plusSeed.x*minusSeed.x=8144/25 := by
  have u : g plusSeed.b≠0 := gn (by decide)
  have v : g minusSeed.b≠0 := gn (by decide)
  unfold Seed.x
  constructor
  · field_simp
    have h := congrArg g (show 25*(plusSeed.a*minusSeed.b^2+minusSeed.a*plusSeed.b^2)=
      584*(plusSeed.b^2*minusSeed.b^2) by decide)
    simp only [map_mul,map_add,map_ofNat,map_pow] at h
    linear_combination h
  field_simp
  have h := congrArg g (show 25*(plusSeed.a*minusSeed.a)=8144*(plusSeed.b^2*minusSeed.b^2)
    by decide)
  simp only [map_mul,map_ofNat,map_pow] at h
  linear_combination h

end GB355.Isogeny
