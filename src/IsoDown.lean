import IsoShift
import IsoTrip

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

def Case.shiftCost : Case → ℕ
  | .plain => 4*20288320
  | .both => 4*2600
  | .split => 4*11000

def levels : Case → List ℕ
  | .plain => [214,62,28,20,19,18]
  | .both => [210,56,22,15,13,13]
  | .split => [212,59,25,17,15,15]

def Case.last : Case → ℕ
  | .plain => 18
  | .both => 13
  | .split => 15

variable {j : Case} {H D : ℕ} {x y z : K}

theorem seed_constants {s : Seed} (hs : s∈seeds j) :
    s.b≠0 ∧ ∃ p t : ℕ, N s.a≤j.c*p ∧ N (s.b^2)≤t ∧ 4*cost j.c p t ≤ j.shiftCost := by
  cases j <;> simp [seeds] at hs
  · rcases hs with rfl|rfl|rfl|rfl
    · exact ⟨by decide,3,1,by decide⟩
    · exact ⟨by decide,69,1,by decide⟩
    · exact ⟨by decide,51,25,by decide⟩
    exact ⟨by decide,51,25,by decide⟩
  · subst s;exact ⟨by decide,1,1,by decide⟩
  subst s;exact ⟨by decide,2,1,by decide⟩

theorem Move.bound (h : Move j x z) (n : ¬Base j x) (u : Bound j.c x H) :
    Bound j.c z (j.shiftCost*H^2) := by
  rcases h with rfl|⟨s,hs,t⟩
  · apply u.mono
    have f : 1≤j.shiftCost := by cases j <;> decide
    nlinarith [Nat.mul_le_mul_right (H^2) f,Nat.pow_le_pow_right (show 0<H by
      obtain ⟨a,b,nb,_,l⟩ := u
      exact lt_of_lt_of_le (Nat.mul_pos (by cases j <;> decide) (posN nb))
        ((le_max_right ..).trans l)) (show 1≤2 by decide)]
  obtain ⟨nb,p,r,ha,hb,c⟩ := seed_constants hs
  obtain ⟨a,b,mb,rfl,l⟩ := u
  have nv : g a/g b≠s.x := fun f => n ⟨s,hs,f⟩
  unfold Seed.x at nv t
  rw [←map_pow] at nv t
  exact (shift_height l ha hb (show N j.k≤j.c^3 by cases j <;> decide) mb
    (pow_ne_zero _ nb) nv t).mono (Nat.mul_le_mul_right _ c)

def permits (j : Case) (h d : ℕ) :=
  tripCost j * (j.shiftCost*(2^h)^2) ≤ (2^d)^9

instance (j : Case) (h d : ℕ) : Decidable (permits j h d) := by unfold permits;infer_instance

theorem down (p : On (g j.k) x y) (h : Bound j.c x (2^H)) (l : permits j H D) :
    Base j x ∨ ∃ t s : K, On (g j.k) t s ∧ Bound j.c t (2^D) ∧ Move j x (trip (g j.k) t) := by
  by_cases n : Base j x
  · exact .inl n
  obtain ⟨t,s,q,m⟩ := (descend p).resolve_left n
  obtain ⟨a,b,nb,cp,e⟩ := ratio t
  have f := trip_height q nb cp e (m.bound n h)
  have ub : ht j.c a b≤2^D := (Nat.pow_le_pow_iff_left (by decide : 9≠0)).mp (f.trans l)
  exact .inr ⟨t,s,q,⟨a,b,nb,e,ub⟩,m⟩

def schedule (j : Case) (n : ℕ) : List ℕ → Bool
  | [] => n==j.last
  | d::ds => decide (permits j n d) && schedule j d ds

set_option exponentiation.threshold 1000 in
theorem schedule_ok (j : Case) : schedule j 900 (levels j)=true := by cases j <;> decide

end GB355.Isogeny
