import IsoTransfer

/- Integral coordinates on a Mordell curve. The three values of δ
   record the common factor of the two factors of the fifth-power sum. -/
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

inductive Case
| plain | both | split
deriving DecidableEq, Repr, Inhabited

namespace Case

def δ : Case → G
  | plain => 5
  | both => 1
  | split => pi false

def den : Case → G
  | plain => 1
  | both => 5
  | split => pi true

def k (j : Case) : G := 80*j.δ^2
def dual (j : Case) : G := -27*j.k
def rx : Case → G
  | plain => 20
  | both => 4
  | split => ⟨-8,4⟩
def ry : Case → G
  | plain => 100
  | both => 12
  | split => ⟨-16,-12⟩

theorem factor (j : Case) : j.den*j.δ=5 := by cases j <;> decide
theorem δ_ne (j : Case) : j.δ ≠ 0 := by cases j <;> decide
theorem den_ne (j : Case) : j.den ≠ 0 := by cases j <;> decide
theorem k_ne (j : Case) : j.k ≠ 0 := by cases j <;> decide
theorem dual_ne (j : Case) : j.dual ≠ 0 := by cases j <;> decide
theorem point (j : Case) : j.ry^2=j.rx^3+j.k := by cases j <;> decide

end Case

structure Raw (k a b e : G) : Prop where
  na : a≠0
  nb : b≠0
  cp : IsCoprime a b
  eq : e^2=a^3+k*b^6

variable {k a b e m : G} {j : Case}

theorem Raw.ecp (r : Raw k a b e) : IsCoprime e b := by
  have h : IsCoprime (e^2) b := by
    rw [r.eq,show k*b^6=k*b^5*b by ring]
    exact r.cp.pow_left.add_mul_right_left _
  exact h.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))

def mark (m : G) (v b e : G) : J m := ⟨e-4*v*b^3, 8*v*b^3⟩

theorem five_sf : Squarefree (5:G) := by
  have c : IsCoprime (pi true) (pi false) := ⟨⟨-1,0⟩,⟨1,1⟩,by decide⟩
  rw [show (5:G)=pi true*pi false by decide]
  exact squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr c,
    (pi_prime true).squarefree,(pi_prime false).squarefree⟩

theorem fifteen_sf : Squarefree (disc (-4)) := by
  have c : IsCoprime (-3:G) 5 := ⟨-2,-1,by decide⟩
  rw [show disc (-4)= -3*5 by decide]
  exact squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr c,
    (Cubic.prime3.squarefree.squarefree_of_dvd ⟨-1,by decide⟩),five_sf⟩

theorem Raw.cube [IsDomain (J m)] (p : ClassTwo (J m)) (sf : Squarefree (disc m))
    (r : Raw k a b e) {v : G} (nv : v≠0) (dv : v∣disc m) (eq : k=(4*v)^2*disc m) :
    CubeUp (mark m v b e) := by
  have y : (mark m v b e).norm=a^3 := by
    simp [mark,QuadraticAlgebra.norm_def]
    have g := r.eq
    rw [eq,disc] at g
    linear_combination g
  refine lift_cube p sf (by rw [y]; exact pow_ne_zero 3 r.na)
    (by change 8*v*b^3≠0; exact mul_ne_zero (mul_ne_zero (by decide) nv) (pow_ne_zero 3 r.nb))
      y (u:=2*b) (v:=v) ?_ (dv.trans (dvd_pow_self _ (by decide)))
  change 8*v*b^3=_
  ring

def main (j : Case) (b e : G) := mark 1 j.δ b e
def second (j : Case) (b e : G) := mark (-4) (3*j.δ) b e

theorem Raw.primary [IsDomain (J 1)] (p : ClassTwo (J 1)) (r : Raw j.k a b e) :
    CubeUp (main j b e) :=
  r.cube p (by rw [show disc 1=5 by decide];exact five_sf) j.δ_ne
    ⟨j.den,by cases j <;> decide⟩ (by cases j <;> decide)

open scoped T in
theorem Raw.secondary (r : Raw j.dual a b e) : CubeUp (second j b e) :=
  r.cube T.class_two fifteen_sf (show 3*j.δ≠0 by cases j <;> decide)
    ⟨-j.den,by cases j <;> decide⟩ (by cases j <;> decide)

theorem extend_classes {R : Type*} [CommRing R] {e d x : R}
    (C : ∀ u : R, IsUnit u → Classes e d u) (h : CubeUp x) : Classes e d x := by
  obtain ⟨a,u,v,rfl⟩ := h
  obtain ⟨z,hz⟩ := C u v
  refine ⟨z*a,?_⟩
  rw [mul_pow]
  rcases hz with rfl|rfl|rfl <;> simp only [mul_assoc] <;> tauto

end GB355.Isogeny
