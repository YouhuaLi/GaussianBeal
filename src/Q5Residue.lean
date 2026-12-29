import Q5Rank

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

/- The residue ring mod 5 is the algebra of truncated polynomials
   over the prime field in the parameter t+1. -/
scoped instance prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev Vec := F × F × F × F × F
namespace Vec
def scalar (a : F) : Vec := (a,0,0,0,0)
def add : Vec → Vec → Vec
  | (a,b,c,d,e),(f,g,h,i,j) => (a+f,b+g,c+h,d+i,e+j)
def mul : Vec → Vec → Vec
  | (a,b,c,d,e),(f,g,h,i,j) =>
    (a*f,a*g+b*f,a*h+b*g+c*f,a*i+b*h+c*g+d*f,a*j+b*i+c*h+d*g+e*f)
def pow (v : Vec) : ℕ → Vec
  | 0 => scalar 1
  | n+1 => mul (pow v n) v
end Vec

structure Chart (A : Type) [CommRing A] where
  f : F →+* A
  e : A
  nil : e^5=0
  top : e^4≠0

namespace Chart
variable {A : Type} [CommRing A] (r : Chart A)

def eval : Vec → A
  | (a,b,c,d,e) => r.f a+r.f b*r.e+r.f c*r.e^2+r.f d*r.e^3+r.f e*r.e^4

theorem scalar (x : F) : r.eval (Vec.scalar x)=r.f x := by simp [eval,Vec.scalar]

theorem add (x y : Vec) : r.eval (Vec.add x y)=r.eval x+r.eval y := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨f,g,h,i,j⟩
  simp [eval,Vec.add]
  ring

theorem mul (x y : Vec) : r.eval (Vec.mul x y)=r.eval x*r.eval y := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨f,g,h,i,j⟩
  simp only [eval,Vec.mul,map_add,map_mul]
  linear_combination -(r.f b*r.f j+r.f c*r.f i+r.f d*r.f h+r.f e*r.f g+
    r.e*(r.f c*r.f j+r.f d*r.f i+r.f e*r.f h)+
    r.e^2*(r.f d*r.f j+r.f e*r.f i)+r.e^3*(r.f e*r.f j))*r.nil

theorem pow (v : Vec) (n : ℕ) : r.eval (Vec.pow v n)=(r.eval v)^n := by
  induction n with
  | zero => rw [Vec.pow,r.scalar,map_one,pow_zero]
  | succ n h => rw [Vec.pow,r.mul,h,pow_succ]

theorem lead {a b : F} (h : (r.f a-r.f b)*r.e^4=0) : a=b := by
  by_contra k
  rw [←map_sub] at h
  exact r.top (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr k)).map r.f).mul_right_eq_zero.mp h)

theorem inj : Function.Injective r.eval := by
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ s
  simp only [eval] at s
  have E : a=f := by
    apply r.lead
    linear_combination r.e^4*s - ((r.f b-r.f g)+r.e*(r.f c-r.f h)+
      r.e^2*(r.f d-r.f i)+r.e^3*(r.f e-r.f j))*r.nil
  subst f
  have D : b=g := by
    apply r.lead
    linear_combination r.e^3*s - ((r.f c-r.f h)+r.e*(r.f d-r.f i)+r.e^2*(r.f e-r.f j))*r.nil
  subst g
  have C : c=h := by
    apply r.lead
    linear_combination r.e^2*s - ((r.f d-r.f i)+r.e*(r.f e-r.f j))*r.nil
  subst h
  have B : d=i := by
    apply r.lead
    linear_combination r.e*s-(r.f e-r.f j)*r.nil
  subst i
  have J : e=j := by apply r.lead;linear_combination s
  rw [J]

theorem five (x : Vec) : r.eval x^5=r.f (x.1^5) := by
  rcases x with ⟨a,b,c,d,e⟩
  have five : (5:A)=0 := by rw [←map_ofNat r.f 5,show (5:F)=0 by decide,map_zero]
  have z : CharP A 5 := by
    let _ : Nontrivial A := ⟨r.e^4,0,r.top⟩
    exact (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by exact_mod_cast five)
  have q (a : A) (n : ℕ) (h : 1≤n) : (a*r.e^n)^5=0 := by
    rw [mul_pow,←pow_mul,mul_comm n,pow_mul,r.nil,zero_pow (by omega),mul_zero]
  simp only [eval,add_pow_char _ _ 5,map_pow]
  rw [show (r.f b*r.e)^5=0 by simpa using q (r.f b) 1 le_rfl,q _ 2 (by decide),
      q _ 3 (by decide),q _ 4 (by decide)]
  ring
end Chart

end GB33.Quintic
