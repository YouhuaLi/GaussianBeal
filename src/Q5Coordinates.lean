import Q5Integral
import Q5Rigid

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def oneC : Coef := ![1,0,0,0,0]
def times (a b : Coef) : Coef := a 0 • b + a 1 • shiftT b +
  a 2 • shiftT (shiftT b) + a 3 • shiftT (shiftT (shiftT b)) +
  a 4 • shiftT (shiftT (shiftT (shiftT b)))
def fifth (a : Coef) : Coef :=
  let b := times a a
  times a (times b b)
def charVec (g h : Coef) : Coef := fifth g + h 0 • oneC + h 1 • g +
  h 2 • times g g + h 3 • times g (times g g) + h 4 • times (times g g) (times g g)
def same (a b : Coef) := ∀ i : Fin 5, a i=b i
instance (a b : Coef) : Decidable (same a b) := by unfold same;infer_instance

/-- Rows are the basis elements in standard order. -/
def rows : Fin 5 → Coef :=
  ![![-1,1,1,0,0],![1,1,0,0,0],![2,1,0,0,0],![2,-2,-1,2,1],![-3,2,3,-1,-1]]

def rebuild (w : Coef) : Coef :=
  w 0 • rows 0+w 1 • rows 1+w 2 • rows 2+w 3 • rows 3+w 4 • rows 4

def shorten (v : Coef) : Coef :=
  ![v 2-2*v 3+5*v 4, -v 0+2*v 1-3*v 2+5*v 3-7*v 4,
    v 0-v 1+2*v 2-3*v 3+4*v 4,v 3-v 4,v 3-2*v 4]

theorem back (v : Coef) : rebuild (shorten v)=v := by
  funext i
  fin_cases i <;> simp [rebuild,shorten,rows] <;> ring

def coordTrace (v : Coef) : ℤ :=
  v 0*moment 0+v 1*moment 1+v 2*moment 2+v 3*moment 3+v 4*moment 4

namespace Model
variable (m : Model K)

theorem times_eq (a b : Coef) :
    value m.t (times a b)=value m.t a*value m.t b := by
  simp only [times,value_add,value_smul,m.shift_eq]
  conv => rhs;lhs;unfold value
  ring

theorem fifth_eq (a : Coef) : value m.t (fifth a)=value m.t a^5 := by
  simp only [fifth,m.times_eq]
  ring

theorem equation_eq {g h : Coef} (c : same (charVec g h) 0) :
    value m.t g^5+value (value m.t g) h=0 := by
  have z := congrArg (value m.t) (funext c)
  simp only [charVec,value_add,value_smul,m.fifth_eq,m.times_eq,
    show value m.t oneC=1 by simp [value,oneC],
    show value m.t 0=0 by simp [value]] at z
  generalize value m.t g=x at z ⊢
  conv => lhs;rhs;unfold value
  linear_combination z

theorem coord_trace (v : Coef) : Algebra.trace ℤ (𝓞 K) (value m.t v)=coordTrace v := by
  rw [value_sum,map_sum]
  simp only [map_smul,m.moments,smul_eq_mul,Fin.sum_univ_succ]
  simp [coordTrace]
  ring

theorem reduced_coords (x : 𝓞 K) : ∃ w, value m.t (rebuild w)=x := by
  obtain ⟨v,rfl⟩ := m.integral x
  exact ⟨shorten v,by rw [back]⟩

end Model
end GB33.Quintic
