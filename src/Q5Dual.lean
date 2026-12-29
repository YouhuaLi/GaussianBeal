import Q5Coordinates

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def dual : Fin 5 → Coef := ![
  ![8,-10,-1,4,-1],
  ![-2,7,-5,-1,1],
  ![6,-3,0,0,0],
  ![-2,1,-2,-1,1],
  ![0,-1,-6,-1,2]]

def weight : Fin 5 → Coef := ![
  ![-1116,-369,1665,-108,-234],
  ![2736,-4896,2655,1998,-1116],
  ![-972,2187,1215,-486,-243],
  ![1224,-954,-450,1377,666],
  ![3816,-1206,-3555,153,684]]

def polyC : Fin 5 → Coef := ![
  ![-15045919506432,15413507621145,9455253930,-498150,-4050],
  ![-7717186558368,-1452073663755,-71134558830,66442275,-6750],
  ![27113235502176,2946332818845,3874204890,1476225,0],
  ![-111577100832,-7652455155,-227797920,-3341250,-21600],
  ![-14693280768,572007958245,3958382520,10685925,-4050]]

def radius : Fin 5 → ℤ := ![4726,12515,2027,21755,5958]
def limit : Fin 5 → ℤ := ![562,683,475,763,589]

def envelope (h : Coef) (r : ℤ) :=
  |h 0| + |h 1| *r + |h 2| *r^2 + |h 3| *r^3 + |h 4| *r^4

set_option maxHeartbeats 12000000 in
theorem certificate : ∀ i : Fin 5,
    same (fifth (dual i)) (times phase (weight i)) ∧
    same (charVec (weight i) (polyC i)) 0 ∧
    0<radius i ∧ envelope (polyC i) (radius i)<radius i^5 ∧
    0<limit i ∧ radius i*90000000000000≤(6*limit i)^5 := by decide +kernel

theorem trace_table : ∀ i j : Fin 5, coordTrace (times (dual i) (rows j))=
    if i=j then 30 else 0 := by decide +kernel

namespace Model
variable (m : Model K)
theorem dual_weight (i : Fin 5) :
    (value m.t (dual i))^5=value m.t phase*value m.t (weight i) := by
  rw [←m.times_eq,←m.fifth_eq,funext (certificate i).1]

theorem dual_trace (i : Fin 5) (w : Coef) :
    Algebra.trace ℤ (𝓞 K) (value m.t (dual i)*value m.t (rebuild w))=30*w i := by
  have g (j : Fin 5) :
      Algebra.trace ℤ (𝓞 K) (value m.t (dual i)*value m.t (rows j))=if i=j then 30 else 0 := by
    rw [←m.times_eq,m.coord_trace,trace_table]
  have h (j : Fin 5) :
      value m.t (dual i)*value m.t (w j • rows j)=
        w j • (value m.t (dual i)*value m.t (rows j)) := by
    rw [value_smul,zsmul_eq_mul];ring
  simp only [rebuild,value_add,mul_add,h,map_add,map_smul,g,smul_eq_mul]
  fin_cases i <;> norm_num <;> ring

end Model
end GB33.Quintic
