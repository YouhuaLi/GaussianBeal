import Q5Matrix

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

section
variable {A : Type} [CommRing A]

def d3 (M : Matrix (Fin 3) (Fin 3) A) :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1
  - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0
  + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

theorem det3 (M : Matrix (Fin 3) (Fin 3) A) : M.det=d3 M := Matrix.det_fin_three M

def minor {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) A) (i : Fin (n+1)) :=
  M.submatrix Fin.succ i.succAbove

def d4 (M : Matrix (Fin 4) (Fin 4) A) :=
  M 0 0*d3 (minor M 0)
  - M 0 1*d3 (minor M 1)
  + M 0 2*d3 (minor M 2)
  - M 0 3*d3 (minor M 3)

theorem det4 (M : Matrix (Fin 4) (Fin 4) A) : M.det=d4 M := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,det3]
  norm_num [d4,minor]
  ring

def d5 (M : Matrix (Fin 5) (Fin 5) A) :=
  M 0 0*d4 (minor M 0)
  - M 0 1*d4 (minor M 1)
  + M 0 2*d4 (minor M 2)
  - M 0 3*d4 (minor M 3)
  + M 0 4*d4 (minor M 4)

theorem det5 (M : Matrix (Fin 5) (Fin 5) A) : M.det=d5 M := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,det4]
  norm_num [d5,minor]
  ring

end

def nm (v : Coef) := d5 (matrix v)

theorem Model.norm (m : Model K) (v : Coef) :
    Algebra.norm ℤ (value m.t v)=nm v := by rw [m.norm_eq,det5];rfl


end GB33.Quintic
