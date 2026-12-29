import Q5End
import Q5Proj7
import Q5Proj11
import Q5Proj13
import S5Cap

noncomputable section
namespace GB33.Quintic
open Sieve335 Cyclo QuinticScan
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
theorem no_diagonal {v : R} (h : Diagonal v) : False := by
  obtain ⟨w,b,h⟩ := needs h
  exact empty_if (m7:=pad7) (m11:=pad11) (m13:=pad13)
    (fun _ _ _ hx hy hz => clearing hx hy hz) proj7 proj11 proj13
    ⟨align7D0,align7D1,align7D2,align7D3,align7D4⟩
    ⟨align11D0,align11D1,align11D2,align11D3,align11D4⟩
    ⟨align13D0,align13D1,align13D2,align13D3,align13D4⟩
    b h



theorem only_untwisted {a b c : G} (h : Solution a b c 3 3 5) :
    ∃ j v, j≤1 ∧ Narrow j (rho^j*v^5) := by
  rcases cases_five h (cap335 h) with ⟨j,v,hj,e⟩|⟨v,w⟩
  · refine ⟨j,v,hj,?_⟩
    simpa [lin,coeff] using e
  exact (no_diagonal w).elim
#print axioms only_untwisted
end GB33.Quintic
