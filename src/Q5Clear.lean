import Q5Done0
import Q5Done1
import Q5Done2
import Q5Done3
import Q5Done4
import Q5Done5
import Q5Done6
import Q5Done7
import Q5Done8
import Q5Done9
import Q5Done10
import Q5Done11
import Q5Done12
import Q5Done13
import Q5Done14
import Q5Done15
namespace Sieve335
open QuinticScan
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem clearing {x y z : P} (hx : x∈more4) (hy : y∈more9) (hz : z∈more5) : visit x y z=true := by
  have h : more9.all (finish x)=true := by
    simp only [more4,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fixed0
    · exact fixed1
    · exact fixed2
    · exact fixed3
    · exact fixed4
    · exact fixed5
    · exact fixed6
    · exact fixed7
    · exact fixed8
    · exact fixed9
    · exact fixed10
    · exact fixed11
    · exact fixed12
    · exact fixed13
    · exact fixed14
    · exact fixed15
  have t := List.all_eq_true.mp h y hy
  exact List.all_eq_true.mp t z hz
end Sieve335
