import Q5Ray
import G5Field61
namespace Grid335
open Sieve335
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem powers61 : powers field61=true := by decide +kernel
theorem test61I0 : spanB (rowOk field61) 0 61=true := by decide +kernel
theorem audit61 : audited field61 := ⟨powers61,test61I0⟩
end Grid335
