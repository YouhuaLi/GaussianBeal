import CQCatalog
namespace QuarticOdd.Axis
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
theorem axis0 : group ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis1 : group ⟨1,1⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis2 : group ⟨1,2⟩ ⟨1,2⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
