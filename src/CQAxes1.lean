import CQCatalog
namespace QuarticOdd.Axis
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
theorem axis3 : group ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ = true := by decide +kernel
theorem axis4 : group ⟨1,4⟩ ⟨1,4⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis5 : group ⟨2,0⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
