import CQCatalog
namespace QuarticOdd.Axis
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
theorem axis12 : group ⟨3,3⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis13 : group ⟨4,0⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis14 : group ⟨4,1⟩ ⟨4,1⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
