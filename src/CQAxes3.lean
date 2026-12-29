import CQCatalog
namespace QuarticOdd.Axis
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
theorem axis9 : group ⟨3,0⟩ ⟨1,0⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis10 : group ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ = true := by decide +kernel
theorem axis11 : group ⟨3,2⟩ ⟨3,2⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
