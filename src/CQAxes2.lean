import CQCatalog
namespace QuarticOdd.Axis
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
theorem axis6 : group ⟨2,1⟩ ⟨2,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis7 : group ⟨2,2⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis8 : group ⟨2,3⟩ ⟨2,3⟩ ⟨1,0⟩ = true := by decide +kernel
end QuarticOdd.Axis
