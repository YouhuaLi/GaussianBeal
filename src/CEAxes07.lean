import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis14 : group ⟨3,2⟩ ⟨3,2⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis15 : group ⟨3,3⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
end FourthEleven.Axis
