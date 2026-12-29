import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis6 : group ⟨2,0⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis7 : group ⟨2,1⟩ ⟨2,1⟩ ⟨1,0⟩ = true := by decide +kernel
end FourthEleven.Axis
