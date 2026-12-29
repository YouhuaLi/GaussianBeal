import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis0 : group ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis1 : group ⟨1,1⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
end FourthEleven.Axis
