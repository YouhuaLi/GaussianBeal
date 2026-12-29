import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis16 : group ⟨3,4⟩ ⟨2,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis17 : group ⟨4,0⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
end FourthEleven.Axis
