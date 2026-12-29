import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis4 : group ⟨1,4⟩ ⟨1,4⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis5 : group ⟨1,5⟩ ⟨1,1⟩ ⟨3,2⟩ = true := by decide +kernel
end FourthEleven.Axis
