import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis8 : group ⟨2,2⟩ ⟨1,1⟩ ⟨1,0⟩ = true := by decide +kernel
theorem axis9 : group ⟨2,3⟩ ⟨2,3⟩ ⟨1,0⟩ = true := by decide +kernel
end FourthEleven.Axis
