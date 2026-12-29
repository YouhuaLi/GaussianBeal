import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
theorem axis10 : group ⟨2,4⟩ ⟨1,1⟩ ⟨1,2⟩ = true := by decide +kernel
theorem axis11 : group ⟨2,5⟩ ⟨2,5⟩ ⟨1,0⟩ = true := by decide +kernel
end FourthEleven.Axis
