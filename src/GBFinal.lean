import GBBranches
import GBResources
import GBOrbit

/- The only missing input to the forward implication is the packet of
   39 frozen statements. In particular no height or search oracle is assumed. -/
namespace GaussianBeal.Crowd

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000

theorem exactTasks : Packet ↔ HeleniusUnique := completeUsing inputs

theorem classification : Packet ↔ Classification :=
  exactTasks.trans endpoint_iff

theorem exactlyOne : Packet ↔ HeleniusOrbit.OneOrbit :=
  classification.trans HeleniusOrbit.one_iff.symm

theorem ordered (all : Packet) : Nonempty (Fin 24 ≃ HeleniusOrbit.Witness) :=
  HeleniusOrbit.enumerate (classification.mp all)

theorem orderedList (all : Packet) :
    Inventory.entries.Nodup ∧ Inventory.entries.length = 24 ∧
    ∀ a b c : G, ∀ x y z : ℕ,
      Counterexample a b c x y z ↔ (a,b,c,x,y,z) ∈ Inventory.entries :=
  ⟨Inventory.complete_count.1,Inventory.complete_count.2,
   fun a b c x y z => (classification.mp all a b c x y z).trans Inventory.mem_iff.symm⟩

#print axioms exactTasks
#print axioms classification
#print axioms exactlyOne
#print axioms ordered
#print axioms orderedList
end GaussianBeal.Crowd
