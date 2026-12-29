import CEAxes00
import CEAxes01
import CEAxes02
import CEAxes03
import CEAxes04
import CEAxes05
import CEAxes06
import CEAxes07
import CEAxes08
import CEAxes09
import CEAxes10
import CEAxes11
import CEWrap
namespace FourthEleven.Axis
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

theorem tableComplete : ∀ w ∈ catalog, group w.1 w.2.1 w.2.2 = true := by
  simp only [catalog,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨axis0,axis1,axis2,axis3,axis4,axis5,axis6,axis7,axis8,axis9,axis10,axis11,axis12,axis13,axis14,axis15,axis16,axis17,axis18,axis19,axis20,axis21,axis22,axis23⟩

theorem noAxis {c p q : G} {f : Form} (ha : f.a=0) (rb : Reg f.b)
    (h : Tight 5 c f p q) (r0 : 0≤c.re) (s0 : 0≤c.im)
    (cm : 2≤N c) (hc : N c^11<2^194) : False := by
  have cz : c≠0 := by
    intro he
    rw [he] at cm
    exact (by decide : ¬ 2≤N 0) cm
  have hm : N c≤203739 := by
    by_contra! e
    have l := Nat.pow_le_pow_left (show 203740≤N c from e) 11
    omega
  exact sufficesTable ha rb h r0 s0 cm hc cz hm tableComplete
#print axioms noAxis
end FourthEleven.Axis
