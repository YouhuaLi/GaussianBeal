import Q5Period
import QuinticScan

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

def pack (v : Coef) : QuinticScan.P := (v 0,v 1,v 2,v 3,v 4)
def unpack : QuinticScan.P → Coef
  | (a,b,c,d,e) => ![a,b,c,d,e]

theorem unpack_pack (v : Coef) : unpack (pack v)=v := by
  funext i;fin_cases i <;> rfl

theorem pack_times (v w : Coef) :
    QuinticScan.times (pack v) (pack w)=pack (times v w) := by
  simp only [QuinticScan.times,pack,times,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [shiftT]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem pack_basis (v : Coef) :
    QuinticScan.fromBasis (pack v)=pack (rebuild v) := by
  simp [QuinticScan.fromBasis,pack,rebuild,rows]
  ring_nf
  simp

theorem pack_output (v : Coef) :
    QuinticScan.out (pack v)=pack (output v) := by
  simp only [QuinticScan.out,pack_basis,pack_times,output,fifth,
    show ((25,-41,12,32,-15):QuinticScan.P)=pack phase from rfl]

def residues (w : Coef) (p : ℤ) : Coef := fun i => w i%p

theorem gate_of {w : Coef} (h : Necessary (output w)) {p : ℤ}
    (hp : p=4 ∨ p=9 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13) :
    QuinticScan.gate p (pack (residues w p))=true := by
  have k : ∀ i,p∣w i-residues w p i :=
    fun i => ⟨w i/p,by unfold residues;linear_combination -(Int.emod_add_mul_ediv (w i) p)⟩
  have a := output_mod p k
  rw [QuinticScan.gate,pack_output]
  simp only [pack]
  have a0 := a 0
  have a1 := a 1
  have a2 := a 2
  have a3 := a 3
  have a4 := a 4
  unfold Necessary at h
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [period] at a0 a1 a2 a3 a4 ⊢ <;> omega

theorem exact_of {w : Coef} (h : Necessary (output w)) :
    QuinticScan.exactReject (pack w)=false := by
  rw [QuinticScan.exactReject,pack_output]
  simp [pack,h.1,h.2.1]

end GB33.Quintic
