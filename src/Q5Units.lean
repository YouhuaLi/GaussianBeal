import Q5Chart

noncomputable section
namespace GB33.Quintic
open NumberField Module
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
variable {K : Type} [Field K] [NumberField K]

/-- Expand the five coefficients in t=(t+1)-1. -/
def translate (a : Coef) : Vec :=
  (((a 0-a 1+a 2-a 3+a 4:ℤ):F),
   ((a 1-2*a 2+3*a 3-4*a 4:ℤ):F),
   ((a 2-3*a 3+6*a 4:ℤ):F),
   ((a 3-4*a 4:ℤ):F),a 4)

theorem Chart.translate_eq {A : Type} [CommRing A] (r : Chart A) (v : Coef) :
    r.eval (translate v)=value (r.e-1) v := by
  simp only [translate,Chart.eval,map_intCast,value]
  push_cast
  ring

open Model
def unit1 : Coef := ![1,-1,0,1,0]
def unit2 : Coef := ![-3,5,-2,-4,2]
def code (l : Labels) : Vec :=
  Vec.mul (Vec.pow (translate unit1) l.1.val) (Vec.pow (translate unit2) l.2.val)

set_option maxHeartbeats 6000000 in
theorem codes_distinct : ∀ i j : Labels, code i=code j → i=j := by decide +kernel

theorem code_lead : ∀ i : Labels, (code i).1=1 := by decide +kernel

theorem codes_separate {i j : Labels} {a : F}
    (h : code i=Vec.mul (code j) (Vec.scalar a)) : i=j := by
  have e := congrArg Prod.fst h
  change (code i).1=(code j).1*a at e
  rw [code_lead,code_lead,one_mul] at e
  rw [←e] at h
  apply codes_distinct
  rw [h]
  rcases code j with ⟨x,b,c,d,y⟩
  simp [Vec.mul,Vec.scalar]

namespace Model
variable (m : Model K)

theorem reduced (v : Coef) : out (value m.t v)=m.chart.eval (translate v) := by
  rw [value_map,m.t_param,m.chart.translate_eq]

def first : (𝓞 K)ˣ := (m.unit_of_norm unit1 (by decide +kernel)).unit
def second : (𝓞 K)ˣ := (m.unit_of_norm unit2 (by decide +kernel)).unit

def units (l : Labels) : (𝓞 K)ˣ := m.first^l.1.val*m.second^l.2.val

theorem units_mod (l : Labels) : out (m.units l : 𝓞 K)=m.chart.eval (code l) := by
  simp only [units,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,code,m.chart.mul,m.chart.pow,
    ←m.reduced]
  rfl

theorem units_independent (i j : Labels) (w : (𝓞 K)ˣ)
    (h : m.units i=m.units j*w^5) : i=j := by
  obtain ⟨a,e⟩ := m.scalar_fifth w
  have k : out (m.units i : 𝓞 K)=out (m.units j : 𝓞 K)*out ((w:𝓞 K)^5) := by
    rw [h,Units.val_mul,Units.val_pow_eq_pow_val,map_mul]
  rw [m.units_mod,m.units_mod,e,←m.chart.scalar,←m.chart.mul] at k
  exact codes_separate (m.chart.inj k)

/-- A complete set of representatives of the units modulo fifth powers. -/
theorem complete (x : (𝓞 K)ˣ) :
    ∃ l : Labels, ∃ w : (𝓞 K)ˣ, x=m.units l*w^5 :=
  m.full_classes m.units m.units_independent x

end Model
end GB33.Quintic
