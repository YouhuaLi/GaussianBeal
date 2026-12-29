import G5Gate

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

open scoped Quintic
open Quintic (view L F red)
def sign (b : Bool) : ℤ := if b then 2 else -2
theorem view_residue (b : Bool) (a : G) : residue 5 (sign b) a=((view b a).val:ℤ) := by
  have e : view b a=((a.re+sign b*a.im:ℤ):F) := by
    cases b
    · rw [Quintic.vminus];simp [sign];ring
    rw [Quintic.vplus];simp [sign]
  rw [e,ZMod.val_intCast];rfl

set_option maxHeartbeats 8000000 in
theorem lift25 : ∀ a b : L, (H a b=1 ∨ H a b=24) →
    H ((red a).val:L) ((red b).val:L)=1 ∨
    H ((red a).val:L) ((red b).val:L)=24 := by decide +kernel

theorem fifth_gate {r s : G} (t : Targets r s) (b : Bool) :
    tuple 5 (sign b) r s∈GoldenScan.use5 := by
  obtain ⟨w,e,c⟩ := t.second
  have n : view b w≠0 := by
    rintro g
    obtain ⟨x,y,z⟩ := c
    have f := congrArg (view b) z
    rw [map_add,map_mul,map_mul,map_ofNat,show (5:F)=0 by decide,g,mul_zero,mul_zero,
      zero_add,map_one] at f
    exact zero_ne_one f
  let k := Quintic.proj b
  have m : H (k r) (k s)=1 ∨ H (k r) (k s)=24 := by
    rw [←H_mod,e,map_pow]
    exact (by decide +kernel : ∀ t : L, red t≠0 → t^10=1 ∨ t^10=24) (k w) n
  have a := lift25 _ _ m
  refine List.mem_filter.mpr ⟨grid_mem r s (by decide) _,?_⟩
  have q : ∀ u v : ℤ, ((GoldenScan.H u v):L)=H (u:L) (v:L) := H_cast
  rw [GoldenScan.gate5,tuple,decide_eq_true_eq]
  change GoldenScan.H (residue 5 (sign b) r) (residue 5 (sign b) s)%25=1 ∨
    GoldenScan.H (residue 5 (sign b) r) (residue 5 (sign b) s)%25=24
  rw [view_residue,view_residue]
  have z (x : ℤ) : x%25=1 ∨ x%25=24 ↔ (x:L)=1 ∨ (x:L)=24 := by
    rw [←Int.cast_one (R:=L),←Int.cast_ofNat (R:=L) 24,ZMod.intCast_eq_intCast_iff',
      ZMod.intCast_eq_intCast_iff']
    norm_num
  rw [z,q,Int.cast_natCast,Int.cast_natCast]
  exact a
end GB33.Golden
