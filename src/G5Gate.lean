import G5Three
import GoldenScan

noncomputable section
namespace GB33.Golden
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Cyclo
variable {x y u : G} {d : S} {j : ℕ} {v : R}

variable {r s : G}
def residue (p : ℕ) (i : ℤ) (z : G) : ℤ := (z.re+i*z.im)%(p:ℤ)
def tuple (p : ℕ) (i : ℤ) (r s : G) := (residue p i r,residue p i s)

def split (p : ℕ) (i : ℤ) (e : (i:ZMod p)*i= -1) : G →+* ZMod p :=
  Zsqrtd.lift ⟨i,by simpa using e⟩

theorem split_value (z : G) (p : ℕ) (i : ℤ) (e : (i:ZMod p)*i= -1) :
    (residue p i z:ZMod p)=split p i e z := by
  have h : split p i e z=((z.re+i*z.im:ℤ):ZMod p) := by
    simp [split,Zsqrtd.lift_apply_apply,mul_comm]
  rw [h,ZMod.intCast_eq_intCast_iff',residue,Int.emod_emod]

theorem grid_mem (r s : G) {p : ℕ} (g : 0<p) (i : ℤ) :
    tuple p i r s ∈ GoldenScan.grid p := by
  have h (x : G) : (residue p i x).toNat<p ∧ ((residue p i x).toNat:ℤ)=residue p i x := by
    have e := Int.emod_lt_of_pos (x.re+i*x.im) (show (p:ℤ)>0 by omega)
    have n := Int.emod_nonneg (x.re+i*x.im) (show (p:ℤ)≠0 by omega)
    unfold residue;omega
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (h r).1,List.mem_map.mpr ⟨_,
    List.mem_range.mpr (h s).1,Prod.ext (h r).2 (h s).2⟩⟩

theorem H_mod {A : Type} [CommRing A] (g : G →+* A) (r s : G) :
    g (H r s)=H (g r) (g s) := by simp [H,P,Q,R4,map_ofNat]
theorem H_cast {A : Type} [CommRing A] (u v : ℤ) :
    (GoldenScan.H u v:A)=H (u:A) (v:A) := by
  simp [GoldenScan.H,GoldenScan.P,GoldenScan.Q,H,P,Q,R4]

theorem gate_ok (t : Targets r s) (p : ℕ) [NeZero p] (i : ℤ) (e : (i:ZMod p)*i= -1) :
    GoldenScan.gate p (tuple p i r s)=true := by
  let g := split p i e
  obtain ⟨w,b,_⟩ := t.second
  obtain ⟨y,a⟩ := t.first
  rw [GoldenScan.gate,Bool.and_eq_true]
  constructor
  · apply List.any_eq_true.mpr
    refine ⟨(g w).val,List.mem_range.mpr (ZMod.val_lt _),decide_eq_true ?_⟩
    apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    change (GoldenScan.H (residue p i r) (residue p i s):ZMod p)=(((g w).val:ℤ)^10:ℤ)
    rw [H_cast,split_value r p i e,split_value s p i e,←H_mod,b,map_pow,
      Int.cast_pow,Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id]
  apply List.any_eq_true.mpr
  refine ⟨(g y).val,List.mem_range.mpr (ZMod.val_lt _),decide_eq_true ?_⟩
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  change (GoldenScan.P (residue p i r) (residue p i s):ZMod p)=((-3*((g y).val:ℤ)^2):ℤ)
  have f : g (P r s)=P (g r) (g s) := by simp [P,map_ofNat]
  have u : ∀ a b : ℤ, (GoldenScan.P a b:ZMod p)=P (a:ZMod p) (b:ZMod p) :=
    fun a b => by simp [GoldenScan.P,P]
  rw [u,split_value r p i e,split_value s p i e,←f,a,map_mul,map_neg,map_ofNat,map_pow]
  push_cast
  simp [g]

end GB33.Golden
