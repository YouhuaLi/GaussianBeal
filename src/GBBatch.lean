/-
Batch verification for boxes that may retain non-coprime points.
Each ignored bit carries a Gaussian quotient checked by exact equality.
-/
import GBBitRows
import GBParity

namespace GBCrowdBits
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open Zsqrtd

structure Hole where
  i : ℕ
  j : ℕ
  re : ℤ
  im : ℤ

def quotient (q : Hole) : GaussianInt := ⟨q.re,q.im⟩

def dividesAt (R x y : ℕ) (q : Hole) : Bool :=
  let z := gauss x y * quotient q
  decide ((q.i : ℤ) = z.re + R) && decide ((q.j : ℤ) = z.im + R)

def exceptions (j : ℕ) : List Hole → ℕ
  | [] => 0
  | q::qs => (if q.j = j then 2^q.i else 0) ||| exceptions j qs

variable {a b c : GaussianInt} {n x y R i j : ℕ}

theorem justified {qs : List Hole}
    (ok : qs.all (dividesAt R x y) = true)
    (hi : (i : ℤ) = b.re + R) (hj : (j : ℤ) = b.im + R)
    (hit : (exceptions j qs).testBit i = true) : gauss x y ∣ b := by
  induction qs with
  | nil => simp [exceptions] at hit
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [exceptions,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · split_ifs at h with hj'
      · rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        have hq := ok.1
        simp only [dividesAt,Bool.and_eq_true,decide_eq_true_eq,h,hj'] at hq
        refine ⟨quotient q,?_⟩
        exact Zsqrtd.ext (add_right_cancel (hi.symm.trans hq.1))
          (add_right_cancel (hj.symm.trans hq.2))
      · simp at h
    · exact ih ok.2 h

structure Entry where
  n : ℕ
  x : ℕ
  y : ℕ
  rules : List Rule
  holes : List Hole

def norm (x y : ℕ) := x*x + y*y

def key (d : Entry) := (d.n,d.x,d.y)

def checked (radius : ℕ → ℕ) (d : Entry) : Bool :=
  let R := radius (norm d.x d.y)
  d.rules.all (valid R d.n d.x d.y) &&
    d.holes.all (dividesAt R d.x d.y) &&
    every (fun j => (row R j d.rules ||| exceptions j d.holes) == exceptions j d.holes)
      (width R)

theorem excludeOne {radius : ℕ → ℕ} {fs : List Rule} {qs : List Hole}
    (ok : checked radius ⟨n,x,y,fs,qs⟩ = true)
    (hb : b.norm.natAbs < (radius (norm x y)+1)^2)
    (hc : 2 ≤ (gauss x y).norm.natAbs)
    (bc : IsCoprime b (gauss x y)) :
    a^3 + b^5 ≠ gauss x y ^ n := by
  intro eqn
  let R := radius (norm x y)
  obtain ⟨br,bi⟩ := GBCrowdBounds.coordinates b le_rfl hb
  let i := (b.re + R).toNat
  let j := (b.im + R).toNat
  have hi : (i : ℤ) = b.re + R := by dsimp [i,R]; omega
  have hj : (j : ℤ) = b.im + R := by dsimp [j,R]; omega
  have il : i < width R := by unfold width; omega
  have jl : j < width R := by unfold width; omega
  simp only [checked,Bool.and_eq_true] at ok
  have live := inRow ok.1.1 eqn hi hj il
  have bound : row R j fs ||| exceptions j qs = exceptions j qs := by
    simpa only [beq_iff_eq] using applyEvery ok.2 jl
  have h : (exceptions j qs).testBit i = true := by
    change (row R j fs).testBit i = true at live
    rw [← bound, Nat.testBit_or, live, Bool.true_or]
  have dvd := justified ok.1.2 hi hj h
  exact ((GBCrowdParity.nontrivial_iff _).mp hc).2 (bc.symm.isUnit_of_dvd dvd)

theorem excludeBatch {radius : ℕ → ℕ} {data : List Entry}
    (ok : data.all (checked radius) = true)
    (mem : (n,x,y) ∈ data.map key)
    (hb : b.norm.natAbs < (radius (norm x y)+1)^2)
    (hc : 2 ≤ (gauss x y).norm.natAbs)
    (bc : IsCoprime b (gauss x y)) :
    a^3 + b^5 ≠ gauss x y ^ n := by
  obtain ⟨⟨m,u,v,fs,qs⟩,h,e⟩ := List.mem_map.mp mem
  simp only [key,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact excludeOne (List.all_eq_true.mp ok _ h) hb hc bc

def catalogue (ns : List ℕ) (limit : ℕ) (gate : ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) :=
  ns.flatMap fun m => (List.range (limit+1)).flatMap fun u =>
    ((List.range (u+1)).filter (fun v => gate m (norm u v))).map fun v => (m,u,v)

theorem inside {ns : List ℕ} {limit : ℕ} {gate : ℕ → ℕ → Bool}
    (hn : n ∈ ns) (hx : x ≤ limit) (hy : y ≤ x) (ok : gate n (norm x y) = true) :
    (n,x,y) ∈ catalogue ns limit gate :=
  List.mem_flatMap.mpr ⟨n,hn,List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),ok⟩,rfl⟩⟩⟩

theorem repr_sector (sec : 0 ≤ c.im ∧ c.im ≤ c.re) :
    ∃ x y : ℕ, c = gauss x y ∧ y ≤ x ∧ c.norm.natAbs = norm x y := by
  let x := c.re.toNat
  let y := c.im.toNat
  have h : c = gauss x y := Zsqrtd.ext (by simp [x,gauss,Int.toNat_of_nonneg (sec.1.trans sec.2)])
    (by simp [y,gauss,Int.toNat_of_nonneg sec.1])
  refine ⟨x,y,h,Int.toNat_le_toNat sec.2,?_⟩
  rw [h]
  have e : (gauss x y).norm = (norm x y : ℤ) := by
    simp [Zsqrtd.norm_def,gauss,norm]
  rw [e,Int.natAbs_natCast]

#print axioms excludeBatch
#print axioms repr_sector
end GBCrowdBits
