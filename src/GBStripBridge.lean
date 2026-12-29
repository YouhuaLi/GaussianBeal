import GBCycle
import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBCrowdBits.Thirteen
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 5000000

def radius (t : ℕ) : ℕ := if 2 ∣ t then 5792 else 9912
def fromTest (d : GBStrip.Test) : Rule := ⟨d.p,d.e,d.bits⟩
def fromMiss (d : GBStrip.Miss) : Hole := ⟨d.i,d.j,d.re,d.im⟩

def entry (b : GBStrip.Box) : Entry :=
  ⟨13,b.x,b.y,b.tests.map fromTest,b.skip.map fromMiss⟩

def ready (b : GBStrip.Box) : Bool :=
  (radius (norm b.x b.y) == b.R) &&
    (b.tests.map fromTest).all (shortValid b.R 13 b.x b.y) &&
    (b.skip.map fromMiss).all (dividesAt b.R b.x b.y)

lemma skipped (j : ℕ) (ms : List GBStrip.Miss) :
    GBStrip.marked j ms = exceptions j (ms.map fromMiss) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [GBStrip.marked,List.map_cons,exceptions,fromMiss,ih]

lemma stripes (R j x y : ℕ) (tests : List GBStrip.Test)
    (ok : (tests.map fromTest).all (shortValid R 13 x y) = true) :
    GBStrip.strip R j tests = row R j (tests.map fromTest) := by
  induction tests with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at ok
    have h := ok.1
    simp only [shortValid,fromTest,Bool.and_eq_true] at h
    have hp : 0 < m.p := (of_decide_eq_true h.1.1.1.1 : Nat.Prime m.p).pos
    have hs : m.e*j + GBStrip.base R m = m.e*j + m.p - ((1+m.e)*R) % m.p :=
      (Nat.add_sub_assoc (Nat.mod_lt _ hp).le _).symm
    rw [GBStrip.strip,GBStrip.applyTest,ih ok.2,List.map_cons,row]
    split
    next hzero =>
      have z := Nat.eq_of_beq_eq_true hzero
      rw [z, Nat.and_zero]
    next =>
      change (m.bits >>> ((m.e*j + GBStrip.base R m) % m.p)) &&& _ = _
      rw [hs]
      rfl

lemma complete_one (b : GBStrip.Box) (pre : ready b = true)
    (rows : GBStrip.covered b = true) : compact radius (entry b) = true := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at pre
  simp only [compact,entry,pre.1.1,Bool.and_eq_true]
  refine ⟨⟨pre.1.2,pre.2⟩,everyOf ?_⟩
  intro j hj
  have ok := GBStrip.extract (b:=b) (start:=0) (n:=GBStrip.width b.R) rows j hj
  rw [Nat.zero_add,GBStrip.clear,stripes b.R j b.x b.y b.tests pre.1.2,skipped] at ok
  split at ok
  next zero =>
    rw [Nat.eq_of_beq_eq_true zero,Nat.zero_or]
    simp
  next => exact ok

theorem complete {bs : List GBStrip.Box} (pre : bs.all ready = true)
    (rows : bs.all GBStrip.covered = true) :
    (bs.map entry).all (checked radius) = true := by
  apply extendBatch
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp hd
  exact complete_one b (List.all_eq_true.mp pre b h) (List.all_eq_true.mp rows b h)

#print axioms complete
end GBCrowdBits.Thirteen
