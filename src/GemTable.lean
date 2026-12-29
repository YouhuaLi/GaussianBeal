import GemFactor
namespace Gem
open GaussianBealOdd
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def spanB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && spanB f start n

theorem readSpan {f : Nat → Bool} {l n i : Nat}
    (h : spanB f l n = true) (hl : l ≤ i) (hu : i < l+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanB,Bool.and_eq_true] at h
    by_cases he : i = l+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def val (p e : ℕ) (z : GaussianInt) : ℕ :=
  ((z.re + (e : ℤ) * z.im) % (p : ℤ)).toNat

def offset (p e : ℕ) : ℕ :=
  p - ((1 + e) * 13307) % p

theorem val_eq {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z = ((z.re : ZMod p) + (e : ZMod p) * (z.im : ZMod p)).val := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  unfold val
  rw [← ZMod.val_intCast (n := p)]
  simp only [Int.toNat_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem val_lt {p : ℕ} (hp : 0 < p) (e : ℕ) (z : GaussianInt) :
    val p e z < p := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp]
  exact ZMod.val_lt _

def evalHom {p e : ℕ} (he : (e * e + 1) % p = 0) : GaussianInt →+* ZMod p :=
  Zsqrtd.lift ⟨(e : ZMod p), by
    rw [Int.cast_neg, Int.cast_one, eq_neg_iff_add_eq_zero]
    have hz := (ZMod.natCast_eq_zero_iff (e * e + 1) p).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hz⟩

theorem cast_val {p e : ℕ} (hp : 0 < p) (he : (e * e + 1) % p = 0)
    (z : GaussianInt) : (val p e z : ZMod p) = evalHom he z := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [val_eq hp, ZMod.natCast_zmod_val, mul_comm (e : ZMod p)]; rfl

theorem val_shift_by {p e k : ℕ} (hp : 0 < p) {b : GaussianInt}
    (hr : -(k : ℤ) ≤ b.re) (hi : -(k : ℤ) ≤ b.im) :
    val p e b = ((b.re + (k : ℤ)).toNat + e * (b.im + (k : ℤ)).toNat +
      (p - ((1 + e) * k) % p)) % p := by
  have shift (x : ℤ) (hx : -(k : ℤ) ≤ x) :
      ((x + (k : ℤ)).toNat : ZMod p) = (x : ZMod p) + (k : ZMod p) := by
    have hn : 0 ≤ x + (k : ℤ) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_add, Int.cast_natCast]
  rw [val_eq hp, ← ZMod.val_natCast p]
  apply congrArg ZMod.val
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, shift b.re hr, shift b.im hi,
    Nat.cast_sub (Nat.mod_lt ((1 + e) * k) hp).le, ZMod.natCast_self, ZMod.natCast_mod]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring



structure Row where
  i : Nat
  x : Nat
  y : Nat
  k : Nat

def delta (r : Row) : G := (r.k : G) * (⟨r.x,r.y⟩ : G)^3

def rows : List Row := [
⟨0,1,0,1⟩,
⟨1,1,1,1⟩,
⟨2,2,0,1⟩,
⟨3,2,1,1⟩,
⟨4,2,2,1⟩,
⟨5,3,0,1⟩,
⟨6,3,1,1⟩,
⟨7,3,2,1⟩,
⟨8,3,3,1⟩,
⟨9,4,0,1⟩,
⟨10,4,1,1⟩,
⟨11,4,2,1⟩,
⟨12,4,3,1⟩,
⟨13,4,4,1⟩,
⟨14,5,0,1⟩,
⟨15,5,1,1⟩,
⟨16,5,2,1⟩,
⟨17,5,3,1⟩,
⟨18,5,4,1⟩,
⟨19,5,5,1⟩,
⟨20,6,0,1⟩,
⟨21,6,1,1⟩,
⟨22,6,2,1⟩,
⟨23,6,3,1⟩,
⟨24,6,4,1⟩,
⟨25,6,5,1⟩,
⟨26,6,6,1⟩,
⟨27,7,0,1⟩,
⟨28,7,1,1⟩,
⟨29,7,2,1⟩,
⟨30,7,3,1⟩,
⟨31,7,4,1⟩,
⟨32,7,5,1⟩,
⟨33,7,6,1⟩,
⟨34,7,7,1⟩,
⟨35,8,0,1⟩,
⟨36,8,1,1⟩,
⟨37,8,2,1⟩,
⟨38,8,3,1⟩,
⟨39,8,4,1⟩,
⟨40,8,5,1⟩,
⟨41,8,6,1⟩,
⟨42,8,7,1⟩,
⟨43,9,0,1⟩,
⟨44,9,1,1⟩,
⟨45,9,2,1⟩,
⟨46,9,3,1⟩,
⟨47,9,4,1⟩,
⟨48,9,5,1⟩,
⟨49,10,0,1⟩,
⟨50,10,1,1⟩,
⟨51,10,2,1⟩,
⟨52,10,3,1⟩,
⟨53,10,4,1⟩,
⟨54,1,0,49⟩,
⟨55,1,1,49⟩,
⟨56,2,0,49⟩,
⟨57,2,1,49⟩,
⟨58,2,2,49⟩]

def checkRow (k x y : Nat) :=
  let v := k^2*(x^2+y^2)^3
  v == 0 || decide (1600000 < v) ||
    rows.any (fun r => r.x == x && r.y == y && r.k == k && decide (r.i < 60))

def coverK (k : Nat) := spanB (fun x => spanB (checkRow k x) 0 (x+1)) 0 12
theorem covered : coverK 1 = true ∧ coverK 49 = true := by decide +kernel

structure Gate where
  p : Nat
  e : Nat
  cubes : Nat
  table : Nat

def uVal (g : Gate) (x y : Nat) :=
  (x+g.e*y+(g.p-(1+g.e)*106%g.p))%g.p
def vVal (g : Gate) (u : Nat) (r : Row) := (u+val g.p g.e (delta r))%g.p
def score (p u v : Nat) := (v^7+(p-u^7%p))%p
def fetch (g : Gate) (u : Nat) := g.table >>> (60*u)
def gateOK (g : Gate) (r : Row) (u : Nat) : Bool :=
  let v := vVal g u r
  (fetch g u).testBit r.i || (u == 0 && v == 0) || !(g.cubes.testBit (score g.p u v))
def valid (g : Gate) : Bool :=
  decide (1 < g.p) && ((g.e*g.e+1)%g.p == 0) &&
  spanB (fun z => g.cubes.testBit (z^3%g.p)) 0 g.p &&
  rows.all (fun r => spanB (gateOK g r) 0 g.p)

def reprB (x y : Nat) : G := ⟨(x:ℤ)-106,(y:ℤ)-106⟩
def Pass (r : Row) (x y : Nat) : Prop :=
  ∀ g : Gate, 1 < g.p → (g.e*g.e+1)%g.p = 0 →
    let u := uVal g x y
    let v := vVal g u r
    (u ≠ 0 ∨ v ≠ 0) ∧ ∃ z < g.p, score g.p u v = z^3%g.p

theorem readGate {r : Row} {x y : Nat} {g : Gate} (hr : r ∈ rows)
    (pass : Pass r x y) (ok : valid g = true) :
    (fetch g (uVal g x y)).testBit r.i = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hp,he⟩,hc⟩,hv⟩ := ok
  obtain ⟨ne,z,hz,h⟩ := pass g hp he
  have hit := readSpan hc (Nat.zero_le z) (by omega)
  have hu : uVal g x y < g.p := Nat.mod_lt _ (by omega)
  have a := readSpan (hv r hr) (Nat.zero_le (uVal g x y)) (by omega)
  simp only [gateOK,h,hit,Bool.not_true,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at a
  exact a.resolve_right (fun e => ne.elim (fun f => f e.1) (fun f => f e.2))

def scan (x y acc : Nat) : List Gate → Bool
  | [] => rows.all fun r => !(acc.testBit r.i) || decide (reprB x y + delta r = 0)
  | g::gs =>
    let z := acc &&& fetch g (uVal g x y)
    z == 0 || scan x y z gs

theorem readScan {r : Row} {x y acc : Nat} {gs : List Gate}
    (hr : r ∈ rows) (pass : Pass r x y) (hit : acc.testBit r.i = true)
    (ok : gs.all valid = true) (s : scan x y acc gs = true) : reprB x y + delta r = 0 := by
  induction gs generalizing acc with
  | nil =>
    rw [scan,List.all_eq_true] at s
    simpa [hit] using s r hr
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have nextBit : (acc &&& fetch g (uVal g x y)).testBit r.i = true := by
      rw [Nat.testBit_and,hit,readGate hr pass ok.1]; rfl
    rw [scan,Bool.or_eq_true] at s
    rcases s with h|h
    · rw [beq_iff_eq.mp h] at nextBit
      simp at nextBit
    · exact ih nextBit ok.2 h

def dist (x : Nat) := (x-106)+(106-x)
def examine (gs : List Gate) (x y : Nat) :=
  let w := dist x ^ 2 + dist y ^ 2
  decide (w < 2) || decide (2^94 ≤ w^7) || scan x y (2^60-1) gs

theorem glue {f : Nat → Bool} {l a b : Nat} (p : spanB f l a = true)
    (q : spanB f (l+a) b = true) : spanB f l (a+b) = true := by
  induction b with
  | zero => exact p
  | succ b ih =>
    rw [spanB,Bool.and_eq_true] at q
    rw [Nat.add_succ,spanB,Bool.and_eq_true,← Nat.add_assoc]
    exact ⟨q.1,ih q.2⟩
end Gem
