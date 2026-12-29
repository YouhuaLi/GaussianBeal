import GBOrder

namespace GaussianBeal.Crowd
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000


-- @@ L-gaussian-beal-five-five-prime
def FiveFivePrime : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 5 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ 5 ≠ c ^ r)


-- @@ L-gaussian-beal-five-seven-prime
def FiveSevenPrime : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 7 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ 7 ≠ c ^ r)


-- @@ L-gaussian-beal-five-large-pair
def FiveLargePair : Prop := (by
  classical
  exact ∀ q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime q → Nat.Prime r → 11 ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 5 + b ^ q ≠ c ^ r)


-- @@ L-gaussian-beal-large-prime-triple
def LargePrimeTriple : Prop := (by
  classical
  exact ∀ p q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime p → Nat.Prime q → Nat.Prime r → 7 ≤ p → p ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ p + b ^ q ≠ c ^ r)


-- @@ L-gaussian-beal-fourth-sum
def FourthSum : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 5 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 4 ≠ c ^ r)


-- @@ L-gaussian-beal-fourth-difference
def FourthDifference : Prop := (by
  classical
  exact ∀ p : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime p → 5 ≤ p →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ p + b ^ 4 ≠ c ^ 4)


-- @@ L-gaussian-beal-four-five-five
def FourFiveFive : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 5 ≠ c ^ 5)


-- @@ L-gaussian-beal-four-five-seven
def FourFiveSeven : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 5 ≠ c ^ 7)


-- @@ L-gaussian-beal-four-five-large
def FourFiveLarge : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 11 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ 5 ≠ c ^ r)


-- @@ L-gaussian-beal-four-prime-pair
def FourPrimePair : Prop := (by
  classical
  exact ∀ q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime q → Nat.Prime r → 7 ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 4 + b ^ q ≠ c ^ r)


-- @@ L-gaussian-beal-cubes-five
def CubesFive : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 5)


-- @@ L-gaussian-beal-cubes-seven
def CubesSeven : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 7)


-- @@ L-gaussian-beal-cubes-eleven
def CubesEleven : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 11)


-- @@ L-gaussian-beal-cubes-thirteen
def CubesThirteen : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ 13)


-- @@ L-gaussian-beal-cubes-large
def CubesLarge : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 17 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 3 ≠ c ^ r)


-- @@ L-gaussian-beal-cube-seven-seven
def CubeSevenSeven : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 7 ≠ c ^ 7)


-- @@ L-gaussian-beal-cube-seven-large
def CubeSevenLarge : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 11 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 7 ≠ c ^ r)


-- @@ L-gaussian-beal-cube-large-pair
def CubeLargePair : Prop := (by
  classical
  exact ∀ q r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime q → Nat.Prime r → 11 ≤ q → q ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ q ≠ c ^ r)


-- @@ L-gaussian-beal-klein-full
def KleinFull : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 4 ≠ c ^ 5)


-- @@ L-gaussian-beal-quartic-seven-low
def QuarticSevenLow : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 7 < 2 ^ 194 →
    N c ≤ 31238 →
    a ^ 3 + b ^ 4 ≠ c ^ 7)


-- @@ L-gaussian-beal-quartic-seven-high
def QuarticSevenHigh : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 7 < 2 ^ 194 →
    31238 < N c →
    a ^ 3 + b ^ 4 ≠ c ^ 7)


-- @@ L-gaussian-beal-quartic-eleven
def QuarticEleven : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 11 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 11)


-- @@ L-gaussian-beal-quartic-thirteen
def QuarticThirteen : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 13 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 13)


-- @@ L-gaussian-beal-quartic-seventeen
def QuarticSeventeen : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 17 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 17)


-- @@ L-gaussian-beal-quartic-nineteen
def QuarticNineteen : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ^ 4 < 2 ^ 202 →
    N c ^ 19 < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ 19)


-- @@ L-gaussian-beal-quartic-tail
def QuarticTail : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 23 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    r < 194 →
    N b ^ 4 < 2 ^ 202 →
    N c ^ r < 2 ^ 194 →
    a ^ 3 + b ^ 4 ≠ c ^ r)


-- @@ L-gaussian-beal-cube-five-five
def CubeFiveFive : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    a ^ 3 + b ^ 5 ≠ c ^ 5)


-- @@ L-gaussian-beal-quintic-seven-low
def QuinticSevenLow : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    max (N b ^ 5) (N c ^ 7) ≤ 2 ^ 85 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 7)


-- @@ L-gaussian-beal-quintic-seven-inner
def QuinticSevenInner : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 85 < max (N b ^ 5) (N c ^ 7) →
    N b ≤ 1825676 →
    N c ≤ 524287 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 7)


-- @@ L-gaussian-beal-quintic-seven-gap
def QuinticSevenGap : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 85 < max (N b ^ 5) (N c ^ 7) →
    N c ^ 7 < N b ^ 5 →
    N b ≤ 177101353 →
    N c ≤ 215045 →
    1825676 < N b →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 7)


-- @@ L-gaussian-beal-quintic-eleven-low
def QuinticElevenLow : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    max (N b ^ 5) (N c ^ 11) ≤ 2 ^ 90 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 11)


-- @@ L-gaussian-beal-quintic-eleven-inner
def QuinticElevenInner : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 11) →
    N b ≤ 32767 →
    N c ≤ 1237 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 11)


-- @@ L-gaussian-beal-quintic-eleven-gap
def QuinticElevenGap : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 11) →
    2 ^ 8 * N c ^ 11 < N b ^ 5 →
    N b ≤ 134217727 →
    N c ≤ 1403 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 11)


-- @@ L-gaussian-beal-quintic-thirteen-low
def QuinticThirteenLow : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    max (N b ^ 5) (N c ^ 13) ≤ 2 ^ 90 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 13)


-- @@ L-gaussian-beal-quintic-thirteen-inner
def QuinticThirteenInner : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 13) →
    N b ≤ 10809 →
    N c ≤ 242 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 13)


-- @@ L-gaussian-beal-quintic-thirteen-gap
def QuinticThirteenGap : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 13) →
    2 ^ 10 * N c ^ 13 < N b ^ 5 →
    N b ≤ 134217727 →
    N c ≤ 436 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 13)


-- @@ L-gaussian-beal-residual-seventeen
def ResidualSeventeen : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ≤ 177101353 →
    N c ≤ 226 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    (∀ e : ℤ, 25 ∣ e ^ 2 + 1 →
      let f := fun z : GaussianInt => z.re + e * z.im
      (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧ (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ 17)


-- @@ L-gaussian-beal-residual-nineteen
def ResidualNineteen : Prop := (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ≤ 177101353 →
    N c ≤ 127 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    (∀ e : ℤ, 25 ∣ e ^ 2 + 1 →
      let f := fun z : GaussianInt => z.re + e * z.im
      (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧ (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ 19)


-- @@ L-gaussian-beal-quintic-tail
def QuinticTail : Prop := (by
  classical
  exact ∀ r : ℕ, ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    Nat.Prime r → 23 ≤ r →
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    r < 133 →
    N b ≤ 177101353 →
    N c ^ r < 2 ^ 133 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ r)


-- @@ L-gaussian-beal-helenius-unique
def HeleniusUnique : Prop := (by
  classical
  exact ∀ (a b c : GaussianInt) (x y z : ℕ),
    ((a ≠ 0 ∧ ¬ IsUnit a) ∧ (b ≠ 0 ∧ ¬ IsUnit b) ∧ (c ≠ 0 ∧ ¬ IsUnit c) ∧
      3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ a ^ x + b ^ y = c ^ z ∧
      ¬ ∃ p : GaussianInt, Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c) ↔
    (x = 3 ∧ y = 3 ∧ z = 4 ∧
      ((a = ⟨-2,1⟩ ∧ b = ⟨-2,-1⟩) ∨ (a = ⟨-2,-1⟩ ∧ b = ⟨-2,1⟩)) ∧
      (c = ⟨1,1⟩ ∨ c = ⟨-1,-1⟩ ∨ c = ⟨1,-1⟩ ∨ c = ⟨-1,1⟩)) ∨
    (x = 3 ∧ z = 3 ∧ y = 4 ∧
      ((-a = ⟨-2,1⟩ ∧ c = ⟨-2,-1⟩) ∨ (-a = ⟨-2,-1⟩ ∧ c = ⟨-2,1⟩)) ∧
      (b = ⟨1,1⟩ ∨ b = ⟨-1,-1⟩ ∨ b = ⟨1,-1⟩ ∨ b = ⟨-1,1⟩)) ∨
    (y = 3 ∧ z = 3 ∧ x = 4 ∧
      ((-b = ⟨-2,1⟩ ∧ c = ⟨-2,-1⟩) ∨ (-b = ⟨-2,-1⟩ ∧ c = ⟨-2,1⟩)) ∧
      (a = ⟨1,1⟩ ∨ a = ⟨-1,-1⟩ ∨ a = ⟨1,-1⟩ ∨ a = ⟨-1,1⟩)))


structure Packet : Prop where
  hFiveFivePrime : FiveFivePrime
  hFiveSevenPrime : FiveSevenPrime
  hFiveLargePair : FiveLargePair
  hLargePrimeTriple : LargePrimeTriple
  hFourthSum : FourthSum
  hFourthDifference : FourthDifference
  hFourFiveFive : FourFiveFive
  hFourFiveSeven : FourFiveSeven
  hFourFiveLarge : FourFiveLarge
  hFourPrimePair : FourPrimePair
  hCubesFive : CubesFive
  hCubesSeven : CubesSeven
  hCubesEleven : CubesEleven
  hCubesThirteen : CubesThirteen
  hCubesLarge : CubesLarge
  hCubeSevenSeven : CubeSevenSeven
  hCubeSevenLarge : CubeSevenLarge
  hCubeLargePair : CubeLargePair
  hKleinFull : KleinFull
  hQuarticSevenLow : QuarticSevenLow
  hQuarticSevenHigh : QuarticSevenHigh
  hQuarticEleven : QuarticEleven
  hQuarticThirteen : QuarticThirteen
  hQuarticSeventeen : QuarticSeventeen
  hQuarticNineteen : QuarticNineteen
  hQuarticTail : QuarticTail
  hCubeFiveFive : CubeFiveFive
  hQuinticSevenLow : QuinticSevenLow
  hQuinticSevenInner : QuinticSevenInner
  hQuinticSevenGap : QuinticSevenGap
  hQuinticElevenLow : QuinticElevenLow
  hQuinticElevenInner : QuinticElevenInner
  hQuinticElevenGap : QuinticElevenGap
  hQuinticThirteenLow : QuinticThirteenLow
  hQuinticThirteenInner : QuinticThirteenInner
  hQuinticThirteenGap : QuinticThirteenGap
  hResidualSeventeen : ResidualSeventeen
  hResidualNineteen : ResidualNineteen
  hQuinticTail : QuinticTail

private theorem two_iff (a : G) : N a = 2 ↔
    a = ⟨1,1⟩ ∨ a = ⟨-1,-1⟩ ∨ a = ⟨1,-1⟩ ∨ a = ⟨-1,1⟩ := by
  constructor
  · exact fun h => (norm_two h).1
  rintro (rfl|rfl|rfl|rfl) <;> decide

theorem endpoint_iff : HeleniusUnique ↔ Classification := by
  unfold HeleniusUnique Classification
  simp only [Counterexample,Helenius,Pair,left,right,two_iff]

theorem required (h : Classification) : Packet where

  hFiveFivePrime := fun r a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 5 5 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFiveSevenPrime := fun r a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 5 7 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFiveLargePair := fun q r a b c l0 l1 l2 l3 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 5 q r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hLargePrimeTriple := fun p q r a b c l0 l1 l2 l3 l4 l5 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c p q r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFourthSum := fun r a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 4 4 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFourthDifference := fun p a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c p 4 4 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFourFiveFive := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 4 5 5 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFourFiveSeven := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 4 5 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFourFiveLarge := fun r a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 4 5 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hFourPrimePair := fun q r a b c l0 l1 l2 l3 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 4 q r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubesFive := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 3 5 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubesSeven := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 3 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubesEleven := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 3 11 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubesThirteen := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 3 13 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubesLarge := fun r a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 3 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubeSevenSeven := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 7 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubeSevenLarge := fun r a b c l0 l1 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 7 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubeLargePair := fun q r a b c l0 l1 l2 l3 ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 q r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hKleinFull := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 4 5 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticSevenLow := fun a b c ha hb hc ab ac bc _ _ _ e =>
    impossible h (show Solution a b c 3 4 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticSevenHigh := fun a b c ha hb hc ab ac bc _ _ _ e =>
    impossible h (show Solution a b c 3 4 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticEleven := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 4 11 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticThirteen := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 4 13 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticSeventeen := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 4 17 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticNineteen := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 4 19 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuarticTail := fun r a b c l0 l1 ha hb hc ab ac bc _ _ _ e =>
    impossible h (show Solution a b c 3 4 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hCubeFiveFive := fun a b c ha hb hc ab ac bc e =>
    impossible h (show Solution a b c 3 5 5 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticSevenLow := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 5 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticSevenInner := fun a b c ha hb hc ab ac bc _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticSevenGap := fun a b c ha hb hc ab ac bc _ _ _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 7 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticElevenLow := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 5 11 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticElevenInner := fun a b c ha hb hc ab ac bc _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 11 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticElevenGap := fun a b c ha hb hc ab ac bc _ _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 11 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticThirteenLow := fun a b c ha hb hc ab ac bc _ _ e =>
    impossible h (show Solution a b c 3 5 13 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticThirteenInner := fun a b c ha hb hc ab ac bc _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 13 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticThirteenGap := fun a b c ha hb hc ab ac bc _ _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 13 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hResidualSeventeen := fun a b c ha hb hc ab ac bc _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 17 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hResidualNineteen := fun a b c ha hb hc ab ac bc _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 19 from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

  hQuinticTail := fun r a b c l0 l1 ha hb hc ab ac bc _ _ _ _ e =>
    impossible h (show Solution a b c 3 5 r from
      ⟨ha,hb,hc,by omega,by omega,by omega,ab,ac,bc,e⟩) (by omega)

/- The analytic and old-desk inputs are stated separately to keep the
   logical reduction quick to audit. GBResources proves each one. -/
structure VerifiedInputs : Prop where
  fourth : ∀ {a b c : G} {n : ℕ}, 7 ≤ n → Solution a b c 3 4 n →
    N b ^ 4 < 2 ^ 202 ∧ N c ^ n < 2 ^ 194
  seven : ∀ {a b c : G}, Solution a b c 3 5 7 →
    (N b ≤ 1825676 ∧ N c ≤ 524287) ∨
    (N c^7 < N b^5 ∧ N b ≤ 177101353 ∧ N c ≤ 215045)
  eleven : ∀ {a b c : G}, Solution a b c 3 5 11 → 2^90 < max (N b^5) (N c^11) →
    (N b ≤ 32767 ∧ N c ≤ 1237) ∨
    (2^8 * N c^11 < N b^5 ∧ N b ≤ 134217727 ∧ N c ≤ 1403)
  thirteen : ∀ {a b c : G}, Solution a b c 3 5 13 → 2^90 < max (N b^5) (N c^13) →
    (N b ≤ 10809 ∧ N c ≤ 242) ∨
    (2^10 * N c^13 < N b^5 ∧ N b ≤ 134217727 ∧ N c ≤ 436)
  window : ∀ {a b c : G} {n : ℕ}, 17 ≤ n → Odd n → Solution a b c 3 5 n →
    N b ≤ 177101353 ∧ N c^n < 2^133 ∧ n < 133

  split : ∀ {a b c : G} {n : ℕ}, (n=17 ∨ n=19) → Solution a b c 3 5 n →
    (∀ e : ℤ, 25 ∣ e ^ 2 + 1 →
      let f := fun z : GaussianInt => z.re + e * z.im
      (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧ (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1))

#print axioms endpoint_iff
#print axioms required
end GaussianBeal.Crowd
