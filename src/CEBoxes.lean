import CEDefs

namespace FourthEleven

structure Box where
  r : G
  t : ℕ
  y : ℕ
  s : ℕ
  d : ℕ

def InBox (p q : G) (w : Box) : Prop :=
  N q ≤ w.y^2 ∧ N ((w.t : G)*p-w.r*q)*w.d^2 ≤ (w.s*w.t)^2

end FourthEleven
