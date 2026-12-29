import CEDefs
/- Coordinates adapted from Goldbach QuarticSevenLow.Defs (verified public module). -/
namespace FourthEleven
def side (z : G) : Bool := decide (0 < z.re ∨ z.re = 0 ∧ 0 ≤ z.im)

def stride (a : G) : G :=
  if a.re % 2 = 0 ∧ a.im % 2 = 0 then 1 else
  if a.re % 2 = 1 ∧ a.im % 2 = 1 then ⟨1,1⟩ else 2

def orient (a : G) : G := star (a^2 * stride a)

end FourthEleven
