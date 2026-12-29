import GBSpec
import QSevenFinish
import FifthBox
import Conjectures.GaussianBeal.SplitFive

namespace GaussianBeal.Crowd
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000


theorem inputs : VerifiedInputs where
  fourth := by
    intro a b c n hn s
    obtain ⟨top,right⟩ := GaussPNQSeven.master_bound a b c n hn
      s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
    exact ⟨(max_lt_iff.mp top).1,right⟩
  seven := by
    intro a b c s
    exact GaussianBealOdd.boxes7 s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  eleven := by
    intro a b c s high
    exact GaussianBealOdd.boxes11 s.ha s.hb s.hc s.ab s.ac s.bc s.eqn high
  thirteen := by
    intro a b c s high
    exact GaussianBealOdd.boxes13 s.ha s.hb s.hc s.ab s.ac s.bc s.eqn high
  window := by
    intro a b c n lo odd s
    exact GaussianBealOdd.window (le_trans (by decide) lo) odd s.ha s.hb s.hc s.ab s.ac s.bc s.eqn
  split := by
    intro a b c n hn s e he
    exact Conjectures.GaussianBeal.SplitFive a b c n e hn s.ab s.ac s.bc s.eqn he

#print axioms inputs
end GaussianBeal.Crowd
