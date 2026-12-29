import G5Z0
import G5Z24
import G5Z48
import G5Z72
import G5Z96
import G5Z120
import G5Z144
import G5Z168
import G5Z192
import G5Z216
import G5Z240
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem catRows (f : Nat → Bool) 
    (b0 : spanB f 0 24=true)
    (b24 : spanB f 24 24=true)
    (b48 : spanB f 48 24=true)
    (b72 : spanB f 72 24=true)
    (b96 : spanB f 96 24=true)
    (b120 : spanB f 120 24=true)
    (b144 : spanB f 144 24=true)
    (b168 : spanB f 168 24=true)
    (b192 : spanB f 192 24=true)
    (b216 : spanB f 216 24=true)
    (b240 : spanB f 240 24=true)
    {a : Nat} (ha : a<264) : f a=true := by
  by_cases l0 : a<24
  · exact readSpan b0 (by omega) (by omega)
  by_cases l24 : a<48
  · exact readSpan b24 (by omega) (by omega)
  by_cases l48 : a<72
  · exact readSpan b48 (by omega) (by omega)
  by_cases l72 : a<96
  · exact readSpan b72 (by omega) (by omega)
  by_cases l96 : a<120
  · exact readSpan b96 (by omega) (by omega)
  by_cases l120 : a<144
  · exact readSpan b120 (by omega) (by omega)
  by_cases l144 : a<168
  · exact readSpan b144 (by omega) (by omega)
  by_cases l168 : a<192
  · exact readSpan b168 (by omega) (by omega)
  by_cases l192 : a<216
  · exact readSpan b192 (by omega) (by omega)
  by_cases l216 : a<240
  · exact readSpan b216 (by omega) (by omega)
  exact readSpan b240 (by omega) (by omega)
theorem finished (a b : Nat) (ha : a<264) (hb : b<264) : checkPair a b=true := by
  have h : column a=true := catRows column
    batch0 batch24 batch48 batch72 batch96 batch120 batch144 batch168 batch192 batch216 batch240 ha
  exact readSpan (f:=checkPair a) (l:=0) (n:=264) h (by omega) (by omega)
end Grid335
