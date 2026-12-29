import Q5Bit7L0
import Q5Bit7L3
import Q5Bit7L6
import Q5Bit7L9
import Q5Bit7L12
import Q5Bit7L15
import Q5Bit7L18
namespace Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
def pad7 : Nat := sheet7X0 ||| ((sheet7X1 ||| ((sheet7X2 ||| ((sheet7X3 ||| ((sheet7X4 ||| ((sheet7X5 ||| ((sheet7X6 ||| ((sheet7X7 ||| ((sheet7X8 ||| ((sheet7X9 ||| ((sheet7X10 ||| ((sheet7X11 ||| ((sheet7X12 ||| ((sheet7X13 ||| ((sheet7X14 ||| ((sheet7X15 ||| ((sheet7X16 ||| ((sheet7X17 ||| ((sheet7X18 ||| ((0) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)
theorem align7D0 : align pad7 2729160 19 7=true := by decide +kernel
theorem align7D1 : align pad7 2729160 380 133=true := by decide +kernel
theorem align7D2 : align pad7 2729160 6840 2660=true := by decide +kernel
theorem align7D3 : align pad7 2729160 143640 47880=true := by decide +kernel
theorem align7D4 : align pad7 2729160 2729160 1005480=true := by decide +kernel
end Sieve335
