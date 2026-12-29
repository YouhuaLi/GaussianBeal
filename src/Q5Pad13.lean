import Q5Bit13L0
import Q5Bit13L3
import Q5Bit13L6
import Q5Bit13L9
import Q5Bit13L12
import Q5Bit13L15
import Q5Bit13L18
namespace Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
def pad13 : Nat := sheet13X0 ||| ((sheet13X1 ||| ((sheet13X2 ||| ((sheet13X3 ||| ((sheet13X4 ||| ((sheet13X5 ||| ((sheet13X6 ||| ((sheet13X7 ||| ((sheet13X8 ||| ((sheet13X9 ||| ((sheet13X10 ||| ((sheet13X11 ||| ((sheet13X12 ||| ((sheet13X13 ||| ((sheet13X14 ||| ((sheet13X15 ||| ((sheet13X16 ||| ((sheet13X17 ||| ((sheet13X18 ||| ((0) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)
theorem align13D0 : align pad13 2729160 19 13=true := by decide +kernel
theorem align13D1 : align pad13 2729160 380 247=true := by decide +kernel
theorem align13D2 : align pad13 2729160 6840 4940=true := by decide +kernel
theorem align13D3 : align pad13 2729160 143640 88920=true := by decide +kernel
theorem align13D4 : align pad13 2729160 2729160 1867320=true := by decide +kernel
end Sieve335
